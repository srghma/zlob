use std::ffi::{CStr, CString};
use std::os::raw::{c_char, c_int, c_uchar, c_void};
use std::path::{Path, PathBuf};
use std::collections::{VecDeque, HashMap, HashSet};
use std::sync::{Arc, Mutex, Condvar};
use std::sync::atomic::{AtomicBool, AtomicI32, Ordering};
use std::thread;

use crate::ZlobFlags;

pub const ZLOB_ERR: c_int = 1 << 0;
pub const ZLOB_MARK: c_int = 1 << 1;
pub const ZLOB_NOSORT: c_int = 1 << 2;
pub const ZLOB_DOOFFS: c_int = 1 << 3;
pub const ZLOB_NOCHECK: c_int = 1 << 4;
pub const ZLOB_APPEND: c_int = 1 << 5;
pub const ZLOB_NOESCAPE: c_int = 1 << 6;
pub const ZLOB_PERIOD: c_int = 1 << 7;
pub const ZLOB_MAGCHAR: c_int = 1 << 8;
pub const ZLOB_ALTDIRFUNC: c_int = 1 << 9;
pub const ZLOB_BRACE: c_int = 1 << 10;
pub const ZLOB_NOMAGIC: c_int = 1 << 11;
pub const ZLOB_TILDE: c_int = 1 << 12;
pub const ZLOB_ONLYDIR: c_int = 1 << 13;
pub const ZLOB_TILDE_CHECK: c_int = 1 << 14;
pub const ZLOB_GITIGNORE: c_int = 1 << 24;
pub const ZLOB_DOUBLESTAR_RECURSIVE: c_int = 1 << 25;
pub const ZLOB_EXTGLOB: c_int = 1 << 26;
pub const ZLOB_FOLLOW_SYMLINKS: c_int = 1 << 27;

pub const ZLOB_RECOMMENDED: c_int =
    ZLOB_BRACE | ZLOB_DOUBLESTAR_RECURSIVE | ZLOB_NOSORT | ZLOB_TILDE | ZLOB_TILDE_CHECK;

pub const ZLOB_NOSPACE: c_int = 1;
pub const ZLOB_ABORTED: c_int = 2;
pub const ZLOB_NOMATCH: c_int = 3;
pub const ZLOB_READ_FAILED: c_int = 4;
pub const ZLOB_PERMISSION_DENIED: c_int = 5;
pub const ZLOB_NAME_TOO_LONG: c_int = 6;

pub const ZLOB_DT_UNKNOWN: c_uchar = 0;
pub const ZLOB_DT_DIR: c_uchar = 4;
pub const ZLOB_DT_REG: c_uchar = 8;
pub const ZLOB_DT_LNK: c_uchar = 10;

pub const ZLOB_WALK_GITIGNORE: u32 = 1 << 0;
pub const ZLOB_WALK_SKIP_HIDDEN: u32 = 1 << 1;
pub const ZLOB_WALK_FOLLOW_SYMLINKS: u32 = 1 << 2;
pub const ZLOB_WALK_NO_REPORT_DIRS: u32 = 1 << 3;
pub const ZLOB_WALK_SORT: u32 = 1 << 4;
pub const ZLOB_WALK_ABORT_ON_ERROR: u32 = 1 << 5;
pub const ZLOB_WALK_KEEP_GIT_DIR: u32 = 1 << 6;

pub const ZLOB_META_SIZE: u32 = 1 << 0;
pub const ZLOB_META_MTIME: u32 = 1 << 1;
pub const ZLOB_META_ATIME: u32 = 1 << 2;
pub const ZLOB_META_CTIME: u32 = 1 << 3;
pub const ZLOB_META_BTIME: u32 = 1 << 4;
pub const ZLOB_META_INODE: u32 = 1 << 5;
pub const ZLOB_META_NLINK: u32 = 1 << 6;
pub const ZLOB_META_MODE: u32 = 1 << 7;
pub const ZLOB_META_UID: u32 = 1 << 8;
pub const ZLOB_META_GID: u32 = 1 << 9;
pub const ZLOB_META_ALL: u32 = 0x3FF;

#[repr(C)]
pub struct zlob_dirent_t {
    pub d_name: *const c_char,
    pub d_type: c_uchar,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct zlob_slice_t {
    pub ptr: *const c_uchar,
    pub len: usize,
}

#[repr(C)]
pub struct zlob_t {
    pub zlo_pathc: usize,
    pub zlo_pathv: *mut *mut c_char,
    pub zlo_offs: usize,
    pub zlo_pathlen: *mut usize,
    pub zlo_flags: c_int,
    pub zlo_opendir: Option<unsafe extern "C" fn(path: *const c_char) -> *mut c_void>,
    pub zlo_readdir:
        Option<unsafe extern "C" fn(dir: *mut c_void) -> *mut zlob_dirent_t>,
    pub zlo_closedir: Option<unsafe extern "C" fn(dir: *mut c_void)>,
}

#[repr(C)]
#[derive(Debug, Copy, Clone)]
pub struct zlob_indices_t {
    pub indices: *mut usize,
    pub count: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub struct SendPtr<T>(pub *mut T);
unsafe impl<T> Send for SendPtr<T> {}
unsafe impl<T> Sync for SendPtr<T> {}

impl<T> Clone for SendPtr<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for SendPtr<T> {}

#[derive(Debug, PartialEq, Eq)]
pub struct SendConstPtr<T>(pub *const T);
unsafe impl<T> Send for SendConstPtr<T> {}
unsafe impl<T> Sync for SendConstPtr<T> {}

impl<T> Clone for SendConstPtr<T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> Copy for SendConstPtr<T> {}

#[derive(Copy, Clone)]
pub struct SendVoidPtr(pub *mut c_void);
unsafe impl Send for SendVoidPtr {}
unsafe impl Sync for SendVoidPtr {}

#[derive(Copy, Clone)]
pub struct SendErrFunc(pub Option<unsafe extern "C" fn(epath: *const c_char, eerrno: c_int) -> c_int>);
unsafe impl Send for SendErrFunc {}
unsafe impl Sync for SendErrFunc {}

#[derive(Copy, Clone)]
pub struct SendCb(pub zlob_walk_cb);
unsafe impl Send for SendCb {}
unsafe impl Sync for SendCb {}

// ---------------------------------------------------------------------------
// Pure Rust Globbing and Matching Engine
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ExtglobType {
    Question,
    Star,
    Plus,
    At,
    Not,
}

fn detect_extglob_at(pattern: &[char], pos: usize) -> Option<ExtglobType> {
    if pos + 1 >= pattern.len() {
        return None;
    }
    if pattern[pos + 1] != '(' {
        return None;
    }
    match pattern[pos] {
        '?' => Some(ExtglobType::Question),
        '*' => Some(ExtglobType::Star),
        '+' => Some(ExtglobType::Plus),
        '@' => Some(ExtglobType::At),
        '!' => Some(ExtglobType::Not),
        _ => None,
    }
}

fn find_closing_paren_chars(chars: &[char], open_pos: usize) -> Option<usize> {
    let mut depth = 1;
    let mut i = open_pos + 1;
    while i < chars.len() {
        if chars[i] == '(' {
            depth += 1;
        } else if chars[i] == ')' {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        } else if chars[i] == '\\' {
            i += 1;
        }
        i += 1;
    }
    None
}

fn split_extglob_alternatives(s: &[char]) -> Vec<String> {
    let mut alts = Vec::new();
    let mut current = String::new();
    let mut depth = 0;
    let mut i = 0;
    while i < s.len() {
        match s[i] {
            '(' => {
                depth += 1;
                current.push('(');
            }
            ')' => {
                if depth > 0 {
                    depth -= 1;
                }
                current.push(')');
            }
            '|' if depth == 0 => {
                alts.push(current);
                current = String::new();
            }
            '\\' => {
                current.push('\\');
                if i + 1 < s.len() {
                    current.push(s[i + 1]);
                    i += 1;
                }
            }
            _ => {
                current.push(s[i]);
            }
        }
        i += 1;
    }
    alts.push(current);
    alts
}

fn match_bracket(pat_chars: &[char], bracket_pos: usize, ch: char) -> Option<(bool, usize)> {
    let mut pi = bracket_pos + 1; // skip '['
    if pi >= pat_chars.len() {
        return None;
    }

    let mut negate = false;
    if pat_chars[pi] == '!' || pat_chars[pi] == '^' {
        negate = true;
        pi += 1;
    }

    let bracket_start = pi;
    let mut matched = false;

    while pi < pat_chars.len() {
        let set_c = pat_chars[pi];
        if set_c == ']' && pi > bracket_start {
            break;
        }

        pi += 1;
        if pi + 1 < pat_chars.len() && pat_chars[pi] == '-' && pat_chars[pi + 1] != ']' {
            // Range [a-z]
            pi += 1;
            let range_end = pat_chars[pi];
            pi += 1;
            if ch >= set_c && ch <= range_end {
                matched = true;
            }
        } else {
            if ch == set_c {
                matched = true;
            }
        }
    }

    if pi < pat_chars.len() && pat_chars[pi] == ']' {
        pi += 1;
    }

    if negate {
        matched = !matched;
    }

    Some((matched, pi))
}

pub fn fnmatch_core_chars(pat_chars: &[char], str_chars: &[char], enable_escapes: bool) -> bool {
    let mut pi = 0;
    let mut si = 0;
    let mut star_pi = usize::MAX;
    let mut star_si = 0;

    while si < str_chars.len() {
        if pi < pat_chars.len() {
            let pc = pat_chars[pi];
            if enable_escapes && pc == '\\' {
                if pi + 1 < pat_chars.len() {
                    pi += 1;
                    if pat_chars[pi] == str_chars[si] {
                        pi += 1;
                        si += 1;
                        continue;
                    }
                }
            } else if pc == '*' {
                star_pi = pi;
                star_si = si;
                pi += 1;
                continue;
            } else if pc == '?' {
                pi += 1;
                si += 1;
                continue;
            } else if pc == '[' {
                if let Some((matched, new_pi)) = match_bracket(pat_chars, pi, str_chars[si]) {
                    if matched {
                        pi = new_pi;
                        si += 1;
                        continue;
                    }
                }
            } else if pc == str_chars[si] {
                pi += 1;
                si += 1;
                continue;
            }
        }

        if star_pi != usize::MAX {
            star_si += 1;
            si = star_si;
            pi = star_pi + 1;
            continue;
        }

        return false;
    }

    while pi < pat_chars.len() && pat_chars[pi] == '*' {
        pi += 1;
    }

    pi == pat_chars.len()
}

fn match_extglob(pattern: &[char], string: &[char], pi: usize, si: usize) -> bool {
    let mut pi = pi;
    let mut si = si;

    let mut star_pi = 0;
    let mut star_si = 0;
    let mut have_star = false;

    while si < string.len() || pi < pattern.len() {
        if pi < pattern.len() {
            if let Some(ext_type) = detect_extglob_at(pattern, pi) {
                let open_paren = pi + 1;
                if let Some(close_paren) = find_closing_paren_chars(pattern, open_paren) {
                    let content = &pattern[open_paren + 1..close_paren];
                    let rest: Vec<char> = pattern[close_paren + 1..].to_vec();
                    let alternatives = split_extglob_alternatives(content);

                    if match_extglob_type(ext_type, &alternatives, &rest, string, si) {
                        return true;
                    }
                    if have_star && star_si < string.len() {
                        pi = star_pi;
                        star_si += 1;
                        si = star_si;
                        continue;
                    }
                    return false;
                }
            }

            let ch = pattern[pi];
            match ch {
                '*' => {
                    pi += 1;
                    while pi < pattern.len() && pattern[pi] == '*' {
                        pi += 1;
                    }
                    star_pi = pi;
                    star_si = si;
                    have_star = true;
                    continue;
                }
                '?' => {
                    if si < string.len() {
                        pi += 1;
                        si += 1;
                        continue;
                    }
                }
                '[' => {
                    if si < string.len() {
                        if let Some((matched, new_pi)) = match_bracket(pattern, pi, string[si]) {
                            if matched {
                                pi = new_pi;
                                si += 1;
                                continue;
                            }
                        }
                    }
                }
                '\\' => {
                    if pi + 1 < pattern.len() {
                        pi += 1;
                        if si < string.len() && pattern[pi] == string[si] {
                            pi += 1;
                            si += 1;
                            continue;
                        }
                    }
                    if have_star && star_si < string.len() {
                        pi = star_pi;
                        star_si += 1;
                        si = star_si;
                        continue;
                    }
                    return false;
                }
                _ => {
                    if si < string.len() && ch == string[si] {
                        pi += 1;
                        si += 1;
                        continue;
                    }
                }
            }
        }

        if have_star && star_si < string.len() {
            pi = star_pi;
            star_si += 1;
            si = star_si;
            continue;
        }
        return false;
    }
    true
}

fn match_extglob_type(
    ext_type: ExtglobType,
    alternatives: &[String],
    rest: &[char],
    string: &[char],
    str_pos: usize,
) -> bool {
    match ext_type {
        ExtglobType::At => {
            for alt in alternatives {
                let alt_chars: Vec<char> = alt.chars().collect();
                for end in str_pos..=string.len() {
                    let candidate = &string[str_pos..end];
                    if fnmatch_core_chars(&alt_chars, candidate, true) {
                        if match_extglob(rest, string, 0, end) {
                            return true;
                        }
                    }
                }
            }
            false
        }
        ExtglobType::Question => {
            if match_extglob(rest, string, 0, str_pos) {
                return true;
            }
            match_extglob_type(ExtglobType::At, alternatives, rest, string, str_pos)
        }
        ExtglobType::Star => {
            if match_extglob(rest, string, 0, str_pos) {
                return true;
            }
            match_extglob_type(ExtglobType::Plus, alternatives, rest, string, str_pos)
        }
        ExtglobType::Plus => {
            for alt in alternatives {
                let alt_chars: Vec<char> = alt.chars().collect();
                for end in str_pos..=string.len() {
                    let candidate = &string[str_pos..end];
                    if fnmatch_core_chars(&alt_chars, candidate, true) {
                        if match_extglob(rest, string, 0, end) {
                            return true;
                        }
                        if end > str_pos {
                            if match_extglob_type(ExtglobType::Star, alternatives, rest, string, end) {
                                return true;
                            }
                        }
                    }
                }
            }
            false
        }
        ExtglobType::Not => {
            for end in str_pos..=string.len() {
                let candidate = &string[str_pos..end];
                let mut matches_any = false;
                for alt in alternatives {
                    let alt_chars: Vec<char> = alt.chars().collect();
                    if fnmatch_core_chars(&alt_chars, candidate, true) {
                        matches_any = true;
                        break;
                    }
                }
                if !matches_any {
                    if match_extglob(rest, string, 0, end) {
                        return true;
                    }
                }
            }
            false
        }
    }
}

pub fn matches_with_extglob(pattern: &str, string: &str, flags: ZlobFlags) -> bool {
    let pat_chars: Vec<char> = pattern.chars().collect();
    let str_chars: Vec<char> = string.chars().collect();
    if flags.contains(ZlobFlags::EXTGLOB) {
        match_extglob(&pat_chars, &str_chars, 0, 0)
    } else {
        fnmatch_core_chars(&pat_chars, &str_chars, !flags.contains(ZlobFlags::NOESCAPE))
    }
}

// ---------------------------------------------------------------------------
// Pure Rust Globbing, segments and Walker definitions
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub enum Segment {
    Literal(String),
    DoubleStar,
    Wildcard(String),
}

#[derive(Clone)]
pub struct PurePatternMatcher {
    pub segments: Vec<Segment>,
    pub is_absolute: bool,
    pub simple_suffix: Option<String>,
}

impl PurePatternMatcher {
    pub fn compile(pattern: &str, flags: ZlobFlags) -> Self {
        let stripped = if pattern.starts_with("./") {
            &pattern[2..]
        } else {
            pattern
        };
        let normalized = stripped.replace('\\', "/");
        let is_absolute = normalized.starts_with('/');

        let mut simple_suffix = None;
        if !normalized.contains('/') && normalized.starts_with('*') {
            let after_star = &normalized[1..];
            if !has_wildcards(after_star, flags) {
                simple_suffix = Some(after_star.to_string());
            }
        }

        let mut segments = Vec::new();
        for seg in normalized.split('/') {
            if seg.is_empty() && is_absolute && segments.is_empty() {
                continue;
            }
            if seg == "**" {
                segments.push(Segment::DoubleStar);
            } else if has_wildcards(seg, flags) {
                segments.push(Segment::Wildcard(seg.to_string()));
            } else {
                segments.push(Segment::Literal(seg.to_string()));
            }
        }
        PurePatternMatcher { segments, is_absolute, simple_suffix }
    }

    pub fn matches(&self, path: &str, flags: ZlobFlags) -> bool {
        let normalized_path = path.replace('\\', "/");
        let path_stripped = if normalized_path.starts_with("./") {
            &normalized_path[2..]
        } else {
            &normalized_path
        };
        if let Some(ref suffix) = self.simple_suffix {
            return path_stripped.ends_with(suffix);
        }
        let path_is_absolute = path_stripped.starts_with('/');
        if self.is_absolute && !path_is_absolute {
            return false;
        }
        let components: Vec<&str> = path_stripped.split('/').filter(|s| !s.is_empty()).collect();
        match_path_components(&components, &self.segments, 0, 0, flags)
    }
}

pub struct zlob_pattern_t {
    pub matchers: Vec<PurePatternMatcher>,
    pub flags: c_int,
}

fn match_segment_component(segment: &Segment, comp: &str, flags: ZlobFlags) -> bool {
    match segment {
        Segment::Literal(lit) => comp == lit,
        Segment::DoubleStar => true,
        Segment::Wildcard(pat) => {
            if comp.starts_with('.') && !pat.starts_with('.') && !flags.contains(ZlobFlags::PERIOD) {
                return false;
            }
            matches_with_extglob(pat, comp, flags)
        }
    }
}

fn match_path_components(components: &[&str], segments: &[Segment], comp_idx: usize, seg_idx: usize, flags: ZlobFlags) -> bool {
    if seg_idx == segments.len() {
        return comp_idx == components.len();
    }

    let segment = &segments[seg_idx];
    match segment {
        Segment::DoubleStar => {
            for i in comp_idx..=components.len() {
                let mut can_skip = true;
                if i > comp_idx {
                    for j in comp_idx..i {
                        let comp = components[j];
                        if comp.starts_with('.') && !flags.contains(ZlobFlags::PERIOD) {
                            can_skip = false;
                            break;
                        }
                    }
                }
                if can_skip && match_path_components(components, segments, i, seg_idx + 1, flags) {
                    return true;
                }
            }
            false
        }
        _ => {
            if comp_idx < components.len() {
                let comp = components[comp_idx];
                if match_segment_component(segment, comp, flags) {
                    return match_path_components(components, segments, comp_idx + 1, seg_idx + 1, flags);
                }
            }
            false
        }
    }
}

pub fn expand_braces(pattern: &str) -> Vec<String> {
    let mut results = Vec::new();
    expand_braces_recursive(pattern, &mut results);
    results
}

fn expand_braces_recursive(pattern: &str, results: &mut Vec<String>) {
    if let Some(start) = pattern.find('{') {
        if let Some(end) = find_closing_brace(pattern, start) {
            let prefix = &pattern[..start];
            let content = &pattern[start + 1..end];
            let suffix = &pattern[end + 1..];
            let alternatives = split_brace_alternatives(content);
            for alt in alternatives {
                let expanded = format!("{}{}{}", prefix, alt, suffix);
                expand_braces_recursive(&expanded, results);
            }
            return;
        }
    }
    results.push(pattern.to_string());
}

fn find_closing_brace(s: &str, open_pos: usize) -> Option<usize> {
    let mut depth = 1;
    let chars: Vec<char> = s.chars().collect();
    let mut i = open_pos + 1;
    while i < chars.len() {
        if chars[i] == '{' {
            depth += 1;
        } else if chars[i] == '}' {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        } else if chars[i] == '\\' {
            i += 1;
        }
        i += 1;
    }
    None
}

fn split_brace_alternatives(s: &str) -> Vec<String> {
    let mut alts = Vec::new();
    let mut current = String::new();
    let mut depth = 0;
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c == '{' {
            depth += 1;
            current.push(c);
        } else if c == '}' {
            depth -= 1;
            current.push(c);
        } else if c == ',' && depth == 0 {
            alts.push(current);
            current = String::new();
        } else if c == '\\' {
            if i + 1 < chars.len() {
                current.push(c);
                current.push(chars[i + 1]);
                i += 1;
            } else {
                current.push(c);
            }
        } else {
            current.push(c);
        }
        i += 1;
    }
    alts.push(current);
    alts
}

pub fn has_wildcards(pattern: &str, flags: ZlobFlags) -> bool {
    let mut chars = pattern.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '*' | '?' | '[' => return true,
            '{' if flags.contains(ZlobFlags::BRACE) => return true,
            '\\' => {
                chars.next();
            }
            op if flags.contains(ZlobFlags::EXTGLOB) && (op == '?' || op == '*' || op == '+' || op == '@' || op == '!') => {
                if let Some(&'(') = chars.peek() {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn get_user_home(username: &str) -> Option<String> {
    if let Ok(content) = std::fs::read_to_string("/etc/passwd") {
        for line in content.lines() {
            let parts: Vec<&str> = line.split(':').collect();
            if parts.len() >= 6 && parts[0] == username {
                return Some(parts[5].to_string());
            }
        }
    }
    None
}

fn expand_tilde(pattern: &str, flags: ZlobFlags) -> Option<String> {
    if !pattern.starts_with('~') {
        return Some(pattern.to_string());
    }
    let slash_pos = pattern.find('/').unwrap_or(pattern.len());
    let username = &pattern[1..slash_pos];
    let home = if username.is_empty() {
        std::env::var("HOME").or_else(|_| std::env::var("USERPROFILE")).ok()
    } else {
        get_user_home(username)
    };

    if let Some(h) = home {
        let rest = &pattern[slash_pos..];
        Some(format!("{}{}", h, rest))
    } else {
        if flags.contains(ZlobFlags::TILDE_CHECK) {
            None
        } else {
            Some(pattern.to_string())
        }
    }
}

// ---------------------------------------------------------------------------
// Pure Rust Gitignore matching logic
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct PureIgnoreRules {
    pub by_dir: HashMap<String, Vec<GitignorePattern>>,
    pub extra: Option<Vec<GitignorePattern>>,
    pub walk_root: PathBuf,
}

impl PureIgnoreRules {
    pub fn is_ignored(&self, path: &Path, is_dir: bool) -> bool {
        let rel_path = match path.strip_prefix(&self.walk_root) {
            Ok(p) => p,
            Err(_) => {
                if path.is_absolute() {
                    return true;
                }
                path
            }
        };

        let path_str = rel_path.to_string_lossy().replace('\\', "/");
        if path_str.is_empty() || path_str == "." {
            return false;
        }

        let components: Vec<&str> = path_str.split('/').filter(|s| !s.is_empty()).collect();
        let mut current_ancestor = String::new();
        for comp in components.iter().take(components.len() - 1) {
            if !current_ancestor.is_empty() {
                current_ancestor.push('/');
            }
            current_ancestor.push_str(comp);

            if self.is_directly_ignored(&current_ancestor, true) {
                return true;
            }
        }

        self.is_directly_ignored(&path_str, is_dir)
    }

    fn is_directly_ignored(&self, rel_path: &str, is_dir: bool) -> bool {
        if let Some(ref extra) = self.extra {
            if let Some(ignored) = check_file(extra, rel_path, is_dir) {
                return ignored;
            }
        }

        let components: Vec<&str> = rel_path.split('/').filter(|s| !s.is_empty()).collect();
        for depth in (0..components.len()).rev() {
            let (git_dir, relative_to_git) = if depth == 0 {
                ("".to_string(), rel_path.to_string())
            } else {
                let git_dir = components[..depth].join("/");
                let relative_to_git = components[depth..].join("/");
                (git_dir, relative_to_git)
            };

            if let Some(patterns) = self.by_dir.get(&git_dir) {
                if let Some(ignored) = check_file(patterns, &relative_to_git, is_dir) {
                    return ignored;
                }
            }
        }

        false
    }
}

// ---------------------------------------------------------------------------
// Pure Rust Globbing implementation on filesystem
// ---------------------------------------------------------------------------

fn glob_walk(
    current_path: &Path,
    segments: &[Segment],
    seg_idx: usize,
    flags: ZlobFlags,
    results: &mut Vec<String>,
    gitignore: Option<&PureIgnoreRules>,
) {
    if seg_idx == segments.len() {
        let is_dir = current_path.is_dir();
        if flags.contains(ZlobFlags::ONLYDIR) && !is_dir {
            return;
        }
        let mut path_str = current_path.to_string_lossy().to_string();
        if path_str.starts_with("./") && path_str.len() > 2 {
            path_str = path_str[2..].to_string();
        }
        if flags.contains(ZlobFlags::MARK) && is_dir && !path_str.ends_with('/') {
            path_str.push('/');
        }
        results.push(path_str);
        return;
    }

    let segment = &segments[seg_idx];
    match segment {
        Segment::DoubleStar => {
            glob_walk(current_path, segments, seg_idx + 1, flags, results, gitignore);

            if current_path.is_dir() {
                if let Ok(entries) = std::fs::read_dir(current_path) {
                    for entry in entries.filter_map(Result::ok) {
                        let name = entry.file_name();
                        let name_str = name.to_string_lossy();
                        if name_str.starts_with('.') && !flags.contains(ZlobFlags::PERIOD) {
                            continue;
                        }
                        let path = entry.path();
                        if let Some(gi) = gitignore {
                            if gi.is_ignored(&path, path.is_dir()) {
                                continue;
                            }
                        }
                        glob_walk(&path, segments, seg_idx, flags, results, gitignore);
                    }
                }
            }
        }
        Segment::Literal(lit) => {
            let next_path = current_path.join(lit);
            if next_path.exists() {
                if let Some(gi) = gitignore {
                    if gi.is_ignored(&next_path, next_path.is_dir()) {
                        return;
                    }
                }
                glob_walk(&next_path, segments, seg_idx + 1, flags, results, gitignore);
            }
        }
        Segment::Wildcard(_pat) => {
            if current_path.is_dir() {
                if let Ok(entries) = std::fs::read_dir(current_path) {
                    for entry in entries.filter_map(Result::ok) {
                        let name = entry.file_name();
                        let name_str = name.to_string_lossy();
                        if match_segment_component(segment, &name_str, flags) {
                            let path = entry.path();
                            if let Some(gi) = gitignore {
                                if gi.is_ignored(&path, path.is_dir()) {
                                    continue;
                                }
                            }
                            glob_walk(&path, segments, seg_idx + 1, flags, results, gitignore);
                        }
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// FFI functions implementation in pure Rust
// ---------------------------------------------------------------------------

unsafe fn allocate_zlob_results(mut paths: Vec<String>, pzlob: *mut zlob_t) {
    if pzlob.is_null() {
        return;
    }
    unsafe {
        let is_append = ((*pzlob).zlo_flags & ZLOB_APPEND) != 0;
        if is_append && (*pzlob).zlo_pathc > 0 && !(*pzlob).zlo_pathv.is_null() {
            let count = (*pzlob).zlo_pathc;
            let mut pathv = Vec::from_raw_parts((*pzlob).zlo_pathv, count, count);
            let mut pathlens = Vec::from_raw_parts((*pzlob).zlo_pathlen, count, count);

            for path in &mut paths {
                let len = path.len();
                let c_str = std::ffi::CString::new(path.as_str()).unwrap();
                pathv.push(c_str.into_raw());
                pathlens.push(len);
            }

            (*pzlob).zlo_pathc = pathv.len();
            let mut pathv_boxed = pathv.into_boxed_slice();
            (*pzlob).zlo_pathv = pathv_boxed.as_mut_ptr();
            std::mem::forget(pathv_boxed);

            let mut pathlens_boxed = pathlens.into_boxed_slice();
            (*pzlob).zlo_pathlen = pathlens_boxed.as_mut_ptr();
            std::mem::forget(pathlens_boxed);
            return;
        }

        let mut pathv: Vec<*mut c_char> = Vec::new();
        let mut pathlens: Vec<usize> = Vec::new();

        for path in &mut paths {
            let len = path.len();
            let c_str = std::ffi::CString::new(path.as_str()).unwrap();
            pathv.push(c_str.into_raw());
            pathlens.push(len);
        }

        (*pzlob).zlo_pathc = pathv.len();
        let mut pathv_boxed = pathv.into_boxed_slice();
        (*pzlob).zlo_pathv = pathv_boxed.as_mut_ptr();
        std::mem::forget(pathv_boxed);

        let mut pathlens_boxed = pathlens.into_boxed_slice();
        (*pzlob).zlo_pathlen = pathlens_boxed.as_mut_ptr();
        std::mem::forget(pathlens_boxed);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlobfree(pzlob: *mut zlob_t) {
    if pzlob.is_null() {
        return;
    }
    unsafe {
        let count = (*pzlob).zlo_pathc;
        if count > 0 {
            if !(*pzlob).zlo_pathv.is_null() {
                let pathv = Vec::from_raw_parts((*pzlob).zlo_pathv, count, count);
                for ptr in pathv {
                    if !ptr.is_null() {
                        let _ = std::ffi::CString::from_raw(ptr);
                    }
                }
            }
            if !(*pzlob).zlo_pathlen.is_null() {
                let _ = Vec::from_raw_parts((*pzlob).zlo_pathlen, count, count);
            }
        }
        (*pzlob).zlo_pathc = 0;
        (*pzlob).zlo_pathv = std::ptr::null_mut();
        (*pzlob).zlo_pathlen = std::ptr::null_mut();
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob(
    pattern: *const c_char,
    flags: c_int,
    errfunc: Option<unsafe extern "C" fn(epath: *const c_char, eerrno: c_int) -> c_int>,
    pzlob: *mut zlob_t,
) -> c_int {
    unsafe { zlob_at(std::ptr::null(), pattern, flags, errfunc, pzlob) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_at(
    base_path: *const c_char,
    pattern: *const c_char,
    flags: c_int,
    _errfunc: Option<unsafe extern "C" fn(epath: *const c_char, eerrno: c_int) -> c_int>,
    pzlob: *mut zlob_t,
) -> c_int {
    let pat_str = match unsafe { CStr::from_ptr(pattern) }.to_str() {
        Ok(s) => s,
        Err(_) => return ZLOB_ABORTED,
    };
    let base = if base_path.is_null() {
        None
    } else {
        match unsafe { CStr::from_ptr(base_path) }.to_str() {
            Ok(s) => Some(Path::new(s)),
            Err(_) => return ZLOB_ABORTED,
        }
    };

    let zflags = ZlobFlags::from_bits_truncate(flags);

    // Tilde expansion
    let expanded_pat = if zflags.contains(ZlobFlags::TILDE) {
        match expand_tilde(pat_str, zflags) {
            Some(s) => s,
            None => return ZLOB_ABORTED,
        }
    } else {
        pat_str.to_string()
    };

    // Brace expansion
    let patterns = if zflags.contains(ZlobFlags::BRACE) {
        expand_braces(&expanded_pat)
    } else {
        vec![expanded_pat]
    };

    let gitignore = None;

    let mut matched_paths = Vec::new();

    for pat in patterns {
        let (start_dir, segments) = if let Some(b) = base {
            let segs: Vec<Segment> = pat.split('/').map(|s| translate_segment(s, zflags)).collect();
            (b.to_path_buf(), segs)
        } else {
            let (dir, segs) = split_pattern_start(&pat);
            let segs_compiled: Vec<Segment> = segs.iter().map(|s| translate_segment(s, zflags)).collect();
            (dir, segs_compiled)
        };

        glob_walk(&start_dir, &segments, 0, zflags, &mut matched_paths, gitignore.as_ref());
    }

    if matched_paths.is_empty() {
        if zflags.contains(ZlobFlags::NOCHECK) {
            matched_paths.push(pat_str.to_string());
        } else {
            return ZLOB_NOMATCH;
        }
    }

    if !zflags.contains(ZlobFlags::NOSORT) {
        matched_paths.sort();
    }

    unsafe { allocate_zlob_results(matched_paths, pzlob) };
    0
}

fn split_pattern_start(pattern: &str) -> (PathBuf, Vec<String>) {
    let normalized = pattern.replace('\\', "/");
    let parts: Vec<String> = normalized.split('/').map(|s| s.to_string()).collect();
    if normalized.starts_with('/') {
        (PathBuf::from("/"), parts[1..].to_vec())
    } else if !parts.is_empty() && parts[0].contains(':') {
        let drive = &parts[0];
        (PathBuf::from(format!("{}/", drive)), parts[1..].to_vec())
    } else {
        (PathBuf::from("."), parts)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_has_wildcards(pattern: *const c_char, flags: c_int) -> c_int {
    let pat_str = match unsafe { CStr::from_ptr(pattern) }.to_str() {
        Ok(s) => s,
        Err(_) => return 0,
    };
    if has_wildcards(pat_str, ZlobFlags::from_bits_truncate(flags)) {
        1
    } else {
        0
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_match_paths_slice(
    pattern: *const zlob_slice_t,
    paths: *const zlob_slice_t,
    path_count: usize,
    flags: c_int,
    pzlob: *mut zlob_t,
) -> c_int {
    let pat_slice = unsafe { *pattern };
    let pat_bytes = unsafe { std::slice::from_raw_parts(pat_slice.ptr, pat_slice.len) };
    let pat_str = std::str::from_utf8(pat_bytes).unwrap_or("");

    let paths_slice = unsafe { std::slice::from_raw_parts(paths, path_count) };
    let mut input_paths = Vec::new();
    for p_slice in paths_slice {
        let p_bytes = unsafe { std::slice::from_raw_parts(p_slice.ptr, p_slice.len) };
        input_paths.push(std::str::from_utf8(p_bytes).unwrap_or(""));
    }

    let zflags = ZlobFlags::from_bits_truncate(flags);
    let expanded = expand_braces(pat_str);

    let mut matched = Vec::new();
    for path in input_paths {
        let mut is_match = false;
        for pat in &expanded {
            let matcher = PurePatternMatcher::compile(pat, zflags);
            if matcher.matches(path, zflags) {
                is_match = true;
                break;
            }
        }
        if is_match {
            matched.push(path.to_string());
        }
    }

    if matched.is_empty() {
        if zflags.contains(ZlobFlags::NOCHECK) {
            matched.push(pat_str.to_string());
        } else {
            return ZLOB_NOMATCH;
        }
    }

    if !zflags.contains(ZlobFlags::NOSORT) {
        matched.sort();
    }

    unsafe { allocate_zlob_results(matched, pzlob) };
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_match_paths_at_slice(
    base_path: *const zlob_slice_t,
    pattern: *const zlob_slice_t,
    paths: *const zlob_slice_t,
    path_count: usize,
    flags: c_int,
    pzlob: *mut zlob_t,
) -> c_int {
    let base_slice = unsafe { *base_path };
    let base_bytes = unsafe { std::slice::from_raw_parts(base_slice.ptr, base_slice.len) };
    let base_str = std::str::from_utf8(base_bytes).unwrap_or("");

    let pat_slice = unsafe { *pattern };
    let pat_bytes = unsafe { std::slice::from_raw_parts(pat_slice.ptr, pat_slice.len) };
    let pat_str = std::str::from_utf8(pat_bytes).unwrap_or("");

    let paths_slice = unsafe { std::slice::from_raw_parts(paths, path_count) };
    let mut input_paths = Vec::new();
    for p_slice in paths_slice {
        let p_bytes = unsafe { std::slice::from_raw_parts(p_slice.ptr, p_slice.len) };
        input_paths.push(std::str::from_utf8(p_bytes).unwrap_or(""));
    }

    let zflags = ZlobFlags::from_bits_truncate(flags);
    let expanded = expand_braces(pat_str);

    let mut matched = Vec::new();
    for path in input_paths {
        let rel_path = if path.starts_with(base_str) {
            let rest = &path[base_str.len()..];
            if rest.starts_with('/') {
                &rest[1..]
            } else {
                rest
            }
        } else {
            path
        };

        let mut is_match = false;
        for pat in &expanded {
            let matcher = PurePatternMatcher::compile(pat, zflags);
            if matcher.matches(rel_path, zflags) {
                is_match = true;
                break;
            }
        }
        if is_match {
            matched.push(path.to_string());
        }
    }

    if matched.is_empty() {
        if zflags.contains(ZlobFlags::NOCHECK) {
            matched.push(pat_str.to_string());
        } else {
            return ZLOB_NOMATCH;
        }
    }

    if !zflags.contains(ZlobFlags::NOSORT) {
        matched.sort();
    }

    unsafe { allocate_zlob_results(matched, pzlob) };
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_pattern_compile_slice(
    pattern: *const zlob_slice_t,
    flags: c_int,
) -> *mut zlob_pattern_t {
    let pat_slice = unsafe { *pattern };
    let pat_bytes = unsafe { std::slice::from_raw_parts(pat_slice.ptr, pat_slice.len) };
    let pat_str = std::str::from_utf8(pat_bytes).unwrap_or("");
    let zflags = ZlobFlags::from_bits_truncate(flags);

    let expanded = expand_braces(pat_str);
    let mut matchers = Vec::new();
    for pat in expanded {
        matchers.push(PurePatternMatcher::compile(&pat, zflags));
    }

    let compiled = Box::new(zlob_pattern_t { matchers, flags });
    Box::into_raw(compiled)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_pattern_free(p: *mut zlob_pattern_t) {
    if !p.is_null() {
        unsafe { let _ = Box::from_raw(p); }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_pattern_matches(
    p: *const zlob_pattern_t,
    path: *const c_char,
    path_len: usize,
    flags: c_int,
) -> c_int {
    if p.is_null() {
        return 0;
    }
    let path_bytes = if path.is_null() || path_len == 0 {
        &[]
    } else {
        unsafe { std::slice::from_raw_parts(path as *const u8, path_len) }
    };
    let path_str = std::str::from_utf8(path_bytes).unwrap_or("");
    let zflags = ZlobFlags::from_bits_truncate(flags);

    unsafe {
        for matcher in &(*p).matchers {
            if matcher.matches(path_str, zflags) {
                return 1;
            }
        }
    }
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_pattern_match_paths_slice(
    p: *const zlob_pattern_t,
    paths: *const zlob_slice_t,
    path_count: usize,
    flags: c_int,
    out: *mut zlob_t,
) -> c_int {
    if p.is_null() {
        return ZLOB_ABORTED;
    }
    let paths_slice = unsafe { std::slice::from_raw_parts(paths, path_count) };
    let mut matched = Vec::new();
    let zflags = ZlobFlags::from_bits_truncate(flags);

    for p_slice in paths_slice {
        let p_bytes = unsafe { std::slice::from_raw_parts(p_slice.ptr, p_slice.len) };
        let path_str = std::str::from_utf8(p_bytes).unwrap_or("");
        let mut is_match = false;
        unsafe {
            for matcher in &(*p).matchers {
                if matcher.matches(path_str, zflags) {
                    is_match = true;
                    break;
                }
            }
        }
        if is_match {
            matched.push(path_str.to_string());
        }
    }

    if matched.is_empty() {
        return ZLOB_NOMATCH;
    }
    unsafe { allocate_zlob_results(matched, out) };
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_pattern_match_paths_at_slice(
    p: *const zlob_pattern_t,
    base_path: *const zlob_slice_t,
    paths: *const zlob_slice_t,
    path_count: usize,
    flags: c_int,
    out: *mut zlob_t,
) -> c_int {
    if p.is_null() {
        return ZLOB_ABORTED;
    }
    let base_slice = unsafe { *base_path };
    let base_bytes = unsafe { std::slice::from_raw_parts(base_slice.ptr, base_slice.len) };
    let base_str = std::str::from_utf8(base_bytes).unwrap_or("");

    let paths_slice = unsafe { std::slice::from_raw_parts(paths, path_count) };
    let mut matched = Vec::new();
    let zflags = ZlobFlags::from_bits_truncate(flags);

    for p_slice in paths_slice {
        let p_bytes = unsafe { std::slice::from_raw_parts(p_slice.ptr, p_slice.len) };
        let path_str = std::str::from_utf8(p_bytes).unwrap_or("");
        let rel_path = if path_str.starts_with(base_str) {
            let rest = &path_str[base_str.len()..];
            if rest.starts_with('/') {
                &rest[1..]
            } else {
                rest
            }
        } else {
            path_str
        };

        let mut is_match = false;
        unsafe {
            for matcher in &(*p).matchers {
                if matcher.matches(rel_path, zflags) {
                    is_match = true;
                    break;
                }
            }
        }
        if is_match {
            matched.push(path_str.to_string());
        }
    }

    if matched.is_empty() {
        return ZLOB_NOMATCH;
    }
    unsafe { allocate_zlob_results(matched, out) };
    0
}

unsafe fn allocate_indices_results(indices: Vec<usize>, out: *mut zlob_indices_t) {
    unsafe {
        (*out).count = indices.len();
        let mut boxed = indices.into_boxed_slice();
        (*out).indices = boxed.as_mut_ptr();
        std::mem::forget(boxed);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_indices_free(out: *mut zlob_indices_t) {
    if out.is_null() {
        return;
    }
    unsafe {
        let count = (*out).count;
        if count > 0 && !(*out).indices.is_null() {
            let _ = Vec::from_raw_parts((*out).indices, count, count);
        }
        (*out).count = 0;
        (*out).indices = std::ptr::null_mut();
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_pattern_match_paths_indices_slice(
    p: *const zlob_pattern_t,
    paths: *const zlob_slice_t,
    path_count: usize,
    flags: c_int,
    out: *mut zlob_indices_t,
) -> c_int {
    if p.is_null() {
        return ZLOB_ABORTED;
    }
    let paths_slice = unsafe { std::slice::from_raw_parts(paths, path_count) };
    let mut matched = Vec::new();
    let zflags = ZlobFlags::from_bits_truncate(flags);

    for (i, p_slice) in paths_slice.iter().enumerate() {
        let p_bytes = unsafe { std::slice::from_raw_parts(p_slice.ptr, p_slice.len) };
        let path_str = std::str::from_utf8(p_bytes).unwrap_or("");
        let mut is_match = false;
        unsafe {
            for matcher in &(*p).matchers {
                if matcher.matches(path_str, zflags) {
                    is_match = true;
                    break;
                }
            }
        }
        if is_match {
            matched.push(i);
        }
    }

    unsafe { allocate_indices_results(matched, out) };
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_pattern_match_paths_indices_at_slice(
    p: *const zlob_pattern_t,
    base_path: *const zlob_slice_t,
    paths: *const zlob_slice_t,
    path_count: usize,
    flags: c_int,
    out: *mut zlob_indices_t,
) -> c_int {
    if p.is_null() {
        return ZLOB_ABORTED;
    }
    let base_slice = unsafe { *base_path };
    let base_bytes = unsafe { std::slice::from_raw_parts(base_slice.ptr, base_slice.len) };
    let base_str = std::str::from_utf8(base_bytes).unwrap_or("");

    let paths_slice = unsafe { std::slice::from_raw_parts(paths, path_count) };
    let mut matched = Vec::new();
    let zflags = ZlobFlags::from_bits_truncate(flags);

    for (i, p_slice) in paths_slice.iter().enumerate() {
        let p_bytes = unsafe { std::slice::from_raw_parts(p_slice.ptr, p_slice.len) };
        let path_str = std::str::from_utf8(p_bytes).unwrap_or("");
        let rel_path = if path_str.starts_with(base_str) {
            let rest = &path_str[base_str.len()..];
            if rest.starts_with('/') {
                &rest[1..]
            } else {
                rest
            }
        } else {
            path_str
        };

        let mut is_match = false;
        unsafe {
            for matcher in &(*p).matchers {
                if matcher.matches(rel_path, zflags) {
                    is_match = true;
                    break;
                }
            }
        }
        if is_match {
            matched.push(i);
        }
    }

    unsafe { allocate_indices_results(matched, out) };
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_match_paths_indices_slice(
    pattern: *const zlob_slice_t,
    paths: *const zlob_slice_t,
    path_count: usize,
    flags: c_int,
    out: *mut zlob_indices_t,
) -> c_int {
    let pat_slice = unsafe { *pattern };
    let pat_bytes = unsafe { std::slice::from_raw_parts(pat_slice.ptr, pat_slice.len) };
    let pat_str = std::str::from_utf8(pat_bytes).unwrap_or("");

    let paths_slice = unsafe { std::slice::from_raw_parts(paths, path_count) };
    let zflags = ZlobFlags::from_bits_truncate(flags);
    let expanded = expand_braces(pat_str);

    let mut matched = Vec::new();
    for (i, p_slice) in paths_slice.iter().enumerate() {
        let p_bytes = unsafe { std::slice::from_raw_parts(p_slice.ptr, p_slice.len) };
        let path_str = std::str::from_utf8(p_bytes).unwrap_or("");
        let mut is_match = false;
        for pat in &expanded {
            let matcher = PurePatternMatcher::compile(pat, zflags);
            if matcher.matches(path_str, zflags) {
                is_match = true;
                break;
            }
        }
        if is_match {
            matched.push(i);
        }
    }

    unsafe { allocate_indices_results(matched, out) };
    0
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_match_paths_indices_at_slice(
    base_path: *const zlob_slice_t,
    pattern: *const zlob_slice_t,
    paths: *const zlob_slice_t,
    path_count: usize,
    flags: c_int,
    out: *mut zlob_indices_t,
) -> c_int {
    let base_slice = unsafe { *base_path };
    let base_bytes = unsafe { std::slice::from_raw_parts(base_slice.ptr, base_slice.len) };
    let base_str = std::str::from_utf8(base_bytes).unwrap_or("");

    let pat_slice = unsafe { *pattern };
    let pat_bytes = unsafe { std::slice::from_raw_parts(pat_slice.ptr, pat_slice.len) };
    let pat_str = std::str::from_utf8(pat_bytes).unwrap_or("");

    let paths_slice = unsafe { std::slice::from_raw_parts(paths, path_count) };
    let zflags = ZlobFlags::from_bits_truncate(flags);
    let expanded = expand_braces(pat_str);

    let mut matched = Vec::new();
    for (i, p_slice) in paths_slice.iter().enumerate() {
        let p_bytes = unsafe { std::slice::from_raw_parts(p_slice.ptr, p_slice.len) };
        let path_str = std::str::from_utf8(p_bytes).unwrap_or("");
        let rel_path = if path_str.starts_with(base_str) {
            let rest = &path_str[base_str.len()..];
            if rest.starts_with('/') {
                &rest[1..]
            } else {
                rest
            }
        } else {
            path_str
        };

        let mut is_match = false;
        for pat in &expanded {
            let matcher = PurePatternMatcher::compile(pat, zflags);
            if matcher.matches(rel_path, zflags) {
                is_match = true;
                break;
            }
        }
        if is_match {
            matched.push(i);
        }
    }

    unsafe { allocate_indices_results(matched, out) };
    0
}

// ---------------------------------------------------------------------------
// Pure Rust Directory Walker Implementation
// ---------------------------------------------------------------------------

#[repr(C)]
#[derive(Debug, Copy, Clone)]
pub struct zlob_walk_options_t {
    pub flags: u32,
    pub meta_mask: u32,
    pub threads: u16,
    pub max_depth: u16,
    pub errfunc: Option<unsafe extern "C" fn(epath: *const c_char, eerrno: c_int) -> c_int>,
    pub pattern: *const c_char,
    pub pattern_flags: u32,
    pub extra_ignore: *const c_char,
}

#[repr(C)]
#[derive(Debug, Copy, Clone)]
pub struct zlob_walk_entry_t {
    pub path: *const c_char,
    pub path_len: usize,
    pub relative_offset: u32,
    pub basename_offset: u32,
    pub kind: u8,
    pub depth: u16,
    pub worker_id: u16,
    pub meta_valid: u32,
    pub size: u64,
    pub mtime_ns: i64,
    pub atime_ns: i64,
    pub ctime_ns: i64,
    pub btime_ns: i64,
    pub inode: u64,
    pub nlink: u32,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
}

#[repr(C)]
#[derive(Debug, Copy, Clone)]
pub struct zlob_walk_result_t {
    pub entries: *mut zlob_walk_entry_t,
    pub count: usize,
    pub _storage: *mut c_void,
}

pub type zlob_walk_cb = Option<
    unsafe extern "C" fn(entry: *const zlob_walk_entry_t, ctx: *mut c_void) -> c_int,
>;

pub struct WalkStorage {
    pub entries: Vec<zlob_walk_entry_t>,
    pub paths: Vec<CString>,
    pub rules: Option<*mut PureIgnoreRules>,
}

impl Drop for WalkStorage {
    fn drop(&mut self) {
        if let Some(ptr) = self.rules {
            if !ptr.is_null() {
                unsafe { let _ = Box::from_raw(ptr); }
            }
        }
    }
}

pub fn translate_segment(seg: &str, flags: ZlobFlags) -> Segment {
    if seg == "**" {
        Segment::DoubleStar
    } else if has_wildcards(seg, flags) {
        Segment::Wildcard(seg.to_string())
    } else {
        Segment::Literal(seg.to_string())
    }
}

#[derive(Clone, Debug)]
pub struct GitignorePattern {
    pub pattern: String,
    pub is_negated: bool,
    pub dir_only: bool,
    pub is_anchored: bool,
    pub has_double_star: bool,
    pub segments: Vec<Segment>,
}

impl GitignorePattern {
    pub fn parse(line: &str) -> Option<Self> {
        if line.is_empty() || line.starts_with('#') {
            return None;
        }
        let mut trimmed = line.trim_end();
        if trimmed.is_empty() {
            return None;
        }

        let mut is_negated = false;
        if trimmed.starts_with('!') {
            is_negated = true;
            trimmed = &trimmed[1..];
        }

        let mut dir_only = false;
        if trimmed.ends_with('/') {
            dir_only = true;
            trimmed = &trimmed[..trimmed.len() - 1];
        }

        let mut is_anchored = false;
        if trimmed.starts_with('/') {
            is_anchored = true;
            trimmed = &trimmed[1..];
        } else if trimmed.contains('/') {
            is_anchored = true;
        }

        let has_double_star = trimmed.contains("**");

        let matcher = PurePatternMatcher::compile(trimmed, ZlobFlags::EXTGLOB);

        Some(GitignorePattern {
            pattern: trimmed.to_string(),
            is_negated,
            dir_only,
            is_anchored,
            has_double_star,
            segments: matcher.segments,
        })
    }

    pub fn matches(&self, relative_path: &str, is_dir: bool) -> bool {
        if self.dir_only && !is_dir {
            return false;
        }

        let normalized = relative_path.replace('\\', "/");
        let components: Vec<&str> = normalized.split('/').filter(|s| !s.is_empty()).collect();
        if components.is_empty() {
            return false;
        }

        if self.is_anchored {
            if self.has_double_star && self.segments.last().map_or(false, |s| matches!(s, Segment::DoubleStar)) {
                if components.len() < self.segments.len() {
                    return false;
                }
            }
            match_path_components(&components, &self.segments, 0, 0, ZlobFlags::EXTGLOB)
        } else {
            let basename = components.last().unwrap();
            if self.pattern == *basename {
                true
            } else {
                matches_with_extglob(&self.pattern, basename, ZlobFlags::EXTGLOB)
            }
        }
    }
}

pub fn parse_rules_content(content: &str) -> Vec<GitignorePattern> {
    let mut patterns = Vec::new();
    for line in content.lines() {
        let line = line.trim_end_matches('\r');
        if let Some(pat) = GitignorePattern::parse(line) {
            patterns.push(pat);
        }
    }
    patterns
}

pub fn check_file(patterns: &[GitignorePattern], relative_path: &str, is_dir: bool) -> Option<bool> {
    for pat in patterns.iter().rev() {
        if pat.matches(relative_path, is_dir) {
            return Some(!pat.is_negated);
        }
    }
    None
}

struct ActiveIgnoreRules {
    rules: Arc<Vec<(String, Vec<GitignorePattern>)>>,
}

fn is_ignored_by_active_rules(
    rel_path: &str,
    is_dir: bool,
    active_rules: &ActiveIgnoreRules,
    extra_rules: &Option<Vec<GitignorePattern>>,
) -> bool {
    if let Some(extra) = extra_rules {
        if let Some(ignored) = check_file(extra, rel_path, is_dir) {
            return ignored;
        }
    }
    for (git_dir, patterns) in active_rules.rules.iter().rev() {
        let relative_to_git = if git_dir.is_empty() {
            rel_path
        } else if rel_path == git_dir {
            ""
        } else if rel_path.starts_with(git_dir) && rel_path.as_bytes().get(git_dir.len()) == Some(&b'/') {
            &rel_path[git_dir.len() + 1..]
        } else {
            continue;
        };

        if let Some(ignored) = check_file(patterns, relative_to_git, is_dir) {
            return ignored;
        }
    }
    false
}

struct WalkShared {
    inner: Mutex<WalkSharedInner>,
    condvar: Condvar,
    aborted: AtomicBool,
    quit_requested: AtomicBool,
    error_code: AtomicI32,
}

unsafe impl Send for WalkShared {}
unsafe impl Sync for WalkShared {}

struct WalkSharedInner {
    queue: VecDeque<(PathBuf, u16, Arc<ActiveIgnoreRules>)>,
    active_tasks: usize,
    by_dir: HashMap<String, Vec<GitignorePattern>>,
    visited: HashSet<(u64, u64)>,
    entries: Vec<zlob_walk_entry_t>,
    paths: Vec<CString>,
}

fn get_literal_prefix(pattern: &str) -> String {
    let mut prefix = String::new();
    let pat_trimmed = pattern.trim_start_matches('/');
    for c in pat_trimmed.chars() {
        if c == '*' || c == '?' || c == '[' || c == '{' {
            break;
        }
        prefix.push(c);
    }
    if let Some(last_slash) = prefix.rfind('/') {
        prefix[..=last_slash].to_string()
    } else {
        "".to_string()
    }
}

fn can_prune_dir(dir_rel_path: &str, literal_prefix: &str) -> bool {
    if literal_prefix.is_empty() {
        return false;
    }
    let dir_with_slash = if dir_rel_path.ends_with('/') {
        dir_rel_path.to_string()
    } else {
        format!("{}/", dir_rel_path)
    };

    if dir_with_slash.starts_with(literal_prefix) {
        return false;
    }
    if literal_prefix.starts_with(&dir_with_slash) {
        return false;
    }
    true
}

#[cfg(unix)]
fn populate_metadata(meta: &std::fs::Metadata, entry: &mut zlob_walk_entry_t, mask: u32) {
    use std::os::unix::fs::MetadataExt;
    entry.meta_valid = mask;
    if (mask & ZLOB_META_SIZE) != 0 {
        entry.size = meta.len();
    }
    if (mask & ZLOB_META_MTIME) != 0 {
        entry.mtime_ns = meta.mtime() * 1_000_000_000 + meta.mtime_nsec();
    }
    if (mask & ZLOB_META_ATIME) != 0 {
        entry.atime_ns = meta.atime() * 1_000_000_000 + meta.atime_nsec();
    }
    if (mask & ZLOB_META_CTIME) != 0 {
        entry.ctime_ns = meta.ctime() * 1_000_000_000 + meta.ctime_nsec();
    }
    if (mask & ZLOB_META_INODE) != 0 {
        entry.inode = meta.ino();
    }
    if (mask & ZLOB_META_NLINK) != 0 {
        entry.nlink = meta.nlink() as u32;
    }
    if (mask & ZLOB_META_MODE) != 0 {
        entry.mode = meta.mode() & 0o7777;
    }
    if (mask & ZLOB_META_UID) != 0 {
        entry.uid = meta.uid();
    }
    if (mask & ZLOB_META_GID) != 0 {
        entry.gid = meta.gid();
    }
}

#[cfg(not(unix))]
fn populate_metadata(meta: &std::fs::Metadata, entry: &mut zlob_walk_entry_t, mask: u32) {
    entry.meta_valid = mask;
    if (mask & ZLOB_META_SIZE) != 0 {
        entry.size = meta.len();
    }
    let get_ns = |time: Result<std::time::SystemTime, std::io::Error>| -> i64 {
        time.ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map(|d| d.as_nanos() as i64).unwrap_or(0)
    };
    if (mask & ZLOB_META_MTIME) != 0 {
        entry.mtime_ns = get_ns(meta.modified());
    }
    if (mask & ZLOB_META_ATIME) != 0 {
        entry.atime_ns = get_ns(meta.accessed());
    }
    if (mask & ZLOB_META_CTIME) != 0 {
        entry.ctime_ns = get_ns(meta.created());
    }
}

#[cfg(unix)]
fn get_dir_key(meta: &std::fs::Metadata) -> Option<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    Some((meta.dev(), meta.ino()))
}

#[cfg(not(unix))]
fn get_dir_key(_meta: &std::fs::Metadata) -> Option<(u64, u64)> {
    None
}

fn handle_dir_error(
    path: &Path,
    err: std::io::Error,
    shared: &Arc<WalkShared>,
    abort_on_error: bool,
    errfunc: SendErrFunc,
) -> bool {
    let errno = match err.raw_os_error() {
        Some(code) => code as c_int,
        None => 13, // ACCES / EACCES
    };

    let err_code = match err.kind() {
        std::io::ErrorKind::PermissionDenied => ZLOB_PERMISSION_DENIED,
        _ => ZLOB_ABORTED,
    };
    if abort_on_error {
        shared.error_code.store(err_code, Ordering::SeqCst);
    }

    if let Some(func) = errfunc.0 {
        let path_c = CString::new(path.to_string_lossy().to_string()).unwrap();
        let rc = unsafe { func(path_c.as_ptr(), errno) };
        if rc != 0 {
            shared.error_code.store(ZLOB_ABORTED, Ordering::SeqCst);
            return true;
        }
    }

    abort_on_error
}

fn process_task(
    (dir_path, depth, active_rules): (PathBuf, u16, Arc<ActiveIgnoreRules>),
    shared: &Arc<WalkShared>,
    worker_id: u16,
    cb: SendCb,
    ctx: SendVoidPtr,
    meta_mask: u32,
    flags: u32,
    max_depth: u16,
    walk_root: &Path,
    literal_prefix: &str,
    pattern_matchers: &[PurePatternMatcher],
    pattern_flags: u32,
    abort_on_error: bool,
    errfunc: SendErrFunc,
    extra_rules: &Option<Vec<GitignorePattern>>,
) {
    let entries = match std::fs::read_dir(&dir_path) {
        Ok(e) => e,
        Err(err) => {
            let abort = handle_dir_error(&dir_path, err, shared, abort_on_error, errfunc);
            if abort {
                shared.aborted.store(true, Ordering::SeqCst);
                shared.condvar.notify_all();
            }
            return;
        }
    };

    let mut parsed_patterns = Vec::new();
    let mut has_gitignore_or_ignore = false;

    if (flags & ZLOB_WALK_GITIGNORE as u32) != 0 {
        let gitignore_path = dir_path.join(".gitignore");
        if gitignore_path.exists() {
            if let Ok(content) = std::fs::read_to_string(&gitignore_path) {
                let parsed = parse_rules_content(&content);
                parsed_patterns.extend(parsed.clone());
                has_gitignore_or_ignore = true;

                let rel_dir = match dir_path.strip_prefix(walk_root) {
                    Ok(p) => p.to_string_lossy().replace('\\', "/"),
                    Err(_) => "".to_string(),
                };
                let mut inner = shared.inner.lock().unwrap();
                inner.by_dir.insert(rel_dir.clone(), parsed);
            }
        }
        let ignore_path = dir_path.join(".ignore");
        if ignore_path.exists() {
            if let Ok(content) = std::fs::read_to_string(&ignore_path) {
                let parsed = parse_rules_content(&content);
                parsed_patterns.extend(parsed.clone());
                has_gitignore_or_ignore = true;

                let rel_dir = match dir_path.strip_prefix(walk_root) {
                    Ok(p) => p.to_string_lossy().replace('\\', "/"),
                    Err(_) => "".to_string(),
                };
                let mut inner = shared.inner.lock().unwrap();
                inner.by_dir.entry(rel_dir).or_insert_with(Vec::new).extend(parsed);
            }
        }
    }

    let next_active_rules = if has_gitignore_or_ignore {
        let mut new_rules = (*active_rules.rules).clone();
        let rel_dir = match dir_path.strip_prefix(walk_root) {
            Ok(p) => p.to_string_lossy().replace('\\', "/"),
            Err(_) => "".to_string(),
        };
        new_rules.push((rel_dir, parsed_patterns));
        Arc::new(ActiveIgnoreRules {
            rules: Arc::new(new_rules),
        })
    } else {
        active_rules.clone()
    };

    let mut local_entries = Vec::new();
    let mut local_paths = Vec::new();
    let mut local_queue = Vec::new();

    for entry_res in entries {
        if shared.aborted.load(Ordering::SeqCst) {
            return;
        }

        let entry = match entry_res {
            Ok(e) => e,
            Err(_) => continue,
        };

        let name_os = entry.file_name();
        let name = name_os.to_string_lossy();
        if name == "." || name == ".." {
            continue;
        }

        if (flags & ZLOB_WALK_SKIP_HIDDEN as u32) != 0 {
            if name.starts_with('.') {
                continue;
            }
        }

        if (flags & ZLOB_WALK_GITIGNORE as u32) != 0 {
            if name == ".git" && (flags & ZLOB_WALK_KEEP_GIT_DIR as u32) == 0 {
                continue;
            }
        }

        let entry_path = entry.path();
        let meta = match std::fs::symlink_metadata(&entry_path) {
            Ok(m) => m,
            Err(_) => continue,
        };

        let is_dir = meta.is_dir();
        let is_symlink = meta.is_symlink();
        let mut kind_u8 = 1; // File
        if is_dir {
            kind_u8 = 2;
        } else if is_symlink {
            kind_u8 = 3;
        }

        let rel_path = match entry_path.strip_prefix(walk_root) {
            Ok(p) => p.to_string_lossy().replace('\\', "/"),
            Err(_) => "".to_string(),
        };

        if (flags & ZLOB_WALK_GITIGNORE as u32) != 0 || extra_rules.is_some() {
            if is_ignored_by_active_rules(&rel_path, is_dir, &next_active_rules, extra_rules) {
                continue;
            }
        }

        let mut skip_descend = false;
        if is_dir {
            if (flags & ZLOB_WALK_FOLLOW_SYMLINKS as u32) != 0 || !is_symlink {
                if let Some(key) = get_dir_key(&meta) {
                    let mut inner = shared.inner.lock().unwrap();
                    if !inner.visited.insert(key) {
                        skip_descend = true;
                    }
                }
            } else {
                skip_descend = true;
            }
        }

        let mut report = true;
        if !pattern_matchers.is_empty() {
            let mut matched = false;
            for matcher in pattern_matchers {
                if matcher.matches(&rel_path, ZlobFlags::from_bits_truncate(pattern_flags as i32)) {
                    matched = true;
                    break;
                }
            }
            if !matched {
                report = false;
            }
        }

        if (flags & ZLOB_WALK_NO_REPORT_DIRS as u32) != 0 && is_dir {
            report = false;
        }

        if report {
            let path_c = match CString::new(entry_path.to_string_lossy().to_string()) {
                Ok(c) => c,
                Err(_) => continue,
            };

            let path_len = path_c.as_bytes().len();
            let full_path_str = entry_path.to_string_lossy();
            let relative_offset = full_path_str.len() - rel_path.len();
            let basename_offset = full_path_str.len() - name.len();

            let mut walk_entry = zlob_walk_entry_t {
                path: std::ptr::null(),
                path_len,
                relative_offset: relative_offset as u32,
                basename_offset: basename_offset as u32,
                kind: kind_u8,
                depth: depth + 1,
                worker_id,
                meta_valid: 0,
                size: 0,
                mtime_ns: 0,
                atime_ns: 0,
                ctime_ns: 0,
                btime_ns: 0,
                inode: 0,
                nlink: 0,
                mode: 0,
                uid: 0,
                gid: 0,
            };

            populate_metadata(&meta, &mut walk_entry, meta_mask);

            let mut cb_rc = 0;
            if let Some(callback) = cb.0 {
                walk_entry.path = path_c.as_ptr();
                cb_rc = unsafe { callback(&walk_entry, ctx.0) };
                walk_entry.path = std::ptr::null();
            }

            if cb_rc == 1 {
                skip_descend = true;
            } else if cb_rc == 2 {
                shared.quit_requested.store(true, Ordering::SeqCst);
                shared.aborted.store(true, Ordering::SeqCst);
                shared.condvar.notify_all();
                return;
            }

            if cb.0.is_none() {
                local_entries.push(walk_entry);
                local_paths.push(path_c);
            }
        }

        if is_dir && !skip_descend && (max_depth == 0 || (depth + 1) < max_depth) {
            if !can_prune_dir(&rel_path, literal_prefix) {
                local_queue.push((entry_path, depth + 1, next_active_rules.clone()));
            }
        }
    }

    if !local_entries.is_empty() || !local_queue.is_empty() {
        let mut inner = shared.inner.lock().unwrap();
        inner.entries.extend(local_entries);
        inner.paths.extend(local_paths);
        inner.queue.extend(local_queue);
        shared.condvar.notify_all();
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_ignore_rules_free(rules: *mut c_void) {
    if !rules.is_null() {
        unsafe { let _ = Box::from_raw(rules as *mut PureIgnoreRules); }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_ignore_rules_match_path(rules: *mut c_void, path: *const c_char) -> c_int {
    unsafe {
        if rules.is_null() || path.is_null() {
            return 0;
        }
        let p_str = match CStr::from_ptr(path).to_str() {
            Ok(s) => s,
            Err(_) => return 0,
        };
        let normalized = p_str.replace('\\', "/");
        let ir = &*(rules as *const PureIgnoreRules);
        let full_path = if Path::new(&normalized).is_absolute() {
            PathBuf::from(&normalized)
        } else {
            ir.walk_root.join(&normalized)
        };
        if full_path.symlink_metadata().is_err() {
            return 1;
        }
        let is_dir = full_path.symlink_metadata().map(|m| m.is_dir()).unwrap_or_else(|_| normalized.ends_with('/'));
        if ir.is_ignored(&full_path, is_dir) {
            1
        } else {
            0
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_walk_max_workers(options: *const zlob_walk_options_t) -> usize {
    if options.is_null() {
        return 1;
    }
    unsafe {
        let threads = (*options).threads;
        if threads == 0 {
            thread::available_parallelism().map(|n| n.get()).unwrap_or(1)
        } else {
            threads as usize
        }
    }
}

unsafe fn core_walk(
    root: *const c_char,
    options: *const zlob_walk_options_t,
    cb: zlob_walk_cb,
    ctx: *mut c_void,
) -> Result<(Vec<zlob_walk_entry_t>, Vec<CString>, HashMap<String, Vec<GitignorePattern>>, Option<Vec<GitignorePattern>>), c_int> {
    unsafe {
        if root.is_null() {
            return Err(ZLOB_ABORTED);
        }

        let root_str = match CStr::from_ptr(root).to_str() {
            Ok(s) => s,
            Err(_) => return Err(ZLOB_ABORTED),
        };

        let (flags, meta_mask, threads, max_depth, errfunc, pattern, pattern_flags, extra_ignore) = if options.is_null() {
            (0, 0, 1, 0, None, std::ptr::null(), 0, std::ptr::null())
        } else {
            (
                (*options).flags,
                (*options).meta_mask,
                (*options).threads,
                (*options).max_depth,
                (*options).errfunc,
                (*options).pattern,
                (*options).pattern_flags,
                (*options).extra_ignore,
            )
        };

        let abort_on_error = (flags & ZLOB_WALK_ABORT_ON_ERROR as u32) != 0;

        let extra_patterns = if !extra_ignore.is_null() {
            let extra_str = CStr::from_ptr(extra_ignore).to_str().unwrap_or("");
            Some(parse_rules_content(extra_str))
        } else {
            None
        };

        let walk_root = Path::new(root_str);
        if !walk_root.exists() {
            if abort_on_error {
                return Err(ZLOB_PERMISSION_DENIED);
            } else {
                return Ok((Vec::new(), Vec::new(), HashMap::new(), extra_patterns));
            }
        }

        let (pattern_matchers, literal_prefix) = if !pattern.is_null() {
            let pat_str = CStr::from_ptr(pattern).to_str().unwrap_or("");
            let p_flags = ZlobFlags::from_bits_truncate(pattern_flags as i32);
            let expanded = if p_flags.contains(ZlobFlags::BRACE) {
                expand_braces(pat_str)
            } else {
                vec![pat_str.to_string()]
            };
            let mut matchers = Vec::new();
            let mut prefix = "".to_string();
            for p in expanded {
                if prefix.is_empty() {
                    prefix = get_literal_prefix(&p);
                }
                matchers.push(PurePatternMatcher::compile(&p, p_flags));
            }
            (matchers, prefix)
        } else {
            (Vec::new(), "".to_string())
        };

        let active_rules = Arc::new(ActiveIgnoreRules {
            rules: Arc::new(Vec::new()),
        });

        let shared = Arc::new(WalkShared {
            inner: Mutex::new(WalkSharedInner {
                queue: VecDeque::new(),
                active_tasks: 0,
                by_dir: HashMap::new(),
                visited: HashSet::new(),
                entries: Vec::new(),
                paths: Vec::new(),
            }),
            condvar: Condvar::new(),
            aborted: AtomicBool::new(false),
            quit_requested: AtomicBool::new(false),
            error_code: AtomicI32::new(0),
        });

        {
            let mut inner = shared.inner.lock().unwrap();
            inner.queue.push_back((walk_root.to_path_buf(), 0, active_rules));
        }

        let num_threads = if threads == 0 {
            thread::available_parallelism().map(|n| n.get()).unwrap_or(1)
        } else {
            threads as usize
        };

        let ctx_send = SendVoidPtr(ctx);
        let cb_send = SendCb(cb);
        let errfunc_send = SendErrFunc(errfunc);

        if num_threads == 1 {
            loop {
                if shared.aborted.load(Ordering::SeqCst) {
                    break;
                }
                let task = {
                    let mut inner = shared.inner.lock().unwrap();
                    inner.queue.pop_front()
                };
                if let Some(t) = task {
                    process_task(
                        t,
                        &shared,
                        0,
                        cb_send,
                        ctx_send,
                        meta_mask,
                        flags,
                        max_depth,
                        walk_root,
                        &literal_prefix,
                        &pattern_matchers,
                        pattern_flags,
                        abort_on_error,
                        errfunc_send,
                        &extra_patterns,
                    );
                } else {
                    break;
                }
            }
        } else {
            let mut workers = Vec::new();
            for id in 0..num_threads {
                let shared_c = shared.clone();
                let walk_root_c = walk_root.to_path_buf();
                let literal_prefix_c = literal_prefix.clone();
            let pattern_matchers_c = pattern_matchers.clone();
                let extra_patterns_c = extra_patterns.clone();
                let ctx_worker = ctx_send;
                let cb_worker = cb_send;
                let errfunc_worker = errfunc_send;

                let worker = thread::spawn(move || {
                    let shared = shared_c;
                    let walk_root = &walk_root_c;
                    let literal_prefix = &literal_prefix_c;
                let pattern_matchers = &pattern_matchers_c;
                    let extra_patterns = &extra_patterns_c;
                    let worker_ctx = ctx_worker;
                    let worker_cb = cb_worker;
                    let errfunc = errfunc_worker;

                    loop {
                        if shared.aborted.load(Ordering::SeqCst) {
                            return;
                        }
                        let mut inner = shared.inner.lock().unwrap();
                        loop {
                            if shared.aborted.load(Ordering::SeqCst) {
                                return;
                            }
                            if let Some(task) = inner.queue.pop_front() {
                                inner.active_tasks += 1;
                                drop(inner);

                                process_task(
                                    task,
                                    &shared,
                                    id as u16,
                                    worker_cb,
                                    worker_ctx,
                                    meta_mask,
                                    flags,
                                    max_depth,
                                    walk_root,
                                    literal_prefix,
                                pattern_matchers,
                                    pattern_flags,
                                    abort_on_error,
                                    errfunc,
                                    extra_patterns,
                                );

                                let mut inner_again = shared.inner.lock().unwrap();
                                inner_again.active_tasks -= 1;
                                shared.condvar.notify_all();
                                break;
                            } else if inner.active_tasks == 0 {
                                shared.condvar.notify_all();
                                return;
                            } else {
                                inner = shared.condvar.wait(inner).unwrap();
                            }
                        }
                    }
                });
                workers.push(worker);
            }

            for w in workers {
                let _ = w.join();
            }
        }

        let err_code = shared.error_code.load(Ordering::SeqCst);
        if err_code != 0 {
            return Err(err_code);
        }

    if shared.aborted.load(Ordering::SeqCst) && !shared.quit_requested.load(Ordering::SeqCst) {
            return Err(ZLOB_ABORTED);
        }

        let inner = match Arc::try_unwrap(shared) {
            Ok(s) => s.inner.into_inner().unwrap(),
            Err(_) => return Err(ZLOB_ABORTED),
        };

        Ok((inner.entries, inner.paths, inner.by_dir, extra_patterns))
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_walk(
    root: *const c_char,
    options: *const zlob_walk_options_t,
    cb: zlob_walk_cb,
    ctx: *mut c_void,
    out_rules: *mut *mut c_void,
) -> c_int {
    match unsafe { core_walk(root, options, cb, ctx) } {
        Ok((_, _, by_dir, extra)) => {
            if !out_rules.is_null() {
                let root_str = unsafe { CStr::from_ptr(root) }.to_str().unwrap_or("");
                let rules = Box::new(PureIgnoreRules {
                    by_dir,
                    extra,
                    walk_root: PathBuf::from(root_str),
                });
                unsafe { *out_rules = Box::into_raw(rules) as *mut c_void; }
            }
            0
        }
        Err(err) => err,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_walk_collect(
    root: *const c_char,
    options: *const zlob_walk_options_t,
    out: *mut zlob_walk_result_t,
) -> c_int {
    if out.is_null() {
        return ZLOB_ABORTED;
    }

    match unsafe { core_walk(root, options, None, std::ptr::null_mut()) } {
        Ok((entries, paths, by_dir, extra)) => {
            let root_str = unsafe { CStr::from_ptr(root) }.to_str().unwrap_or("");
            let rules = Box::into_raw(Box::new(PureIgnoreRules {
                by_dir,
                extra,
                walk_root: PathBuf::from(root_str),
            }));

            let mut storage = Box::new(WalkStorage {
                entries,
                paths,
                rules: Some(rules),
            });

            let flags = if options.is_null() { 0 } else { unsafe { (*options).flags } };
            if (flags & ZLOB_WALK_SORT as u32) != 0 {
                let mut zipped: Vec<(zlob_walk_entry_t, CString)> = storage.entries.drain(..).zip(storage.paths.drain(..)).collect();
                zipped.sort_by(|a, b| a.1.cmp(&b.1));
                let (entries, paths): (Vec<_>, Vec<_>) = zipped.into_iter().unzip();
                storage.entries = entries;
                storage.paths = paths;
            }

            for (i, entry) in storage.entries.iter_mut().enumerate() {
                entry.path = storage.paths[i].as_ptr();
            }

            unsafe {
                (*out).count = storage.entries.len();
                (*out).entries = storage.entries.as_mut_ptr();
                (*out)._storage = Box::into_raw(storage) as *mut c_void;
            }
            0
        }
        Err(err) => err,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_walk_result_free(result: *mut zlob_walk_result_t) {
    if result.is_null() {
        return;
    }
    unsafe {
        if !(*result)._storage.is_null() {
            let _ = Box::from_raw((*result)._storage as *mut WalkStorage);
        }
        (*result).count = 0;
        (*result).entries = std::ptr::null_mut();
        (*result)._storage = std::ptr::null_mut();
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn zlob_walk_result_ignore_rules(
    result: *const zlob_walk_result_t,
) -> *mut c_void {
    unsafe {
        if result.is_null() || (*result)._storage.is_null() {
            return std::ptr::null_mut();
        }
        let storage = &*((*result)._storage as *const WalkStorage);
        if let Some(rules_ptr) = storage.rules {
            if !rules_ptr.is_null() {
                let rules_ref = &*(rules_ptr as *const PureIgnoreRules);
                let cloned = Box::new(rules_ref.clone());
                return Box::into_raw(cloned) as *mut c_void;
            }
        }
        std::ptr::null_mut()
    }
}
