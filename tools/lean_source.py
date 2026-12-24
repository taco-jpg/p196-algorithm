"""Shared lexical checks for active and archived Lean source.

These checks are an early warning, not a replacement for Lean compilation,
lean4checker kernel replay, or a declaration's axiom audit.
"""
import re

_STRING = re.compile(r'"(?:\\.|[^"\\])*"', re.S)


def strip(src):
    """Remove nested comments and strings, preserving comment newlines."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        candidates = ((src.find(t, i), t) for t in (("/-", "-/") if depth else ("/-", "--", '"')))
        j, token = min(((p, t) for p, t in candidates if p >= 0), default=(n, None))
        out.append("\n" * src.count("\n", i, j) if depth else src[i:j])
        if token is None: break
        i = j + len(token)
        if token == "/-": depth += 1
        elif depth: depth -= 1
        elif token == '"':
            string = _STRING.match(src, j)
            out.append('""'); i = string.end() if string else n
        else:  # line comment
            j = src.find("\n", i); i = n if j < 0 else j; continue
    return "".join(out)


BANNED = re.compile(r"(?<![\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s", re.M)
# The independent kernel replay remains the real guard against bypasses.
META = re.compile(r"set_option\s+debug\.|(?<![\w.'])(run_cmd|run_elab|run_meta|addDecl|addAndCompile|"
                  r"implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)"
                  r"(?![\w'])|@\[\s*extern", re.M)


def banned_matches(src):
    # Large generated certificates contain no candidate tokens. Native substring
    # search avoids running an anchored, Unicode-aware regex over megabytes of data.
    return BANNED.finditer(src) if any(t in src for t in ("sorry", "admit", "native_decide", "axiom")) else ()


def meta_matches(src):
    tokens = ("debug.", "run_cmd", "run_elab", "run_meta", "addDecl", "addAndCompile", "implemented_by",
              "unsafe", "modifyEnv", "setEnv", "initialize", "elab", "#eval", "extern")
    return META.finditer(src) if any(t in src for t in tokens) else ()


def imports(src):
    """Return imported module names after removing comments and strings."""
    return [m for line in re.findall(r"^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)", strip(src), re.M)
            for m in line.split()]
