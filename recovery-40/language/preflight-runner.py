#!/usr/bin/env python3
"""Read the exact public tree for subject-move ownership and English correspondence.

This probe does not edit tracked files, execute archived research, fetch artifacts,
compile Lean, change a verification gate, or claim final repository acceptance.
"""
import collections
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import resource
import stat
import subprocess
import sys
import time

def need(value, message):
    if not value:
        raise ValueError(message)

def ident(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def encode(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()

def safe_name(name):
    need(isinstance(name, str) and name and "\0" not in name and "\\" not in name,
         "Invalid repository path")
    p = PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and str(p) == name,
         "Noncanonical repository path")
    return name

def read(root, name, maximum=16777216):
    p = root / safe_name(name)
    need(p.is_file() and not p.is_symlink(), "Missing regular file: " + name)
    need(p.stat().st_size <= maximum, "File limit: " + name)
    raw = p.read_bytes()
    need(len(raw) <= maximum, "File grew beyond limit: " + name)
    return raw

def bind(raw, expected, label):
    actual = ident(raw)
    need(all(actual.get(k) == v for k, v in expected.items()), "Identity differs: " + label)
    return actual

GIT_FAILURE_DIR = None

def git(root, *args):
    command = ["git", "-c", "core.preloadIndex=false", "-c", "index.threads=1",
               "-c", "core.packedGitLimit=256m", "-c", "core.packedGitWindowSize=32m",
               "-C", str(root), *args]
    environment = dict(os.environ)
    environment["GIT_OPTIONAL_LOCKS"] = "0"
    completed = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                               timeout=90, check=False, env=environment)
    if completed.returncode != 0:
        if GIT_FAILURE_DIR is not None:
            (GIT_FAILURE_DIR / "git-failure.stdout").write_bytes(completed.stdout)
            (GIT_FAILURE_DIR / "git-failure.stderr").write_bytes(completed.stderr)
        diagnostic = {"command": command, "returncode": completed.returncode,
                      "stdout": ident(completed.stdout), "stderr": ident(completed.stderr),
                      "stderr_display_complete": len(completed.stderr) <= 16384,
                      "stderr_display": completed.stderr[:16384].decode("utf-8", errors="replace")}
        if GIT_FAILURE_DIR is not None:
            (GIT_FAILURE_DIR / "git-failure.json").write_bytes(encode(diagnostic))
        print(json.dumps({"git_read_failure": diagnostic}), flush=True)
        raise ValueError("Git read failed: " + repr(args))
    need(len(completed.stdout) <= 33554432, "Git read output limit")
    return completed.stdout

def entries(raw):
    result = {}
    for entry in raw.split(b"\0"):
        if not entry:
            continue
        meta, name = entry.split(b"\t", 1)
        mode, kind, sha = meta.decode("ascii").split()
        path = safe_name(name.decode("utf-8"))
        need(path not in result and kind == "blob" and mode in ("100644", "100755"),
             "Duplicate or unsupported tracked entry: " + path)
        result[path] = {"mode": mode, "type": kind, "git_blob": sha}
    return result

def record_summary(row):
    raw = encode(row)
    return {"identity": ident(raw), "row": row if len(raw) <= 16384 else None,
            "qualification": "Canonical JSON row identity; original whole map remains authoritative."}

def main():
    started = time.monotonic()
    need(len(sys.argv) == 3, "Expected exact checkout and external evidence directory")
    controls = Path(__file__).resolve().parent
    cfg_raw = read(controls, "config.json")
    cfg = json.loads(cfg_raw)
    root = Path(sys.argv[1]).resolve()
    output = Path(sys.argv[2]).resolve()
    need(output != root and root not in output.parents, "Evidence must be outside source tree")
    output.mkdir(parents=True, exist_ok=False)
    global GIT_FAILURE_DIR
    GIT_FAILURE_DIR = output
    (output / "config.json").write_bytes(cfg_raw)
    (output / "subject-plan.json").write_bytes(read(controls, "subject-plan.json"))
    resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))
    resource.setrlimit(resource.RLIMIT_CPU, (240, 240))
    need(git(root, "rev-parse", "HEAD").decode().strip() == cfg["target"]["commit"], "Target commit")
    need(git(root, "rev-parse", "HEAD^{tree}").decode().strip() == cfg["target"]["tree"], "Target tree")
    need(git(root, "rev-parse", cfg["baseline"]["commit"] + "^{tree}").decode().strip()
         == cfg["baseline"]["tree"], "Baseline tree")
    current = entries(git(root, "ls-tree", "-rz", "--full-tree", "HEAD"))
    baseline = entries(git(root, "ls-tree", "-rz", "--full-tree", cfg["baseline"]["commit"]))
    need(len(current) == cfg["target"]["files"] and len(baseline) == cfg["baseline"]["files"],
         "Complete tree cardinalities")
    before_status = git(root, "status", "--porcelain=v1", "--untracked-files=no")
    need(before_status == b"", "Checkout is not clean before probe")
    plan_raw = read(controls, "subject-plan.json")
    bind(plan_raw, cfg["subject_plan"], "whole subject plan")
    plan = json.loads(plan_raw)
    need(len(plan["rows"]) == 120 and plan["moves"] == 84 and plan["mathematical_names_retained"] == 36,
         "Complete selected path disposition")
    map_raw = read(root, cfg["map_path"], 100663296)
    map_identity = bind(map_raw, cfg["map_before"], "whole preservation map")
    document = json.loads(map_raw)
    need(document["base_commit"] == cfg["baseline"]["commit"], "Map baseline")
    moves = {}
    additions = {}
    for number, row in enumerate(document["moves"]):
        old = safe_name(row["old_path"])
        need(old not in moves, "Duplicate baseline move")
        moves[old] = (number, row)
    for number, row in enumerate(document["new_files"]):
        path = safe_name(row["path"])
        need(path not in additions, "Duplicate declared addition")
        additions[path] = (number, row)
    reverse = {}
    for old, entry in baseline.items():
        destination = moves.get(old, (None, {}))[1].get("new_path", old)
        safe_name(destination)
        need(destination not in reverse, "Ambiguous baseline destination")
        reverse[destination] = (old, entry)
    ownership = []
    ownership_counts = collections.Counter()
    for row in plan["rows"]:
        path = row["old_path"]
        destination = row["new_path"]
        need(path in current, "Selected path is missing: " + path)
        actual = bind(read(root, path), row["identity"], "selected whole body " + path)
        need(current[path]["mode"] == row["mode"] and current[path]["git_blob"] == actual["git_blob"],
             "Selected tracked mode/blob")
        if row["operation"] == "R":
            need(destination not in current, "Rename destination already exists: " + destination)
        else:
            need(row["operation"] == "KEEP" and destination == path, "Unknown disposition")
        need(not (path in reverse and path in additions), "Selected owner collision")
        item = {"operation": row["operation"], "path": path, "destination": destination,
                "mode": row["mode"], "identity": actual}
        if path in reverse:
            old, entry = reverse[path]
            item.update({"owner": "BASELINE", "original_path": old, "baseline": entry})
            if old in moves:
                index, owner_row = moves[old]
                item.update({"collection": "moves", "index": index,
                             "declared_owner": record_summary(owner_row)})
        elif path in additions:
            index, owner_row = additions[path]
            item.update({"owner": "DECLARED_ADDITION", "collection": "new_files", "index": index,
                         "declared_owner": record_summary(owner_row)})
        else:
            item["owner"] = "UNDECLARED_PUBLIC_ADDITION"
        ownership.append(item)
        ownership_counts[(row["operation"], item["owner"])] += 1
    for path, expected in cfg["source_pins"].items():
        bind(read(root, path), expected, path)
    language_raw = read(root, cfg["language_path"])
    language_identity = bind(language_raw, cfg["language"], "whole language exceptions")
    exceptions = json.loads(language_raw)["exceptions"]
    need(len(exceptions) == cfg["language_rows"], "Complete language row count")
    sys.path.insert(0, str(root / "tools"))
    import research_catalog as catalog
    from check_documentation_language import validate_exceptions
    allowed, exception_errors = validate_exceptions(root, sorted(current), [])
    language = []
    failures = []
    all_language_bytes = 0
    for number, row in enumerate(exceptions):
        path, companion = row["path"], row["english_companion"]
        original_raw = read(root, path)
        companion_raw = read(root, companion)
        original_identity, companion_identity = ident(original_raw), ident(companion_raw)
        need(original_identity["sha256"] == row["sha256"], "Frozen source binding: " + path)
        need(path in current and companion in current, "Language pair outside exact tracked tree")
        need(current[path]["git_blob"] == original_identity["git_blob"] and
             current[companion]["git_blob"] == companion_identity["git_blob"], "Language tracked pair")
        all_language_bytes += len(original_raw) + len(companion_raw)
        need(all_language_bytes <= 268435456, "Language aggregate read limit")
        original = original_raw.decode("utf-8")
        reading_copy = companion_raw.decode("utf-8")
        item = {"index": number, "path": path, "english_companion": companion,
                "source": original_identity, "companion": companion_identity,
                "source_lines": len(original.splitlines()),
                "companion_lines": len(reading_copy.splitlines())}
        try:
            catalog.readable_source_fields({"path": path}, original, reading_copy, companion,
                                           companion_identity["sha256"])
            item["correspondence"] = "PASS"
        except ValueError as error:
            item["correspondence"] = "FAIL"
            item["error"] = str(error)
            failures.append(item)
        language.append(item)
    after_status = git(root, "status", "--porcelain=v1", "--untracked-files=no")
    need(after_status == before_status == b"", "Probe changed tracked repository files")
    need(ident(read(root, cfg["map_path"], 100663296)) == map_identity, "Probe changed map")
    result = {
        "schema": "p196.subject-ownership-and-language.preflight.v1",
        "status": "COMPLETE_WITH_ISSUES" if failures or exception_errors else "PASS",
        "target": cfg["target"], "baseline": cfg["baseline"], "map": map_identity,
        "subject_plan": ident(plan_raw), "selected_paths": ownership,
        "ownership_counts": [{"operation": k[0], "owner": k[1], "count": v}
                             for k, v in sorted(ownership_counts.items())],
        "language_manifest": language_identity, "language_rows": len(language),
        "language_allowed": len(allowed), "exception_errors": [e.format() for e in exception_errors],
        "language_correspondence_failures": failures,
        "complete_language_pairs": language,
        "source_mutations": 0, "elapsed_seconds": time.monotonic() - started,
        "qualification": "Read-only ownership and actual catalog-function preflight. No migration, "
                         "formal proof, full maintenance, or main publication acceptance."
    }
    raw = encode(result)
    (output / "preflight.json").write_bytes(raw)
    (output / "config.json").write_bytes(cfg_raw)
    (output / "subject-plan.json").write_bytes(plan_raw)
    print(json.dumps({"preflight_identity": ident(raw), "status": result["status"],
                      "ownership_counts": result["ownership_counts"],
                      "language_rows": len(language), "language_failures": len(failures),
                      "exception_errors": result["exception_errors"]}, sort_keys=True), flush=True)
    public = dict(result)
    del public["complete_language_pairs"]
    print("P196_PREFLIGHT_REPORT_BEGIN", flush=True)
    print(json.dumps(public, separators=(",", ":"), ensure_ascii=False), flush=True)
    print("P196_PREFLIGHT_REPORT_END", flush=True)
    return 1 if failures or exception_errors else 0

if __name__ == "__main__":
    raise SystemExit(main())
