#!/usr/bin/env python3
"""Export one exact full physical-ledger repair without changing a checkout."""
from pathlib import Path, PurePosixPath
import argparse
import copy
import gc
import hashlib
import json
import os
import resource
import signal
import stat
import subprocess
import sys

SPEC_PIN = {"git_blob": "23876f68dea2a3df87ce916f6315a8fdf6148717", "bytes": 980245,
            "sha256": "187f858ab180b3dd8d96b8431468f8633a1a141e45f399d17d326d328138b1a1"}
HEAD = "14dba374dc86ef1d1fcabbd638fba6eabbd557b7"
TREE = "be2841bee70cffe9a52ee156462cf5f93d19851d"
GENERATION = "136b612fb30ebcd3ce3b458660afbe4705175658"
GENERATION_TREE = "59bcad4272161dda842d21b1e0b1a3e2f0969d54"
BASELINE = "517b895d18591aaa1fb7730d1e016de89cc23153"
BASELINE_TREE = "b193c5ab4e7b8ac1a74d177cb43a082746c9b80c"
MANIFEST = "docs/history/physical_migration.json"
LOADER = "tools/physical_migration.py"
PRESERVATION = "docs/audit/preservation_changes.json"
GUARD = "lean/P196/Periodic/PeriodFour/Foundations/Guard.lean"
FILE_CAP = 192 * 1024 * 1024
TOTAL_CAP = 768 * 1024 * 1024
BLOB_CAP = 96 * 1024 * 1024
TREE_CAP = 32 * 1024 * 1024
ALLOWED = {"manifest.before.json", "manifest.after.json", "selected-bodies.jsonl",
           "manifest.patches.json", "repair-report.json", "selection.json", "failure.json"}
STATE = {"stage": "start", "original_manifest_authenticated": False,
         "outputs": {}, "repository_mutated": False, "git_mutated": False,
         "native_commands": 0, "completed_targets": 0}

class Refusal(ValueError):
    pass

def require(ok, label):
    if not ok:
        raise Refusal(label)

def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def authenticate(data, expected, label):
    actual = pin(data)
    require(all(expected.get(k) is None or expected[k] == actual[k]
                for k in ("bytes", "sha256", "git_blob")), "Identity mismatch: " + label)
    return actual

def unique_object(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def reject_constant(value):
    raise Refusal("Nonfinite JSON number: " + value)

DECODER = json.JSONDecoder(object_pairs_hook=unique_object, parse_constant=reject_constant)

def document(data):
    return json.loads(data.decode("utf-8", errors="strict"),
                      object_pairs_hook=unique_object, parse_constant=reject_constant)

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + "\n").encode("utf-8")

def path_name(name):
    require(isinstance(name, str) and name and "\0" not in name and "\\" not in name,
            "Invalid repository path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and str(p) == name,
            "Unsafe repository path: " + name)
    return name

def lower_limit(which, value):
    soft, hard = resource.getrlimit(which)
    cap = value if hard == resource.RLIM_INFINITY else min(value, hard)
    if soft != resource.RLIM_INFINITY:
        cap = min(cap, soft)
    resource.setrlimit(which, (cap, cap))

def install_limits():
    lower_limit(resource.RLIMIT_AS, 4 * 1024 * 1024 * 1024)
    lower_limit(resource.RLIMIT_CPU, 600)
    lower_limit(resource.RLIMIT_FSIZE, FILE_CAP)
    lower_limit(resource.RLIMIT_NOFILE, 64)
    def expired(signum, frame):
        raise Refusal("900-second preparation deadline exceeded")
    signal.signal(signal.SIGALRM, expired)
    signal.alarm(900)

def read_regular(path, cap, mode=None):
    require(path.is_file() and not path.is_symlink(), "Not a regular input: " + str(path))
    with path.open("rb") as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= cap, "Input bound or type")
        if mode:
            require(("100755" if before.st_mode & stat.S_IXUSR else "100644") == mode,
                    "Input executable mode mismatch: " + str(path))
        data = stream.read(cap + 1)
        after = os.fstat(stream.fileno())
    require(len(data) == before.st_size and len(data) <= cap and
            (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns), "Input changed while reading")
    return data

def repository_file(repo, name):
    name = path_name(name)
    p = repo / name
    require(p.resolve(strict=True).is_relative_to(repo), "Repository path escape")
    at = p
    while at != repo:
        require(not at.is_symlink(), "Repository symbolic link: " + name)
        at = at.parent
    return p

def git_read(repo, args, cap=TREE_CAP):
    env = os.environ.copy()
    env.update({"GIT_TERMINAL_PROMPT": "0", "GIT_NO_LAZY_FETCH": "1",
                "GIT_NO_REPLACE_OBJECTS": "1", "GIT_OPTIONAL_LOCKS": "0", "GIT_PAGER": "cat"})
    cmd = ["git", "--no-optional-locks", "--literal-pathspecs",
           "-c", "protocol.allow=never", "-c", "core.hooksPath=/dev/null",
           "-c", "core.fsmonitor=false", "-c", "core.untrackedCache=false", "-C", str(repo)] + args
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          env=env, timeout=45, check=False)
    require(proc.returncode == 0, "Read-only Git command failed: " + " ".join(args[:2]) +
            "; " + proc.stderr[:2048].decode("utf-8", errors="replace"))
    require(len(proc.stdout) <= cap and len(proc.stderr) <= 65536, "Read-only Git output bound")
    return proc.stdout

def git_tree(repo, commit, expected_tree):
    got = git_read(repo, ["rev-parse", "--verify", commit + "^{tree}"], 128).strip().decode("ascii")
    require(got == expected_tree, "Wrong fixed tree: " + commit)
    raw = git_read(repo, ["ls-tree", "-r", "-z", commit])
    result = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        header, encoded = record.split(b"\t", 1)
        mode, kind, blob = header.decode("ascii").split(" ")
        name = path_name(encoded.decode("utf-8", errors="strict"))
        require(name not in result and kind == "blob" and mode in {"100644", "100755"},
                "Unsupported or duplicate fixed leaf: " + name)
        require(len(blob) == 40 and all(c in "0123456789abcdef" for c in blob), "Invalid Git blob")
        result[name] = {"mode": mode, "git_blob": blob}
    return result

def exact_leaf(tree, name, identity, mode):
    require(tree.get(name) == {"mode": mode, "git_blob": identity["git_blob"]},
            "Fixed leaf tuple mismatch: " + name)

def baseline_blob(repo, identity):
    raw = git_read(repo, ["cat-file", "blob", identity], BLOB_CAP)
    require(pin(raw)["git_blob"] == identity, "Baseline Git object mismatch")
    return raw

def output_slot(out, name):
    require(name in ALLOWED and name not in STATE["outputs"], "Unexpected or repeated output")
    require(len(STATE["outputs"]) < 7, "Output count exceeded")
    p = out / name
    require(not p.exists(), "Output already exists; no overwrite")
    return p

def register_output(name, path):
    size = path.stat().st_size
    require(size <= FILE_CAP and sum(x["bytes"] for x in STATE["outputs"].values()) + size <= TOTAL_CAP,
            "Output aggregate or file bound exceeded")
    sha = hashlib.sha256()
    gitsha = hashlib.sha1(b"blob " + str(size).encode("ascii") + b"\0")
    seen = 0
    with path.open("rb") as stream:
        while True:
            block = stream.read(1024 * 1024)
            if not block:
                break
            seen += len(block)
            sha.update(block)
            gitsha.update(block)
    require(seen == size, "Output size changed during complete readback")
    value = {"bytes": seen, "sha256": sha.hexdigest(), "git_blob": gitsha.hexdigest()}
    STATE["outputs"][name] = value
    return value

def emit(out, name, data):
    require(len(data) <= FILE_CAP, "Output file bound: " + name)
    p = output_slot(out, name)
    with p.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    actual = register_output(name, p)
    require(actual == pin(data), "Whole output readback mismatch: " + name)
    return actual

def skip_ws(text, i):
    while i < len(text) and text[i] in " \r\n\t":
        i += 1
    return i

def parse_manifest(raw):
    """Parse every byte once, also retaining exact complete row text boundaries."""
    text = raw.decode("utf-8", errors="strict")
    i = skip_ws(text, 0)
    require(i < len(text) and text[i] == "{", "Manifest is not an object")
    i += 1
    result, locations, arrays = {}, {}, {}
    while True:
        i = skip_ws(text, i)
        if i < len(text) and text[i] == "}":
            close = i
            i += 1
            break
        key, i = DECODER.raw_decode(text, i)
        require(isinstance(key, str) and key not in result, "Duplicate or nonstring top-level key")
        i = skip_ws(text, i)
        require(i < len(text) and text[i] == ":", "Missing object colon")
        i = skip_ws(text, i + 1)
        if key in {"moves", "edits", "new_files"}:
            require(text[i] == "[", "Missing required array: " + key)
            begin = i
            i += 1
            rows, spans = [], []
            i = skip_ws(text, i)
            if text[i] != "]":
                while True:
                    start = i
                    value, end = DECODER.raw_decode(text, i)
                    require(isinstance(value, dict), "Non-object migration row")
                    rows.append(value)
                    spans.append((start, end))
                    i = skip_ws(text, end)
                    if text[i] == "]":
                        break
                    require(text[i] == ",", "Missing array comma")
                    i = skip_ws(text, i + 1)
                    require(text[i] != "]", "Trailing array comma")
            arrays[key] = {"begin": begin, "close": i}
            locations[key] = spans
            result[key] = rows
            i += 1
        else:
            result[key], i = DECODER.raw_decode(text, i)
        i = skip_ws(text, i)
        if text[i] == "}":
            close = i
            i += 1
            break
        require(text[i] == ",", "Missing top-level comma")
        i = skip_ws(text, i + 1)
        require(text[i] != "}", "Trailing top-level comma")
    require(skip_ws(text, i) == len(text), "Trailing non-whitespace manifest bytes")
    require(set(arrays) == {"moves", "edits", "new_files"}, "Required arrays absent")
    return text, result, locations, arrays, close

def forward(before, hunks):
    cursor = 0
    result = []
    for h in hunks:
        offset = h["offset"]
        old, new = h["old"].encode("utf-8"), h["new"].encode("utf-8")
        require(type(offset) is int and offset >= cursor and before[offset:offset+len(old)] == old,
                "Stale or overlapping baseline hunk")
        result.extend((before[cursor:offset], new))
        cursor = offset + len(old)
    result.append(before[cursor:])
    return b"".join(result)

def exact_hunk(before, after):
    """One bounded, reversible maximal-shared-prefix/suffix UTF-8 byte hunk."""
    before.decode("utf-8", errors="strict")
    after.decode("utf-8", errors="strict")
    if before == after:
        return []
    prefix = 0
    bound = min(len(before), len(after))
    while prefix < bound and before[prefix] == after[prefix]:
        prefix += 1
    while prefix and ((prefix < len(before) and before[prefix] & 0xC0 == 0x80) or
                      (prefix < len(after) and after[prefix] & 0xC0 == 0x80)):
        prefix -= 1
    suffix = 0
    while suffix < min(len(before), len(after)) - prefix and before[-suffix-1] == after[-suffix-1]:
        suffix += 1
    while suffix and (((len(before)-suffix < len(before)) and
                       before[len(before)-suffix] & 0xC0 == 0x80) or
                      ((len(after)-suffix < len(after)) and
                       after[len(after)-suffix] & 0xC0 == 0x80)):
        suffix -= 1
    old_end, new_end = len(before)-suffix, len(after)-suffix
    h = {"offset": prefix, "old": before[prefix:old_end].decode("utf-8"),
         "new": after[prefix:new_end].decode("utf-8")}
    require(forward(before, [h]) == after, "Whole byte hunk forward failure")
    return [h]

def exact_current_delta(spec, generation, current):
    expected = {}
    for item in spec["targets"]:
        kind = item["kind"]
        if kind == "root_literal_rename":
            require(item["n_path"] != item["current_path"], "Ineffective exact rename")
            expected[item["n_path"]] = ({"mode": item["mode"], "git_blob": item["n_identity"]["git_blob"]}, None)
            expected[item["current_path"]] = (None, {"mode": item["mode"], "git_blob": item["current_identity"]["git_blob"]})
        elif kind in {"root_tool_edit", "guard_105_bytes"}:
            expected[item["current_path"]] = ({"mode": item["mode"], "git_blob": item["n_identity"]["git_blob"]},
                                             {"mode": item["mode"], "git_blob": item["current_identity"]["git_blob"]})
    actual = {p: (generation.get(p), current.get(p)) for p in generation.keys() | current.keys()
              if generation.get(p) != current.get(p)}
    require(actual == expected and len(actual) == 39, "Current checkout has an unselected tree change")
    return {"add": sum(a is None for a, b in actual.values()),
            "modify": sum(a is not None and b is not None for a, b in actual.values()),
            "delete": sum(b is None for a, b in actual.values())}

def update_identity(row, baseline, after, mode, provenance, is_move):
    result = copy.deepcopy(row)
    baseline_id = pin(baseline)
    for key, value in (("old_blob", baseline_id["git_blob"]), ("old_bytes", len(baseline)),
                       ("old_sha256", baseline_id["sha256"]), ("old_mode", mode)):
        require(key not in result or result[key] == value,
                "Existing baseline metadata requires separate review: " + key)
    for key in ("transformations", "transformation"):
        if key in result:
            historical = "historical_previous_" + key
            require(historical not in result, "Historical metadata key collision")
            result[historical] = result.pop(key)
    result["old_blob"] = pin(baseline)["git_blob"]
    result["new_blob"] = pin(after)["git_blob"]
    result["old_bytes"] = len(baseline)
    result["new_bytes"] = len(after)
    result["old_sha256"] = hashlib.sha256(baseline).hexdigest()
    result["new_sha256"] = hashlib.sha256(after).hexdigest()
    result["old_mode"] = mode
    result["new_mode"] = mode
    result["content_status"] = ("literal-baseline-payload" if baseline == after
                                else "exact-baseline-to-accepted-current-content-edits")
    result["accepted_continuation"] = provenance
    if not is_move:
        result["content_edits"] = exact_hunk(baseline, after)
    elif "content_edits" in result:
        if baseline == after:
            result.pop("content_edits")
        else:
            result["content_edits"] = exact_hunk(baseline, after)
    return result

def row_text(row):
    return json.dumps(row, ensure_ascii=False, indent=2, allow_nan=False).replace("\n", "\n    ")

def array_splices(text, name, spans, bounds, replacements, deletions, additions):
    edits = []
    n = len(spans)
    require(set(replacements).isdisjoint(deletions), "Replace/delete overlap")
    require(all(0 <= i < n for i in set(replacements) | set(deletions)), "Array index outside domain")
    survivors = [i for i in range(n) if i not in deletions]
    last = survivors[-1] if survivors else None
    for i, row in replacements.items():
        start, end = spans[i]
        edits.append((start, end, row_text(row), name + "/replace/" + str(i)))
    # A contiguous deletion block before a surviving row consumes only its own rows and separators.
    i = 0
    while i < n:
        if i not in deletions:
            i += 1
            continue
        first = i
        while i < n and i in deletions:
            i += 1
        if i < n:
            edits.append((spans[first][0], spans[i][0], "", name + "/delete/" + str(first)))
    if additions or (n and (last is None or last != n-1)):
        if last is None:
            start = bounds["begin"] + 1
            prefix = "\n    " if additions else ""
        else:
            start = spans[last][1]
            prefix = ",\n    " if additions else ""
        body = prefix + ",\n    ".join(row_text(x) for x in additions)
        body += "\n  " if additions or last is not None else ""
        edits.append((start, bounds["close"], body, name + "/tail"))
    return edits

def byte_patches(original, text, splices):
    splices.sort(key=lambda r: (r[0], r[1]))
    result, cursor, byte_cursor = [], 0, 0
    for start, end, new, role in splices:
        require(start >= cursor and end >= start, "Overlapping row splices")
        byte_cursor += len(text[cursor:start].encode("utf-8"))
        old = text[start:end]
        old_bytes = old.encode("utf-8")
        require(original[byte_cursor:byte_cursor+len(old_bytes)] == old_bytes, "UTF-8 row boundary mismatch")
        if old != new:
            result.append({"offset": byte_cursor, "old": old, "new": new, "role": role})
        byte_cursor += len(old_bytes)
        cursor = end
    return result

def logical_current_check(migration, baseline, current):
    errors = []
    owners = {}
    for old, original in baseline.items():
        dest = migration.resolve(old)
        if dest in owners:
            errors.append("Baseline destination collision: " + dest)
        owners[dest] = old
        actual = current.get(dest)
        if actual is None or actual["mode"] != original["mode"]:
            errors.append("Absent or mode-changed baseline destination: " + dest)
            continue
        move = migration.moves.get(old)
        edit = migration.edits.get(dest)
        row = move or edit
        if row:
            if row["old_blob"] != original["git_blob"] or row["new_blob"] != actual["git_blob"]:
                errors.append("Unreconciled baseline tuple: " + dest)
            if row["old_blob"] != row["new_blob"] and edit is None:
                errors.append("Missing current content edit: " + dest)
        elif actual["git_blob"] != original["git_blob"]:
            errors.append("Unrecorded current baseline change: " + dest)
    destinations = set(migration._old_for_new)
    for old, move in migration.moves.items():
        if old not in baseline:
            errors.append("Unowned move: " + old)
        if old != move["new_path"] and old not in destinations and old in current:
            errors.append("Old source remains: " + old)
    for path in migration.edits.keys() - destinations:
        if path not in baseline:
            errors.append("Unowned edit: " + path)
    for path, row in migration.new_files.items():
        if path in baseline or path in owners or path in migration.edits:
            errors.append("New-file ownership collision: " + path)
        if current.get(path) != {"mode": row["mode"], "git_blob": row["blob"]}:
            errors.append("Unreconciled new file: " + path)
    require(not errors, "Logical current-tree correspondence remains incomplete: " +
            json.dumps(errors[:20], ensure_ascii=False))
    return {"baseline_rows": len(baseline), "moves": len(migration.moves),
            "edits": len(migration.edits), "new_files": len(migration.new_files)}

def prepare(repo, spec_path, out):
    STATE["stage"] = "fixed-inputs"
    spec_raw = read_regular(spec_path, 2 * 1024 * 1024)
    authenticate(spec_raw, SPEC_PIN, "fixed complete specification")
    spec = document(spec_raw)
    require(spec["checkout"] == {"commit": HEAD, "tree": TREE} and
            spec["baseline"] == {"commit": BASELINE, "tree": BASELINE_TREE}, "Wrong fixed commits")
    require(spec["expected"]["targets"] == 425 and len(spec["targets"]) == 425, "Wrong finite target count")
    targets = spec["targets"]
    require(len({x["ledger_path"] for x in targets}) == len({x["current_path"] for x in targets}) == 425,
            "Target domain collision")
    require(git_read(repo, ["rev-parse", "--verify", "HEAD"], 128).strip().decode("ascii") == HEAD,
            "Wrong actual checkout HEAD")
    require(not git_read(repo, ["status", "--porcelain=v1", "-z", "--untracked-files=normal"]),
            "Input checkout is not clean")
    current = git_tree(repo, HEAD, TREE)
    generation = git_tree(repo, GENERATION, GENERATION_TREE)
    baseline = git_tree(repo, BASELINE, BASELINE_TREE)
    delta = exact_current_delta(spec, generation, current)
    require(delta == spec["expected"]["tree_delta_from_generation_base"], "Wrong exact later delta")
    for x in targets:
        exact_leaf(generation, x["n_path"], x["n_identity"], x["mode"])
        exact_leaf(current, x["current_path"], x["current_identity"], x["mode"])
        if x["ledger_path"] != x["n_path"]:
            require(x["ledger_path"] not in generation, "Supposed missing path exists at GenerationN")
        if x["n_path"] != x["current_path"]:
            require(x["n_path"] not in current, "Old renamed current path remains")
    for e in spec["accepted_binding_evidence"]:
        exact_leaf(generation, e["path"], e["expected_current"], e["mode"])
    exact_leaf(generation, MANIFEST, spec["manifest"]["before"], "100644")
    exact_leaf(current, MANIFEST, spec["manifest"]["before"], "100644")
    exact_leaf(current, LOADER, spec["loader"]["identity"], "100644")
    exact_leaf(current, PRESERVATION, spec["preservation"]["identity"], "100644")
    STATE["stage"] = "complete-original-manifest"
    original = read_regular(repository_file(repo, MANIFEST), BLOB_CAP, "100644")
    original_pin = authenticate(original, spec["manifest"]["before"], "complete original physical manifest")
    STATE["original_manifest_authenticated"] = True
    emit(out, "manifest.before.json", original)
    text, doc, locations, array_bounds, top_close = parse_manifest(original)
    require(doc.get("schema_version") == 1 and doc.get("base_commit") == BASELINE, "Wrong ledger baseline/schema")
    require("accepted_generation_n_continuation" not in doc, "Continuation key already exists")
    preserved = read_regular(repository_file(repo, PRESERVATION), BLOB_CAP, "100644")
    authenticate(preserved, spec["preservation"]["identity"], "literal historical preservation receipt")
    preserve_doc = document(preserved)
    require(len(preserve_doc["changes"]) == 227, "Historical approval domain changed")
    del preserved, preserve_doc
    loader_raw = read_regular(repository_file(repo, LOADER), 1024 * 1024, "100644")
    authenticate(loader_raw, spec["loader"]["identity"], "unchanged physical loader")
    namespace = {"__name__": "fixed_physical_migration_export", "__file__": str(repo / LOADER)}
    exec(compile(loader_raw, str(repo / LOADER), "exec"), namespace)
    migration = namespace["PhysicalMigration"](repo, doc)
    restore = namespace["restore_edits"]
    indices = {
        "moves": {r["old_path"]: i for i, r in enumerate(doc["moves"])},
        "edits": {migration.resolve(r["path"]): i for i, r in enumerate(doc["edits"])},
        "new_files": {r["path"]: i for i, r in enumerate(doc["new_files"])}}
    changes = {name: {} for name in indices}
    removed = {name: set() for name in indices}
    added = {name: [] for name in indices}
    summaries = []
    body_path = output_slot(out, "selected-bodies.jsonl")
    with body_path.open("xb") as bodies:
        for number, item in enumerate(targets):
            STATE["stage"] = "target:" + str(number) + ":" + item["ledger_path"]
            name, dest, mode = item["ledger_path"], item["current_path"], item["mode"]
            path_name(name); path_name(dest)
            after = read_regular(repository_file(repo, dest), BLOB_CAP, mode)
            after_id = authenticate(after, item["current_identity"], "whole current target " + dest)
            require(after.decode("utf-8").encode("utf-8") == after, "Non-UTF8 target")
            n_before = (after if item["n_identity"] == item["current_identity"]
                        else baseline_blob(repo, item["n_identity"]["git_blob"]))
            authenticate(n_before, item["n_identity"], "whole GenerationN target " + item["n_path"])
            if "complete_before" in item:
                require(n_before == item["complete_before"].encode("utf-8"), "Literal source before mismatch")
            if "complete_after" in item:
                require(after == item["complete_after"].encode("utf-8"), "Literal source after mismatch")
            if item["kind"] == "guard_105_bytes":
                ins = spec["guard_insertion"]
                payload = ins["text"].encode("utf-8")
                offset = ins["current_utf8"]
                require(len(payload) == 105 and n_before[:offset] + payload + n_before[offset:] == after,
                        "Guard is not the exact reviewed 105-byte insertion")
            old = migration.original_path(name)
            move = migration.moves.get(old)
            existing_edit = migration.edits.get(name)
            new_index = indices["new_files"].get(name)
            provenance = {"source_checkpoint": GENERATION, "current_checkpoint": HEAD,
                          "fixed_specification": SPEC_PIN, "ledger_before": original_pin,
                          "original_ledger_destination": name, "selected_kind": item["kind"],
                          "evidence": item["evidence"],
                          "status": "EXACT_SOURCE_CORRESPONDENCE_PENDING_CANONICAL_GATES_AND_NATIVE"}
            baseline_body, previous_body = None, None
            if old in baseline:
                require(new_index is None, "Baseline owner also declared as new file")
                entry = baseline[old]
                require(entry["mode"] == mode, "Baseline executable mode changed: " + old)
                baseline_body = baseline_blob(repo, entry["git_blob"])
                selected_old = move or existing_edit
                if selected_old:
                    require(selected_old["old_blob"] == entry["git_blob"], "Old ledger does not bind true baseline")
                    if "old_mode" in selected_old:
                        require(selected_old["old_mode"] == mode, "Old ledger baseline mode mismatch")
                if existing_edit and "content_edits" in existing_edit:
                    previous_body = forward(baseline_body, existing_edit["content_edits"])
                    require(pin(previous_body)["git_blob"] == existing_edit["new_blob"] and
                            restore(previous_body, existing_edit["content_edits"]) == baseline_body,
                            "Historical content_edits fail exact baseline replay: " + name)
                if baseline_body != after:
                    immutable = ((move or {}).get("immutable", False) or
                                 (existing_edit or {}).get("immutable", False) or
                                 (move or {}).get("reference_policy") == "historical" or
                                 (existing_edit or {}).get("reference_policy") == "historical" or
                                 (old.lower().endswith(namespace["_ARCHIVE_ENDINGS"]) and
                                  old not in namespace["_GENERATED_COMPRESSED"]))
                    require(not immutable, "Immutable source needs a separate disposition: " + old)
                if move is not None or dest != old:
                    if move is None:
                        m = {"old_path": old, "new_path": dest, "old_blob": entry["git_blob"],
                             "new_blob": after_id["git_blob"], "old_mode": mode, "new_mode": mode,
                             "reason": "Compose the exact accepted current location with the true unchanged baseline owner."}
                    else:
                        m = move
                    m = update_identity(m, baseline_body, after, mode, provenance, True)
                    m["old_path"], m["new_path"] = old, dest
                    if move is None:
                        added["moves"].append(m)
                    else:
                        changes["moves"][indices["moves"][old]] = m
                if baseline_body != after:
                    e = (existing_edit if existing_edit is not None else
                         {"path": dest, "old_blob": entry["git_blob"], "new_blob": after_id["git_blob"],
                          "reason": "Declare the exact previously accepted baseline-to-current body correspondence."})
                    e = update_identity(e, baseline_body, after, mode, provenance, False)
                    e["path"] = dest
                    require(forward(baseline_body, e["content_edits"]) == after and
                            restore(after, e["content_edits"]) == baseline_body, "Whole source inverse failure")
                    if existing_edit is None:
                        added["edits"].append(e)
                    else:
                        changes["edits"][indices["edits"][name]] = e
                elif existing_edit is not None:
                    removed["edits"].add(indices["edits"][name])
                classification = "baseline-owned"
            else:
                require(move is None and existing_edit is None, "Nonbaseline source masquerades as move/edit")
                require(dest not in baseline and dest not in migration._old_for_new and dest not in migration.edits,
                        "New current file collides with a baseline owner")
                row = (copy.deepcopy(doc["new_files"][new_index]) if new_index is not None else
                       {"path": dest, "blob": after_id["git_blob"], "mode": mode,
                        "reason": "Retain the exact accepted post-baseline source or literal relocated artifact."})
                row.update({"path": dest, "blob": after_id["git_blob"], "mode": mode,
                            "bytes": len(after), "sha256": after_id["sha256"],
                            "accepted_continuation": provenance})
                if new_index is None:
                    require(dest not in indices["new_files"], "Existing new-file destination collision")
                    added["new_files"].append(row)
                else:
                    changes["new_files"][new_index] = row
                classification = "post-baseline-owned"
            body_record = {"ledger_path": name, "current_path": dest, "original_path": old if baseline_body is not None else None,
                           "kind": item["kind"], "ownership": classification, "mode": mode,
                           "baseline": None if baseline_body is None else
                               {"identity": pin(baseline_body), "complete_utf8": baseline_body.decode("utf-8")},
                           "old_ledger_afterimage": None if previous_body is None else
                               {"identity": pin(previous_body), "complete_utf8": previous_body.decode("utf-8")},
                           "generation_before": {"identity": pin(n_before), "complete_utf8": n_before.decode("utf-8")},
                           "current_after": {"identity": after_id, "complete_utf8": after.decode("utf-8")},
                           "authority_or_native_acceptance": None}
            line = (json.dumps(body_record, ensure_ascii=False, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")
            require(bodies.tell() + len(line) <= FILE_CAP, "Selected complete bodies exceed fixed output cap")
            bodies.write(line)
            summaries.append({k: body_record[k] for k in
                              ("ledger_path", "current_path", "original_path", "kind", "ownership", "mode")})
            summaries[-1]["baseline_identity"] = None if baseline_body is None else pin(baseline_body)
            summaries[-1]["current_identity"] = after_id
            STATE["completed_targets"] = number + 1
        bodies.flush()
        os.fsync(bodies.fileno())
    register_output("selected-bodies.jsonl", body_path)
    STATE["stage"] = "minimal-complete-row-splices"
    final_counts = {k: len(doc[k]) - len(removed[k]) + len(added[k]) for k in indices}
    continuation = {"schema": "p196.physical-ledger.accepted-generation-continuation.v1",
                    "status": "SOURCE_BYTE_CORRESPONDENCE_ONLY_PENDING_CURRENT_GATES",
                    "fixed_specification": SPEC_PIN, "before_manifest": original_pin,
                    "unchanged_baseline": BASELINE, "generation_base": GENERATION, "current_source": HEAD,
                    "selected_paths": 425, "generation_failure_paths": 403,
                    "current_counts": final_counts, "historical_root_metadata_retained": True,
                    "historical_preservation_approvals_227_literal": True,
                    "source_inputs": spec["current_root_physical"],
                    "current_native_acceptance": None, "actual_canonical_gate_result": None}
    splices = []
    for name in indices:
        splices.extend(array_splices(text, name, locations[name], array_bounds[name],
                                     changes[name], removed[name], added[name]))
    require(top_close == len(text.rstrip())-1, "Top-level close does not bind whole document")
    insertion = ",\n  " + json.dumps("accepted_generation_n_continuation") + ": " + \
                json.dumps(continuation, ensure_ascii=False, indent=2).replace("\n", "\n  ") + "\n"
    # The preceding value already has whitespace before the final brace. A comma may legally follow it.
    splices.append((top_close, top_close, insertion, "top-level/accepted_generation_n_continuation"))
    patches = byte_patches(original, text, splices)
    repaired = forward(original, patches)
    require(len(repaired) <= FILE_CAP, "Complete repaired ledger exceeds fixed file cap")
    require(restore(repaired, patches) == original, "Complete manifest inverse failed")
    after_doc = document(repaired)
    require(after_doc["schema_version"] == doc["schema_version"] and after_doc["base_commit"] == BASELINE,
            "Immutable ledger schema or baseline changed")
    for key, value in doc.items():
        if key not in indices:
            require(after_doc[key] == value, "Unselected top-level metadata changed: " + key)
    for name in indices:
        expected_rows = [changes[name].get(i, row) for i, row in enumerate(doc[name]) if i not in removed[name]]
        expected_rows.extend(added[name])
        require(after_doc[name] == expected_rows, "Unselected row or order changed: " + name)
    after_migration = namespace["PhysicalMigration"](repo, after_doc)
    logical = logical_current_check(after_migration, baseline, current)
    require({k: logical[k] for k in indices} == final_counts, "After-domain count disagreement")
    repaired_pin = pin(repaired)
    STATE["stage"] = "whole-export"
    emit(out, "manifest.after.json", repaired)
    correspondence = {"schema": "p196.full-physical-ledger.executed-byte-patches.v1",
                      "manifest_before": original_pin, "manifest_after": repaired_pin,
                      "coordinate_unit": "original UTF-8 bytes", "forward": patches,
                      "inverse_rule": "unchanged tools/physical_migration.py restore_edits",
                      "whole_inverse_exact": True,
                      "all_bytes_outside_selected_complete_rows_and_one_continuation_literal": True,
                      "selected_complete_bodies": STATE["outputs"]["selected-bodies.jsonl"],
                      "baseline_fixed": BASELINE, "loader": spec["loader"]["identity"],
                      "repository_mutated": False, "native_acceptance": None}
    emit(out, "manifest.patches.json", json_bytes(correspondence))
    emit(out, "selection.json", json_bytes({"schema": "p196.full-physical-ledger.executed-selection.v1",
                                          "fixed_specification": SPEC_PIN, "paths": summaries,
                                          "changed_row_counts": {k: {"replaced": len(changes[k]),
                                                                    "removed": len(removed[k]),
                                                                    "added": len(added[k])} for k in indices}}))
    report = {"schema": "p196.full-physical-ledger.export-report.v1",
              "status": "EXACT_SOURCE_EXPORT_ONLY_CANONICAL_GATES_AND_NATIVE_PENDING",
              "checkout": spec["checkout"], "generation_base": spec["accepted_generation_base"],
              "baseline": spec["baseline"], "fixed_specification": SPEC_PIN,
              "whole_original_manifest_authenticated": True, "whole_original_json_parsed": True,
              "whole_manifest_forward_inverse": True, "selected_targets": 425,
              "whole_selected_baseline_source_inverses": True,
              "all_other_manifest_bytes_literal": True,
              "source_tree_delta": delta, "logical_current_tree_correspondence": logical,
              "loader_literal": spec["loader"]["identity"],
              "historical_preservation_receipt_literal": spec["preservation"]["identity"],
              "historical_approvals_preserved": 227,
              "output_identities_before_report": dict(STATE["outputs"]),
              "proposed_operations": [{"action": "M", "path": MANIFEST, "mode": "100644",
                                       "before": original_pin, "after": repaired_pin}],
              "canonical_physical_validate_execution": None,
              "canonical_audit_preservation_execution": None,
              "qualification": (
                  "Every selected body is the exact fixed accepted GenerationN body or named Root repair. "
                  "All 425 exact selected paths bind both Git trees; their true baseline bodies are authenticated. "
                  "The unchanged loader checks schema and complete source/manifest inverses. A complete metadata "
                  "comparison closes every baseline and declared new-file identity against the current fixed Git tree. "
                  "This is not execution of PhysicalMigration.validate() or audit_preservation.py on an applied checkout. "
                  "Those unchanged canonical gates, independent exported-afterimage review, and all required native "
                  "verification remain mandatory. No old historical approval or protection was weakened."),
              "repository_mutated": False, "git_objects_created": False, "refs_changed": False,
              "native_commands": 0, "actual_tree": None, "actual_commit": None, "authority": None}
    emit(out, "repair-report.json", json_bytes(report))
    require(not git_read(repo, ["status", "--porcelain=v1", "-z", "--untracked-files=normal"]),
            "Read-only export changed or observed changes in the checkout")
    STATE["stage"] = "complete"
    print(json.dumps({"status": report["status"], "manifest_after": repaired_pin,
                      "report": STATE["outputs"]["repair-report.json"],
                      "outputs": len(STATE["outputs"])}, sort_keys=True))
    return 0

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True)
    parser.add_argument("--spec", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    out, created = None, False
    try:
        install_limits()
        repo = Path(args.repo).resolve(strict=True)
        require(repo.is_dir(), "Repository directory is absent")
        out = Path(args.out).resolve()
        require(not out.is_relative_to(repo) and not repo.is_relative_to(out), "Output overlaps checkout")
        require(not out.exists() and out.parent.is_dir(), "Output must be a new bounded directory")
        out.mkdir(exist_ok=False)
        created = True
        return prepare(repo, Path(args.spec).resolve(strict=True), out)
    except Exception as error:
        failure = {"schema": "p196.full-physical-ledger.failure.v1", "status": "FAILED_NO_ACCEPTANCE",
                   "stage": STATE["stage"], "error_type": type(error).__name__,
                   "message": str(error)[:8192], "completed_targets": STATE["completed_targets"],
                   "original_manifest_authenticated": STATE["original_manifest_authenticated"],
                   "retained_outputs": dict(STATE["outputs"]), "repository_mutated": False,
                   "git_mutated": False, "native_commands": 0, "actual_manifest_after": None,
                   "actual_tree": None, "authority": None}
        if created and out is not None:
            failure["retained_file_names"] = sorted(p.name for p in out.iterdir() if p.is_file())
            try:
                emit(out, "failure.json", json_bytes(failure))
            except Exception as export_error:
                failure["failure_export_error"] = str(export_error)[:1024]
        print(json.dumps(failure, sort_keys=True))
        return 1
    finally:
        signal.alarm(0)

if __name__ == "__main__":
    raise SystemExit(main())
