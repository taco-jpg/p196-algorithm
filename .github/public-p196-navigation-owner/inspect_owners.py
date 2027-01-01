#!/usr/bin/env python3
"""Read-only exact manifest-owner and tracked-text reference inspection."""
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import time

INPUT = {"bytes":3811,"sha256":"05f540ad37e4ed8a9b074a7b69f65c99acfb3735c7f78ef031fcb7490e00e7bd","git_blob":"3ada37be41196b29f3229a13b6d6624eda041470"}
SCHEMA = "p196.public.navigation-owner-reference-inspection.v1"


def need(value, message):
    if not value:
        raise ValueError(message)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def canonical(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"),
                       allow_nan=False) + "\n").encode("utf-8")


def safe_name(name):
    need(isinstance(name, str) and name and not name.startswith("/") and "\\" not in name
         and "\0" not in name and all(p not in ("", ".", "..") for p in name.split("/")),
         "Unsafe selected path")
    return name


def read_beneath(root, name, cap):
    safe_name(name)
    path = root
    for part in name.split("/"):
        path = path / part
        need(not path.is_symlink(), "Symlink input")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        start = os.fstat(fd)
        need(stat.S_ISREG(start.st_mode) and start.st_size <= cap, "Regular bounded file")
        with os.fdopen(fd, "rb", closefd=False) as handle:
            raw = handle.read(cap + 1)
        end = os.fstat(fd)
        need(len(raw) == start.st_size and len(raw) <= cap
             and (start.st_dev, start.st_ino, start.st_size, start.st_mtime_ns, start.st_ctime_ns)
             == (end.st_dev, end.st_ino, end.st_size, end.st_mtime_ns, end.st_ctime_ns),
             "Whole stable input")
        return raw
    finally:
        os.close(fd)


def parse_tree(raw):
    need(raw.endswith(b"\0"), "Complete tree stream")
    result = {}
    for item in raw[:-1].split(b"\0"):
        header, name_raw = item.split(b"\t", 1)
        m = re.fullmatch(rb"([0-7]{6}) (blob) ([0-9a-f]{40}) +([0-9]+)", header)
        need(m is not None, "Exact typed Git leaf")
        name = safe_name(name_raw.decode("utf-8"))
        need(name not in result, "Duplicate tree path")
        mode = m[1].decode("ascii")
        need(mode in ("100644", "100755"), "Regular public leaf mode")
        result[name] = {"mode": mode, "type": "blob", "git_blob": m[3].decode("ascii"),
                        "bytes": int(m[4])}
    return result


def strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, list):
        for item in value:
            yield from strings(item)
    elif isinstance(value, dict):
        for key, item in value.items():
            yield key
            yield from strings(item)


def classify_rows(events, raw, carriers):
    counts = {"moves": 0, "edits": 0, "new_files": 0}
    selected = []
    exact_paths = {c["path"] for c in carriers}
    blobs = {c["identity"]["git_blob"] for c in carriers}
    names = {c["path"].rsplit("/", 1)[1] for c in carriers}
    for event in events:
        if event[0] != "row":
            continue
        _, collection, index, row, start, end = event
        need(collection in counts and index == counts[collection], "Complete ordered row census")
        counts[collection] += 1
        values = list(strings(row))
        direct = [p for p in exact_paths if row.get("path") == p or row.get("new_path") == p]
        exact_hits = sorted(set(values) & (exact_paths | blobs))
        filename_hits = sorted(n for n in names if any(n in value for value in values))
        if not (direct or exact_hits or filename_hits):
            continue
        need(len(selected) < 128 and end - start <= 1048576, "Bounded full selected rows")
        row_raw = raw[start:end]
        selected.append({"collection": collection, "index": index,
                         "offset": start, "end": end, "identity": identity(row_raw),
                         "complete_utf8": row_raw.decode("utf-8"), "parsed": row,
                         "exact_current_path": sorted(direct), "exact_value_matches": exact_hits,
                         "filename_matches": filename_hits})
    return counts, selected


def self_test(out):
    rows = [
        ("row", "moves", 0, {"old_path": "old", "new_path": "p/source", "new_blob": "a" * 40}, 0, 2),
        ("row", "new_files", 0, {"path": "p/addition", "blob": "b" * 40}, 0, 2)]
    carriers = [{"path": "p/source", "identity": {"git_blob": "a" * 40}},
                {"path": "p/addition", "identity": {"git_blob": "b" * 40}}]
    counts, picked = classify_rows(iter(rows), b"{}", carriers)
    need(counts == {"moves": 1, "edits": 0, "new_files": 1}
         and [r["collection"] for r in picked] == ["moves", "new_files"], "Owner-class fixture")
    cases = [{"name": "complete_distinct_owner_classes", "status": "PASS"}]
    for name, action in (
        ("duplicate_tree_path", lambda: parse_tree(
            (b"100644 blob " + b"a" * 40 + b" 2\tp\0") * 2)),
        ("truncated_tree_stream", lambda: parse_tree(b"100644 blob " + b"a" * 40 + b" 2\tp")),
        ("nonregular_tree_mode", lambda: parse_tree(b"120000 blob " + b"a" * 40 + b" 2\tp\0")),
        ("unsafe_relative_path", lambda: safe_name("../outside")),
        ("omitted_manifest_row", lambda: classify_rows(
            iter([("row", "new_files", 1, {"path": "p/addition"}, 0, 2)]), b"{}", carriers))):
        try:
            action()
        except (ValueError, TypeError):
            cases.append({"name": name, "status": "PASS"})
        else:
            raise ValueError("Expected refusal: " + name)
    raw = canonical({"schema": SCHEMA + ".cases", "cases": cases,
                     "count": 6, "failures": 0, "errors": 0, "skips": 0})
    (out / "cases.json").write_bytes(raw)
    need((out / "cases.json").read_bytes() == raw, "Case receipt readback")
    return {"identity": identity(raw), "cases": cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    repo = Path.cwd().resolve(strict=True)
    out = args.out.absolute()
    need(not out.exists() and not out.is_relative_to(repo), "New external probe evidence")
    out.mkdir(mode=0o700, parents=True)
    raw_input = args.input.read_bytes()
    need(identity(raw_input) == INPUT, "Exact inspection input")
    config = json.loads(raw_input)
    need(config["schema"] == SCHEMA and config["remote_writes"] is False
         and config["ref_writes"] is False and config["native_calls"] == 0, "Inspection-only contract")
    limits = config["limits"]
    started = time.monotonic()
    deadline = started + limits["probe_wall_seconds"]
    cases = self_test(out)
    calls = []
    def git_read(label, argv, codes=(0,)):
        need(time.monotonic() < deadline and len(calls) < 8, "Finite local Git command domain")
        stdout, stderr = out / (label + ".stdout"), out / (label + ".stderr")
        command = ["git", "-c", "core.quotePath=false"] + argv
        with stdout.open("xb") as so, stderr.open("xb") as se:
            process = subprocess.run(command, cwd=repo, stdin=subprocess.DEVNULL,
                                     stdout=so, stderr=se, check=False,
                                     timeout=max(0.001, min(limits["git_wall_seconds"],
                                                            deadline - time.monotonic())))
        raw = read_beneath(out, stdout.name, limits["git_stream_bytes"])
        err = read_beneath(out, stderr.name, limits["git_stream_bytes"])
        calls.append({"label": label, "argv": command, "returncode": process.returncode,
                      "stdout": identity(raw), "stderr": identity(err)})
        (out / "git-calls.json").write_bytes(canonical(calls))
        need(process.returncode in codes and not err, "Successful complete local Git read")
        return raw
    need(git_read("target-tree", ["rev-parse", "HEAD^{tree}"]).decode().strip()
         == config["target"]["tree"], "Exact current tree")
    need(git_read("baseline-tree", ["rev-parse", config["baseline"]["commit"] + "^{tree}"]).decode().strip()
         == config["baseline"]["tree"], "Exact original baseline")
    current_raw = git_read("current-inventory", ["ls-tree", "-r", "-l", "-z", "--full-tree", "HEAD"])
    baseline_raw = git_read("baseline-inventory",
                            ["ls-tree", "-r", "-l", "-z", "--full-tree", config["baseline"]["commit"]])
    current, baseline = parse_tree(current_raw), parse_tree(baseline_raw)
    need(len(current) == config["target"]["files"], "Complete selected current leaf count")
    selected = config["carriers"]
    for carrier in selected:
        expected = {"mode": carrier["mode"], "type": "blob",
                    "git_blob": carrier["identity"]["git_blob"], "bytes": carrier["identity"]["bytes"]}
        need(current.get(carrier["path"]) == expected
             and carrier["destination"] not in current, "Exact present source and absent destination")
        need(identity(read_beneath(repo, carrier["path"], limits["file_bytes"]))
             == carrier["identity"], "Complete literal carrier bytes")
    parser_raw = read_beneath(repo, config["parser"]["path"], limits["file_bytes"])
    need(identity(parser_raw) == config["parser"]["identity"], "Exact retained map parser")
    spec = importlib.util.spec_from_file_location("navigation_exact_map_parser", repo / config["parser"]["path"])
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    map_raw = read_beneath(repo, config["map"]["path"], limits["file_bytes"])
    need(identity(map_raw) == config["map"]["identity"], "Exact whole original manifest")
    counts, selected_rows = classify_rows(module.events(map_raw), map_raw, selected)
    terms = sorted({value for c in selected for value in
                    (c["path"], c["destination"], c["path"].rsplit("/", 1)[1],
                     c["destination"].rsplit("/", 1)[1])})
    argv = ["grep", "--cached", "-I", "-F", "-l", "-z", "--no-textconv"]
    for term in terms:
        argv.extend(["-e", term])
    matched = git_read("tracked-text-references", argv + ["--"], codes=(0, 1))
    need(not matched or matched.endswith(b"\0"), "Complete reference filename stream")
    names = [] if not matched else [safe_name(p.decode("utf-8")) for p in matched[:-1].split(b"\0")]
    need(len(names) == len(set(names)) and len(names) <= limits["reference_files"],
         "Finite complete reference-file domain")
    references, total, occurrences = [], 0, 0
    for name in names:
        need(time.monotonic() < deadline and name in current, "Tracked reference input")
        raw = map_raw if name == config["map"]["path"] else read_beneath(repo, name, limits["file_bytes"])
        pin = identity(raw)
        need(pin["git_blob"] == current[name]["git_blob"] and pin["bytes"] == current[name]["bytes"],
             "Reference file whole tree identity")
        total += len(raw)
        need(total <= limits["reference_bytes"], "Reference input byte ceiling")
        matches = []
        for term in terms:
            needle, start = term.encode("utf-8"), 0
            while True:
                position = raw.find(needle, start)
                if position < 0:
                    break
                occurrences += 1
                need(occurrences <= limits["reference_matches"], "Finite reference match domain")
                matches.append({"term": term, "offset": position, "bytes": len(needle)})
                start = position + len(needle)
        need(matches, "Listed reference has a literal match")
        references.append({"path": name, "identity": pin, "mode": current[name]["mode"], "matches": matches})
    result = {"schema": SCHEMA + ".result", "status": "PASS_READ_ONLY_INSPECTION",
              "input": INPUT, "target": config["target"], "baseline": config["baseline"],
              "current_inventory": identity(current_raw), "baseline_inventory": identity(baseline_raw),
              "current_files": len(current), "baseline_files": len(baseline),
              "map": config["map"], "complete_original_row_counts": counts,
              "selected_original_rows": selected_rows,
              "carrier_membership": [{"carrier": c, "baseline_same_path": baseline.get(c["path"]),
                                      "baseline_same_blob": [{"path": p, **v} for p, v in baseline.items()
                                                             if v["git_blob"] == c["identity"]["git_blob"]]}
                                     for c in selected],
              "reference_terms": terms, "reference_files": references,
              "reference_file_count": len(references), "reference_bytes": total,
              "reference_match_count": occurrences, "local_git_calls": calls, "cases": cases,
              "qualifications": {"owner_kind_selected": False, "reference_rewrites_selected": False,
                "tracked_text_scope": "Complete git-grep -I fixed-string filename domain, followed by whole typed file checks and every literal byte occurrence; binary interiors and encoded content are not treated as live path text.",
                "original_payloads_changed": False, "production_helper_invoked": False,
                "native_calls": 0, "private_operations": 0, "remote_writes": 0,
                "generated_output_acceptance": False, "main_publication": False}}
    output = canonical(result)
    need(len(output) <= limits["report_bytes"], "Complete bounded inspection report")
    (out / "navigation.json").write_bytes(output)
    need((out / "navigation.json").read_bytes() == output, "Whole report readback")
    print("P196_NAVIGATION_OWNER_REFERENCE " + output.decode("utf-8").rstrip("\n"), flush=True)
    print("P196_NAVIGATION_REPORT_IDENTITY " + json.dumps(identity(output), sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
