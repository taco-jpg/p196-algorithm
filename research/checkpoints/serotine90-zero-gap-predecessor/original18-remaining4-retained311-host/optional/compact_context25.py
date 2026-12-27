#!/usr/bin/env python3
"""Optional existing-file selection after the unchanged full custody upload."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import stat
import time

CAP = 1610612736
FILE_CAP = 1024
PATH_CAP = 262144
SMALL = 8388608
STATUS = "FOUR_REMAINING_MODULES_FIVE_FULL_ENDPOINTS_ACCEPTED_WITH_RETAINED311_PREFIX"
OUT = "p196-original18-remaining4-host-evidence"
INPUTS = "p196-original18-retained311-inputs"
COMPANION = "p196-original18-compact25-companion"
STARTED = time.monotonic()
SEEN = {}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def tick():
    require(time.monotonic() - STARTED < 240, "Optional selection deadline")


def safe(path):
    require(path.is_absolute() and not any(c in str(path) for c in "\r\n*?[]{}!"),
            "Unsafe upload path")
    for parent in reversed([path.parent, *path.parent.parents]):
        require(stat.S_ISDIR(parent.lstat().st_mode), "Redirected parent")
    return path


def relative(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "Invalid member path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and str(p) == name
            and all(x not in ("", ".", "..") for x in p.parts), "Unsafe member path")
    return name


def stamp(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_size,
            st.st_mtime_ns, st.st_ctime_ns, st.st_nlink)


def view(rec):
    require(type(rec["bytes"]) is int and 0 <= rec["bytes"] <= CAP, "Invalid byte count")
    git = rec.get("git_blob", rec.get("computed_git_blob"))
    require(isinstance(git, str) and len(git) == 40
            and isinstance(rec["sha256"], str) and len(rec["sha256"]) == 64,
            "Incomplete byte identity")
    require("git_blob" not in rec or "computed_git_blob" not in rec
            or rec["git_blob"] == rec["computed_git_blob"], "Conflicting Git identity")
    return {"bytes": rec["bytes"], "sha256": rec["sha256"], "computed_git_blob": git}


def read(path, expected=None, keep=False, maximum=CAP):
    tick()
    safe(path)
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= maximum,
            "Missing, nonregular or oversized selected file")
    sha = hashlib.sha256()
    git = hashlib.sha1(("blob " + str(before.st_size) + "\0").encode("ascii"))
    raw, size = ([] if keep else None), 0
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        require(stamp(os.fstat(stream.fileno())) == stamp(before), "File changed on open")
        while True:
            tick()
            chunk = stream.read(1048576)
            if not chunk:
                break
            size += len(chunk)
            require(size <= maximum, "Selected file grew")
            sha.update(chunk)
            git.update(chunk)
            if keep:
                raw.append(chunk)
        end = os.fstat(stream.fileno())
    require(size == before.st_size and stamp(before) == stamp(end) == stamp(path.lstat()),
            "Selected file changed")
    rec = {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}
    require(expected is None or rec == view(expected), "Selected bytes differ from authority")
    SEEN[path] = (rec, stamp(before))
    return rec, b"".join(raw) if keep else None


def walk(root, limit):
    safe(root)
    require(stat.S_ISDIR(root.lstat().st_mode), "Missing or redirected directory")
    result = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        tick()
        for name in dirs:
            require(stat.S_ISDIR((Path(directory) / name).lstat().st_mode),
                    "Redirected directory")
        for name in names:
            path = safe(Path(directory) / name)
            require(stat.S_ISREG(path.lstat().st_mode), "Nonregular member")
            result.add(relative(path.relative_to(root).as_posix()))
            require(len(result) <= limit, "File-count bound")
    return result


def select():
    require(os.environ.get("PRIOR_WORKFLOW_SUCCESS") == "true",
            "The preceding full custody upload did not succeed")
    tmp = safe(Path(os.environ["RUNNER_TEMP"]))
    require(stat.S_ISDIR(tmp.lstat().st_mode), "Invalid runner temporary root")
    out, inputs, destination = tmp / OUT, tmp / INPUTS, tmp / COMPANION
    require(not destination.exists() and not destination.is_symlink(),
            "Optional output already exists")
    binding_rec, raw = read(out / "artifact-bindings.json", keep=True, maximum=SMALL)
    binding = json.loads(raw)
    files = binding["files"]
    require(binding["schema"] == "p196-original18-retained311-remaining4-custody-v1"
            and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
            and binding["copied_files"] == len(files)
            and binding["whole_current_carrier_verified"] is True
            and binding["child_directory_relocated_once"] is True
            and binding["fallback_child_upload_required"] is False, "Incomplete full custody")
    require(binding["source_commit"] == os.environ["GITHUB_SHA"]
            and str(binding["run_id"]) == os.environ["GITHUB_RUN_ID"]
            and str(binding["attempt"]) == os.environ["GITHUB_RUN_ATTEMPT"] == "1",
            "Wrong current source/run/attempt")
    require(walk(out, 4097) == set(files) | {"artifact-bindings.json"},
            "Full custody member set changed")

    def bound_json(name):
        _, data = read(out / relative(name), files[name], True, SMALL)
        return json.loads(data)

    acceptance = bound_json("child/evidence/continuation-acceptance.json")
    host = bound_json("receipts/host-result.json")
    attempt = bound_json("child/evidence/attempt-result.json")
    require(acceptance["schema"] == "p196-original18-retained311-continuation-acceptance-v1"
            and acceptance["status"] == host["status"] == attempt["status"] == STATUS
            and host["failure"] is None and host["native_failure"] is None
            and attempt["failure"] is None and attempt["raw_export_errors"] == [],
            "No complete four-module acceptance")
    for row in (acceptance, host):
        require(row["source_commit"] == binding["source_commit"]
                and str(row["run_id"]) == str(binding["run_id"])
                and str(row["attempt"]) == "1", "Acceptance context differs")
    require(type(acceptance["job_id"]) is int and acceptance["job_id"] > 0
            and acceptance["job_id"] == host["job_id"]
            and acceptance["fresh_module_count"] == 4
            and acceptance["fresh_full_endpoint_count"] == 5
            and acceptance["fresh_explicit_arguments"] == 69
            and acceptance["fresh_same_object_replays"] == 4
            and acceptance["whole_genuine_ledger_unchanged"] is True
            and acceptance["canonical_ledger_entries_added"] == 0
            and acceptance["trace_synthesized"] is False
            and acceptance["retained_prefix_recompilations"] == 0
            and acceptance["retained_prefix_replays"] == 0
            and acceptance["retained_prefix_imported_audit_reruns"] == 0,
            "Wrong accepted scope or retained prefix")
    prefix311 = bound_json("child/evidence/retained311-validation.json")
    require(prefix311["schema"] == "p196-original18-retained311-live-prefix-validation-v1"
            and prefix311["status"] ==
                "ORIGINAL302_PREFIX_AND_ORIGINAL311_DONOR_RETAINED_WITHOUT_REEXECUTION"
            and prefix311["root_partial_admission"] ==
                "71548e7da701beb3bd17bc43ed9b44ceedb27fab"
            and prefix311["current_compilations"] == prefix311["current_replays"] ==
                prefix311["current_full_audit_runs"] == 0
            and prefix311["partial_failed_object_admitted"] is False,
            "Missing authentic retained311 partial admission")
    scope = bound_json("receipts/selected-scope.original.json")
    require(scope == bound_json("child/evidence/scope.original.json"), "Scope copies differ")
    targets = scope["targets"][2:]
    require(len(targets) == 4 and len(scope["infrastructure"]) == 4
            and len(scope["accepted_dependencies"]) == 15
            and len(scope["source_nodes"]) == 25
            and set(acceptance["fresh_modules"]) == {r["module"] for r in targets},
            "Wrong four-module selection")
    stages = [(str(15 + i * 3 + j).zfill(2) + "-" + kind, r["module"], kind)
              for i, r in enumerate(targets) for j, kind in enumerate(("compile", "replay", "audit"))]
    current = acceptance["current_stage_records"]
    require([(r["name"], r["module"], r["kind"]) for r in current] == stages
            and all(r["status"] == "PASS" for r in current)
            and attempt["current_stage_records"] == current, "Incomplete stages15 through26")
    for row in current:
        name = "child/evidence/stage-results/" + row["name"] + ".json"
        require(view(files[name]) == view(row["record"]), "Stage record identity differs")
    before, after = acceptance["current_object_epoch_before"], acceptance["current_object_epoch_after"]
    modules = [r["module"] for r in scope["source_nodes"]]
    require(len(before) == 21 and len(after) == 25 and set(after) == set(modules)
            and all(view(rec) == view(after[m]) for m, rec in before.items()),
            "Retained21 or final25 objects differ")
    sources = {r["context_path"] for r in scope["source_nodes"]}
    audits = {r["context_audit"] for r in [*scope["infrastructure"], *scope["targets"]]}
    objects = {m.replace(".", "/") + ".olean" for m in modules}
    context = acceptance["final_context_records"]
    require(len(sources) == 25 and len(audits) == 10 and len(objects) == 25
            and len(context) == 60 and set(context) == sources | audits | objects
            and walk(out / "child/context", 60) == set(context), "Wrong exact60 context")
    for name, rec in context.items():
        require(view(files["child/context/" + relative(name)]) == view(rec), "Context identity differs")
    for module, rec in after.items():
        require(view(context[module.replace(".", "/") + ".olean"]) == view(rec),
                "Final object identity differs")
    chosen_inputs = bound_json("receipts/selected-native-inputs.json")
    input_records = chosen_inputs["files"]
    wanted = ({r["path"] for r in scope["exact_input_texts"]}
              | {scope["current291"]["ledger_input"]}
              | {r["input_path"] for r in scope["source_nodes"]}
              | {r["audit_input"] for r in [*scope["infrastructure"], *scope["targets"]]}
              | {r["object_input"] for r in scope["accepted_dependencies"]})
    require(chosen_inputs["schema"] == "p196-original18-retained311-remaining4-selected-inputs-v1"
            and chosen_inputs["status"] == "EXACT58_INPUTS_FROM_AUTHENTICATED311_302_AND_REVIEWED_STAGE15_SOURCE"
            and chosen_inputs["file_count"] == len(input_records) == len(wanted) == 58
            and set(input_records) == wanted == walk(inputs, 58), "Wrong exact58 input set")

    prefixes = ("child/context/", "child/evidence/", "receipts/", "metadata/", "source/")
    selected = {name: rec for name, rec in files.items() if name.startswith(prefixes)}
    for prefix in prefixes:
        require(any(name.startswith(prefix) for name in selected), "Missing selected evidence group")
    for name, rec in files.items():
        if name.startswith("original302-files/") and not name.endswith(".olean"):
            require(not name.lower().endswith((".zip", ".tar", ".gz", ".tgz", ".xz", ".bz2")),
                    "Unexpected archive in materialized original evidence")
            selected[name] = rec
    require(any(n.startswith("original302-files/") for n in selected), "Missing original prefix evidence")
    for name, rec in files.items():
        if name.startswith("retained311-files/") and not name.endswith(".olean"):
            require(not name.lower().endswith((".zip", ".tar", ".gz", ".tgz", ".xz", ".bz2")),
                    "Unexpected archive in retained311 evidence")
            selected[name] = rec
    require("retained311-files/artifact-bindings.json" in selected
            and all("retained311-files/child/evidence/stage-results/" + n + ".json" in selected
                    for n in ("12-compile", "13-replay", "14-audit")),
            "Missing complete original311 prefix receipt transport")
    runtime = "runtime-cache/exact-r95.zip"
    require(files[runtime]["bytes"] <= 734003200
            and files[runtime]["sha256"] == "5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8",
            "Wrong carried exact R95 ZIP")
    selected[runtime] = files[runtime]
    selected["artifact-bindings.json"] = binding_rec
    actual = {out / relative(n): view(r) for n, r in selected.items()}
    actual.update({inputs / relative(n): view(r) for n, r in input_records.items()})
    require(len(actual) + 1 <= FILE_CAP and sum(r["bytes"] for r in actual.values()) <= CAP,
            "Optional companion exceeds file or byte cap")
    for path, rec in sorted(actual.items()):
        if path in SEEN:
            require(SEEN[path][0] == rec, "Repeated selection authority differs")
        else:
            read(path, rec)
    manifest = {
        "schema": "p196-original18-retained311-compact25-companion-v1",
        "status": "READY_FOR_OPTIONAL_UPLOAD",
        "source_commit": binding["source_commit"], "run_id": binding["run_id"],
        "job_id": acceptance["job_id"], "attempt": 1,
        "prior_workflow_and_full_custody_upload_succeeded": True,
        "full_custody_binding": binding_rec,
        "continuation_acceptance": view(files["child/evidence/continuation-acceptance.json"]),
        "scope": {"fresh_modules": 4, "full_endpoints": 5, "arguments": 69,
                  "retained_objects": 21, "final_objects": 25, "context_files": 60, "input_files": 58},
        "files": {p.relative_to(tmp).as_posix(): r for p, r in sorted(actual.items())},
        "selected_existing_bytes": sum(r["bytes"] for r in actual.values()),
        "file_count_including_this_manifest": len(actual) + 1,
        "total_byte_cap_including_this_manifest": CAP,
        "selection_manifest_member": COMPANION + "/selection.json",
        "retained311_validation": view(files["child/evidence/retained311-validation.json"]),
        "retained311_binding": view(files["retained311-files/artifact-bindings.json"]),
        "root311_scoped_admission_reference": "71548e7da701beb3bd17bc43ed9b44ceedb27fab",
        "whole_primary_archive_in_companion": False,
        "future_consumer_must_bind_actual_companion_identity": True,
        "future_companion_artifact": None, "future_root_native_admission": None,
        "full_history_upload_unchanged": True, "new_native_execution": False,
        "new_mathematical_acceptance_claim": False, "historical322_product_substitute": False,
        "selector": read(Path(__file__).resolve(strict=True), maximum=1048576)[0]}
    raw = (json.dumps(manifest, sort_keys=True, indent=2) + "\n").encode("utf-8")
    total = manifest["selected_existing_bytes"] + len(raw)
    require(total <= CAP, "Optional companion including manifest exceeds byte cap")
    paths = "\n".join(str(p) for p in [*sorted(actual), destination / "selection.json"])
    require(len(paths.encode("utf-8")) <= PATH_CAP, "Optional path list is oversized")
    for path, (_, prior) in SEEN.items():
        tick()
        require(stamp(path.lstat()) == prior, "Selected file changed before upload")
    destination.mkdir(mode=0o700)
    with os.fdopen(os.open(destination / "selection.json",
                           os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return paths, total, len(actual) + 1


def main():
    output = os.environ.get("GITHUB_OUTPUT")
    require(output, "GitHub step output is required")
    with open(output, "a", encoding="utf-8") as stream:
        stream.write("ready=false\n")
    try:
        paths, total, count = select()
        with open(output, "a", encoding="utf-8") as stream:
            stream.write("paths<<P196_COMPACT_EXISTING_FILES\n" + paths
                         + "\nP196_COMPACT_EXISTING_FILES\nready=true\n")
        print(json.dumps({"status": "OPTIONAL_COMPANION_READY", "bytes": total, "files": count,
                          "native_acceptance_changed": False}, sort_keys=True), flush=True)
    except Exception as error:
        print(json.dumps({"status": "OPTIONAL_COMPANION_OMITTED",
                          "reason": str(error)[:512], "native_acceptance_changed": False},
                         sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
