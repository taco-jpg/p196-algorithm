#!/usr/bin/env python3
"""Authenticate and retain the original nine-target diagnostic artifact only."""
import argparse
import hashlib
import json
import pathlib
import stat
import zipfile

SOURCE = "c1358f81037671b62473cb23d9722cb4cc7863ca"
WORKFLOW_SOURCE = "b8ad289152513256eb96ea352cafe565d27785bc"
TARGETS = ["Terminal48B14BackFinite", "Terminal43NineCut", "Terminal44B14Boundary",
           "Head9Third43Cut", "Head45EarlierSeconds", "Terminal48C14BackFinite",
           "Terminal48C5BackFinite", "Terminal48D14BackFinite", "Terminal48D5BackFinite"]

def sha(data):
    return hashlib.sha256(data).hexdigest()

def pin(data):
    return {"bytes": len(data), "sha256": sha(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--zip", required=True)
    ap.add_argument("--sha256", required=True)
    ap.add_argument("--bytes", type=int, required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    raw = pathlib.Path(args.zip).read_bytes()
    assert len(raw) == args.bytes and sha(raw) == args.sha256
    out = pathlib.Path(args.out)
    assert not out.is_symlink()
    out.mkdir(parents=True, exist_ok=True)
    out = out.resolve()
    files = {}
    with zipfile.ZipFile(args.zip) as archive:
        assert archive.testzip() is None
        seen = set()
        for info in archive.infolist():
            name = pathlib.PurePosixPath(info.filename)
            assert not info.is_dir() and not name.is_absolute() and ".." not in name.parts
            assert str(name) == info.filename and info.filename.casefold() not in seen
            seen.add(info.filename.casefold())
            mode = info.external_attr >> 16
            assert stat.S_IFMT(mode) in (0, stat.S_IFREG)
            data = archive.read(info)
            path = out.joinpath(*name.parts)
            assert not path.is_symlink() and path.resolve().is_relative_to(out)
            path.parent.mkdir(parents=True, exist_ok=True)
            if path.exists():
                assert path.read_bytes() == data
            else:
                with path.open("xb") as stream:
                    stream.write(data)
            files[info.filename] = pin(data)
    read = lambda name: json.loads((out / name).read_bytes())
    results, resource, intake = read("results.json"), read("resource-monitor.json"), read("intake.json")
    completion, history = read("COMPLETION.json"), read("failed-source-cost-history.json")
    assert results["status"] == "ALL_NINE_DIAGNOSTICS_RECORDED"
    assert results["compiled_source_commit"] == SOURCE and results["workflow_source_commit"] == WORKFLOW_SOURCE
    assert results["all_restored_outputs_unchanged"] is True and results["ledger_unchanged"] is True
    assert results["acceptance_claimed"] is False and results["official_replays"] == 0
    assert resource["violations"] == [] and resource["canonical_returncode"] == 0
    modules = {"P196.W20ScalarT240." + name for name in TARGETS}
    assert set(resource["module_totals_seconds"]) == modules
    assert len(results["results"]) == 9 and {r["module"] for r in results["results"]} == modules
    assert len(intake["present_objects"]) == 119 and intake["ledger_entries"] == 6560
    assert intake["ledger_sha256"] == "4debcd99ae857efc3c120c7594d906525307593af57aefbb0897f0a6a199af10"
    assert len(intake["unreplayed_successful_objects"]) == 7
    assert all(row["kind"] == "compile" for row in resource["invocations"])
    target_errors = {}
    for row in results["results"]:
        module = row["module"]
        name = module.rsplit(".", 1)[-1]
        assert row["lean_command"] == ["lake", "env", "lean", "--json", "P196/W20ScalarT240/" + name + ".lean"]
        for field in ("stdout", "stderr"):
            rec = files[row[field]]
            assert rec["bytes"] == row[field + "_bytes"] and rec["sha256"] == row[field + "_sha256"]
        prior = intake["prior_failed_compile_seconds"][module]
        current = resource["module_totals_seconds"][module]
        assert 0 <= prior + current <= 1200
        h = history["modules"][module]
        assert h["prior_failed_canonical_compile_seconds"] == prior
        assert h["diagnostic_compile_seconds"] == current
        assert h["cumulative_failed_source_compile_seconds"] == prior + current
        errors, non_json = [], []
        for line in (out / row["stdout"]).read_text().splitlines():
            try:
                message = json.loads(line)
            except json.JSONDecodeError:
                non_json.append(line)
                continue
            if message.get("severity") == "error":
                errors.append(message)
        target_errors[module] = {"source_pin": intake["target_source_pins"][module],
                                 "returncode": row["returncode"], "errors": errors,
                                 "non_json_stdout_lines": non_json,
                                 "stdout": files[row["stdout"]], "stderr": files[row["stderr"]],
                                 "original_compile_seconds": prior, "diagnostic_compile_seconds": current,
                                 "cumulative_failed_source_seconds": prior + current}
    assert completion["status"] == "DIAGNOSTIC_COLLECTION_COMPLETED"
    assert completion["ledger_modified"] is False and completion["acceptance_claimed"] is False
    assert completion["resource_sha256"] == files["resource-monitor.json"]["sha256"]
    assert completion["results_sha256"] == files["results.json"]["sha256"]
    record = {"schema": "w20-fixed31-failed9-diagnostic-intake-v1", "status": "AUTHENTIC_DIAGNOSTICS_ONLY",
              "run_id": 51677375801, "job_id": 159744143644, "workflow_source": WORKFLOW_SOURCE,
              "compiled_source": SOURCE, "artifact": pin(raw), "files": files,
              "targets": target_errors, "original_outputs_unchanged": True, "ledger_unchanged": True,
              "accepted_foundations_recompiled": False, "official_replays": 0, "acceptance_inferred": False}
    (out.parent / "INTAKE.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": record["status"], "members": len(files),
                      "targets": {m: {"returncode": r["returncode"], "error_count": len(r["errors"]),
                                      "sites": [e.get("pos") for e in r["errors"]]} for m, r in target_errors.items()}},
                     sort_keys=True))

if __name__ == "__main__":
    main()
