#!/usr/bin/env python3
"""Inspect actual R60 first10 artifacts without executing any proof process.

The output records only complete compile/replay/imported-audit triples as new
acceptance. Partial and failed stages retain their exact receipts for recovery.
This is an evidence intake, never a replacement kernel check or a new proof.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import zipfile


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def normalized(row):
    return {"bytes": row["bytes"], "sha256": row["sha256"]}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--zip", required=True)
    ap.add_argument("--artifact-metadata", required=True)
    ap.add_argument("--run-metadata", required=True)
    ap.add_argument("--candidate", required=True)
    ap.add_argument("--commit", required=True)
    ap.add_argument("--output", required=True)
    args = ap.parse_args()
    candidate = Path(args.candidate).resolve()
    p_raw = (candidate / "pins.json").read_bytes()
    pins = json.loads(p_raw)
    common_raw = (candidate / "portable_common.py").read_bytes()
    require({"bytes": len(common_raw), "sha256": digest(common_raw)} ==
            normalized(pins["prepared_files"]["portable_common.py"]), "pinned evidence parser bytes")
    sys.path.insert(0, str(candidate))
    from portable_common import stage_evidence
    metadata = json.loads(Path(args.artifact_metadata).read_text())
    run = json.loads(Path(args.run_metadata).read_text())
    require(run["head_sha"] == args.commit, "actual run commit")
    require(run["run_attempt"] == 1, "actual first launch")
    require(metadata["workflow_run"]["id"] == run["id"], "artifact/run association")
    require(metadata["workflow_run"]["head_sha"] == args.commit, "artifact source commit")
    archive = Path(args.zip)
    archive_hash = hashlib.sha256()
    with archive.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            archive_hash.update(block)
    require(metadata["digest"] == "sha256:" + archive_hash.hexdigest(), "actual ZIP digest")
    require(archive.stat().st_size == metadata["size_in_bytes"], "actual ZIP size")

    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        require(len(names) == len(set(names)), "duplicate ZIP members")
        for info in z.infolist():
            path = PurePosixPath(info.filename)
            require(not path.is_absolute() and ".." not in path.parts and
                    "\\" not in info.filename, "unsafe archive member")
            mode = info.external_attr >> 16
            require(not stat.S_ISLNK(mode), "symlink archive member")
        require(z.testzip() is None, "ZIP CRC")

        def read(name, expected=None):
            require(name in names and not z.getinfo(name).is_dir(), "missing evidence: " + name)
            raw = z.read(name)
            actual = {"bytes": len(raw), "sha256": digest(raw)}
            if expected is not None:
                require(actual == normalized(expected), "evidence bytes: " + name)
            return raw

        def obj(name):
            return json.loads(read(name))

        report = obj("run.json")
        require(report["pins_sha256"] == digest(p_raw), "reviewed profile identity")
        require(obj("pins.json") == pins, "retained exact profile")
        require(not report["global_refutation_claim"] and not report["P196_resolved_claim"],
                "bounded mathematical scope")
        manifest_path = candidate / "first10_dependency_manifest.json"
        require(digest(manifest_path.read_bytes()) == pins["dependency_archive"]["manifest_sha256"],
                "pinned original dependency manifest bytes")
        original_manifest = json.loads(manifest_path.read_text())
        known = {}
        standard = {}
        if "original_dependency_manifest.json" in names:
            require(obj("original_dependency_manifest.json") == original_manifest,
                    "unchanged original accepted dependency manifest")
            known = {r["module"]: {k: normalized(r[k]) for k in ["source", "object"]}
                     for r in original_manifest["modules"]}
        if "runtime_provenance/runtime-files.json" in names:
            runtime_raw = read("runtime_provenance/runtime-files.json")
            require(digest(runtime_raw) == pins["runtime"]["runtime_files_sha256"],
                    "actual original runtime inventory")
            standard = json.loads(runtime_raw)["files"]

        outcomes = []
        accepted = []
        retained_stage_count = 0
        expected_modules = {r["module"] for r in pins["targets"]}
        for row in pins["targets"]:
            module = row["module"]
            stem = module.rsplit(".", 1)[-1]
            stages = []
            object_pin = None
            for stage in ("compile", "replay", "audit"):
                pattern = re.compile(r"stages/" + re.escape(stem) + "/" + stage +
                                     r"/attempt_\d{4}/receipt\.json$")
                receipts = [n for n in names if pattern.fullmatch(n)]
                require(len(receipts) <= 1, "first launch contains an unexpected retry")
                if not receipts:
                    continue
                path = receipts[0]
                receipt = obj(path)
                retained_stage_count += 1
                require(receipt["module"] == module and receipt["stage"] == stage,
                        "actual stage identity")
                require(receipt["origin_pins_sha256"] == digest(p_raw), "stage origin profile")
                before = receipt["input_pins"]
                require(before["module"] == module and before["source"] == row["source"] and
                        before["audit"] == row["audit"] and before["endpoints"] == row["endpoints"],
                        "exact source/type audit scope")
                require(before["strict_flags"] == pins["strict_flags"] and
                        before["resource_limits"] == pins["resource_limits"], "actual strict controls")
                for binary in ("compiler", "checker"):
                    key = binary + "_sha256"
                    require(before[key] == pins["runtime"][key], "actual runtime binary")
                parent = str(PurePosixPath(path).parent)
                read(parent + "/source.lean.snapshot", row["source"])
                read(parent + "/audit.lean.snapshot", row["audit"])
                require(set(row["imports"]) <= set(before["imports"]), "direct import membership")
                for name, pair in before["imports"].items():
                    if name.startswith("P196."):
                        require(name in known and pair == known[name], "actual accepted custom import: " + name)
                    else:
                        rel = name.replace(".", "/")
                        for field, prefix, suffix in (("source", "src/lean/", ".lean"),
                                                       ("object", "lib/lean/", ".olean")):
                            key = prefix + rel + suffix
                            require(key in standard and standard[key]["kind"] != "symlink" and
                                    pair[field] == normalized(standard[key]), "exact standard import: " + key)
                evidence = {"stage": stage, "receipt": path,
                            "receipt_sha256": digest(read(path)), "status": receipt["status"],
                            "returncode": receipt.get("returncode"), "seconds": receipt.get("seconds")}
                if "log" in receipt:
                    raw_log = read(receipt["log"]["file"], receipt["log"])
                    evidence["log"] = receipt["log"]
                else:
                    raw_log = b""
                if receipt["status"] == "PASSED":
                    require(receipt["returncode"] == 0 and receipt["after_pins"] == before,
                            "successful unchanged input identity")
                    require(stage_evidence(stage, raw_log.decode(), module, row["endpoints"]) ==
                            receipt["evidence"], "actual successful stage log")
                    owned = receipt["owned_object"]
                    read(owned["file"], owned)
                    current = normalized(owned)
                    if stage == "compile":
                        require(receipt["object_before"] is None, "fresh compiled object")
                        object_pin = current
                    else:
                        require(object_pin is not None and current == object_pin and
                                receipt["object_before"] == object_pin, "same object across all stages")
                        alias = {"module": module, **object_pin}
                        require(receipt["target_alias_before"] == receipt["target_alias_after"] == alias,
                                "actual LEAN_PATH object identity")
                    if stage == "audit":
                        require(receipt["executed_audit_before"] == receipt["executed_audit_after"] == row["audit"],
                                "actual executed imported audit bytes")
                    evidence["object"] = owned
                    evidence["evidence"] = receipt["evidence"]
                else:
                    evidence["error"] = receipt.get("error")
                stages.append(evidence)
            complete = len(stages) == 3 and all(s["status"] == "PASSED" for s in stages)
            item = {"module": module, "source": row["source"], "audit": row["audit"],
                    "endpoints": row["endpoints"], "stages": stages,
                    "status": "THREE_ACTUAL_ACCEPTED_STAGES" if complete else "PENDING_OR_FAILED"}
            if complete:
                item["object"] = object_pin
                known[module] = {"source": row["source"], "object": object_pin}
                accepted.append(item)
            outcomes.append(item)
        report_modules = report["modules"]
        require([r["module"] for r in report_modules] ==
                [r["module"] for r in accepted[:len(report_modules)]],
                "actual module report is an exact prefix of complete receipt evidence")
        for row, accepted_row in zip(report_modules, accepted):
            require(row["source"] == accepted_row["source"] and row["object"] == accepted_row["object"],
                    "reported source/object agrees with actual three stages")
        require(all(r["module"] in expected_modules for r in report_modules), "no widened module scope")
        if accepted:
            require(report["accepted_dependency_recompilations"] ==
                    report["accepted_dependency_replays"] == 0, "no accepted dependency reexecution")
        if report["status"] == "PASS_EXPLICIT_FIRST10_SCOPE":
            require(len(accepted) == len(pins["targets"]), "complete scope success")
        result = {"schema": "p196-r60-actual-hosted-evidence-intake-v1",
                  "status": "ACTUAL_ARTIFACT_INTAKE_COMPLETE", "new_native_processes": 0,
                  "source_commit": args.commit, "run_id": run["id"], "run_attempt": run["run_attempt"],
                  "whole_workflow_status": run["status"], "whole_workflow_conclusion": run.get("conclusion"),
                  "artifact_id": metadata["id"], "zip": {"bytes": archive.stat().st_size,
                  "sha256": archive_hash.hexdigest()}, "origin_pins_sha256": digest(p_raw),
                  "actual_report_status": report["status"], "actual_report_error": report.get("error"),
                  "accepted_modules": len(accepted),
                  "accepted_endpoints": sum(len(r["endpoints"]) for r in accepted),
                  "recovered_after_last_report_save": [r["module"] for r in accepted[len(report_modules):]],
                  "retained_stage_receipts": retained_stage_count, "modules": outcomes,
                  "P196_resolved": False, "global_refutation_proved": False}
    out = Path(args.output)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "modules"}, indent=2))


if __name__ == "__main__":
    main()
