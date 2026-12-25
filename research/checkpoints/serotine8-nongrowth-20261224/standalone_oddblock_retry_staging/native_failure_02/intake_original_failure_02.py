#!/usr/bin/env python3
"""Read-only ZIP intake of the original failed selective retry; no proof processes."""
from pathlib import Path, PurePosixPath
import hashlib, json, stat, zipfile

HERE = Path(__file__).resolve().parent
STAGING = HERE.parent
PREFIX = "_temp/r8-oddblock-retry-run/"
ZIP_NAME = "serotine8_oddblock_51689181277_original.zip"
ZIP_SHA = "88bbde22b818c44a8e67ead7655d239e908bc35e08e23a55cc722d548e8ca1c2"
SOURCE = "ba257319ffd6c0e36bb02d1e5b0cd93313126e48"
RUN = 51689181277
JOB = 159783129746
ARTIFACT = 17811646778
OLD_MANIFEST_SHA = "7ec48dcbd213170aaec3ab51a45b753d6109c02b07065911e10929a739e1204d"
AUDIT_SHA = "c6734f1d81ffa2802995f86e499be862b54f1396f0b64cc9e1ba21d29e904eba"

def ident(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def save_json(name, value):
    raw = (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()
    path = HERE / name
    if path.exists():
        assert path.read_bytes() == raw, "Existing intake evidence differs: " + name
    else:
        path.write_bytes(raw)
    return {"path": name, **ident(raw)}

def main():
    archive = HERE / ZIP_NAME
    with archive.open("rb") as handle:
        sha = hashlib.file_digest(handle, "sha256").hexdigest()
    assert archive.stat().st_size == 27833621 and sha == ZIP_SHA
    artifacts = json.loads((HERE / "artifacts.json").read_bytes())["artifacts"]
    actual = next(row for row in artifacts if row["id"] == ARTIFACT)
    assert actual["digest"] == "sha256:" + ZIP_SHA
    assert actual["size_in_bytes"] == 27833621
    assert actual["workflow_run"]["head_sha"] == SOURCE
    assert actual["workflow_run"]["id"] == RUN
    jobs = json.loads((HERE / "jobs.json").read_bytes())["jobs"]
    job = next(row for row in jobs if row["id"] == JOB)
    assert job["run_id"] == RUN and job["status"] == "completed"
    assert job["conclusion"] == "failure"
    inventory = []
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        assert len(names) == len(set(names)) == 321
        for info in z.infolist():
            rel = PurePosixPath(info.filename)
            assert not rel.is_absolute() and ".." not in rel.parts
            assert str(rel) == info.filename and not info.is_dir()
            assert not stat.S_ISLNK(info.external_attr >> 16)
            sha256 = hashlib.sha256()
            git = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
            count = 0
            with z.open(info) as stream:
                while True:
                    part = stream.read(1024 * 1024)
                    if not part:
                        break
                    sha256.update(part)
                    git.update(part)
                    count += len(part)
            assert count == info.file_size
            inventory.append({"path": info.filename, "bytes": count,
                              "sha256": sha256.hexdigest(), "git_blob": git.hexdigest(),
                              "zip_crc32": f"{info.CRC:08x}",
                              "compressed_bytes": info.compress_size})
        members = {row["path"]: row for row in inventory}
        def raw(name):
            return z.read(PREFIX + name)
        def doc(name):
            return json.loads(raw(name))
        def bound(member, size, expected):
            row = members[member]
            assert row["bytes"] == size and row["sha256"] == expected, member
            return row
        control = doc("evidence/control.json")
        result = doc("evidence/result.json")
        prepared = doc("evidence/preparation.json")
        dependency_bytes = raw("evidence/dependency_manifest.json")
        dependency = json.loads(dependency_bytes)
        reuse_bytes = raw("evidence/dependency-reuse.json")
        reuse = json.loads(reuse_bytes)
        snapshots = doc("evidence/snapshots.json")
        compile_member = "targets/P196.Direct196Nongrowth.Original1110OddBlockWitness/evidence/compile.json"
        stage = doc(compile_member)
        log_member = PREFIX + compile_member.removesuffix(".json") + ".log"
        control_sha = ident(raw("evidence/control.json"))["sha256"]
        assert control_sha == result["control_sha256"] == prepared["control_sha256"]
        assert result["status"] == "FAILED_NO_COHORT_ACCEPTANCE"
        assert result["native_processes"] == 1
        assert result["records"] == []
        assert result["old_compiles"] == result["old_replays"] == 0
        assert result["partial_replays_repeated"] is False
        assert stage["stage"] == "compile" and stage["status"] == "TIMEOUT"
        assert stage["exit_code"] == 124 and stage["seconds"] == 1200.027416073
        assert stage["limits"] == {"memory_bytes": 8589934592,
                                   "cpu_seconds": 1200, "wall_seconds": 1200}
        assert stage["LEAN_NUM_THREADS"] == "1"
        assert "-DwarningAsError=true" in stage["command"] and "-j1" in stage["command"]
        assert members[log_member]["bytes"] == 0
        assert members[log_member]["sha256"] == stage["log_sha256"]
        assert "object_sha256" not in stage and "object_bytes" not in stage
        assert ident(reuse_bytes)["sha256"] == stage["dependency_reuse_sha256"]
        assert prepared["snapshot_file_count"] == 858
        assert prepared["partial_reused_module_count"] == 2
        assert prepared["fresh_module_count"] == 1 and prepared["planned_native_processes"] == 3
        assert prepared["native_processes"] == 0
        assert len(snapshots) == 863
        assert ident(dependency_bytes)["sha256"] == OLD_MANIFEST_SHA
        assert reuse["dependency_manifest_sha256"] == OLD_MANIFEST_SHA
        assert raw("ImportedExpandedAudit.lean") == raw("partial_reuse/ImportedExpandedAudit.lean")
        assert ident(raw("ImportedExpandedAudit.lean"))["sha256"] == AUDIT_SHA == stage["audit_source_sha256"]
        source_rows = []
        for target in control["targets"]:
            name = "work/new_sources/" + target["module"].replace(".", "/") + ".lean"
            row = bound(PREFIX + name, target["bytes"], target["sha256"])
            source_rows.append({"module": target["module"], "archive_member": name,
                                "bytes": row["bytes"], "sha256": row["sha256"],
                                "execution_mode": target["execution_mode"]})
        witness = next(t for t in control["targets"] if t["execution_mode"] == "FRESH_COMPILE_REPLAY")
        assert witness["sha256"] == stage["source_sha256"] == "8db807d39cbb3ad174b999842a275608896fe75a7a495cb5ffe049a8ee2afc4d"
        witness_object = PREFIX + "work/new_lib/" + witness["module"].replace(".", "/") + ".olean"
        assert witness_object not in members
        assert PREFIX + "evidence/progress.json" not in members
        assert not any(n.startswith(PREFIX + "cohort_audit/") for n in members)
        current_stages = [n for n in members if n.startswith(PREFIX + "targets/") and
                          n.endswith(("/compile.json", "/replay.json", "/audit.json"))]
        assert current_stages == [PREFIX + compile_member]
        original_partial = control["partial_target_reuse"]
        assert original_partial == result["partial_target_reuse"] == reuse["partial_target_reuse"]
        assert original_partial["original_run"] == 51684199606
        assert original_partial["original_artifact_id"] == 17808792532
        manifest_path = STAGING / "packet" / original_partial["manifest_path"]
        manifest_bytes = manifest_path.read_bytes()
        manifest_pin = control["packet_files"][original_partial["manifest_path"]]
        assert ident(manifest_bytes) == {k: manifest_pin[k] for k in ("bytes", "sha256")}
        partial_manifest = json.loads(manifest_bytes)
        assert len(partial_manifest["archive_members"]) == 27
        for member in partial_manifest["archive_members"]:
            row = bound(PREFIX + "partial_reuse/" + member["path"], member["bytes"], member["sha256"])
            assert row["git_blob"] == member["git_blob"]
        preserved_targets = []
        assert len(result["completed"]) == 2
        original_records = result["original_partial_records"]
        assert len(original_records) == 4 and original_records == reuse["original_partial_records"]
        for accepted in result["completed"]:
            module = accepted["module"]
            target = next(t for t in control["targets"] if t["module"] == module)
            assert target["execution_mode"] == "REUSE_ORIGINAL_PARTIAL"
            assert accepted["source_sha256"] == target["sha256"]
            assert accepted["status"] == "ORIGINAL_STRICT_REPLAY_PASS_EXPANDED_AUDIT_PENDING"
            rel = module.replace(".", "/")
            bound(PREFIX + "partial_reuse/sources/" + rel + ".lean", target["bytes"], target["sha256"])
            for object_path in ["partial_reuse/lib/" + rel + ".olean", "work/new_lib/" + rel + ".olean"]:
                bound(PREFIX + object_path, accepted["object_bytes"], accepted["object_sha256"])
            stage_rows = []
            for which in ["compile", "replay"]:
                base = "partial_reuse/original_receipts/targets/" + module + "/evidence/" + which
                receipt = doc(base + ".json")
                corresponding = next(r for r in original_records if r["module"] == module and r["stage"] == which)
                assert corresponding == {"module": module, **receipt}
                assert receipt["status"] == "PASS" and receipt["exit_code"] == 0
                assert receipt["object_sha256"] == accepted["object_sha256"]
                assert receipt["source_sha256"] == target["sha256"]
                assert ident(raw(base + ".log"))["sha256"] == receipt["log_sha256"]
                if which == "replay":
                    assert receipt["input_object_sha256"] == accepted["object_sha256"]
                stage_rows.append({"stage": which, "status": receipt["status"],
                                   "seconds": receipt["seconds"],
                                   "receipt_sha256": ident(raw(base + ".json"))["sha256"],
                                   "log_sha256": receipt["log_sha256"]})
            preserved_targets.append({**accepted, "source_and_both_object_copies_match": True,
                                      "original_stages": stage_rows})
        old_rows = dependency["module_bindings"]
        assert len(old_rows) == len({r["module"] for r in old_rows}) == 86
        traces_direct = 0
        traces_archive_bound = 0
        for row in old_rows:
            bound(PREFIX + row["source_path"], row["source_bytes"], row["source_sha256"])
            unified = PREFIX + "work/new_lib/" + row["module"].replace(".", "/") + ".olean"
            bound(unified, row["object_bytes"], row["object_sha256"])
            if row.get("trace_path"):
                name = PREFIX + row["trace_path"]
                if name in members:
                    bound(name, row["trace_bytes"], row["trace_sha256"])
                    traces_direct += 1
                else:
                    traces_archive_bound += 1
        direct_snapshots = 0
        missing_snapshots = []
        for path, expected in snapshots.items():
            name = path.removeprefix("/home/runner/work/")
            if name in members:
                assert members[name]["sha256"] == expected, path
                direct_snapshots += 1
            else:
                missing_snapshots.append(path)
        critical = json.loads((HERE / "critical_evidence_manifest.json").read_bytes())
        for row in critical["critical_members"]:
            assert ident((HERE / row["path"]).read_bytes()) == {k: row[k] for k in ("bytes", "sha256")}
            bound(row["original_zip_member"], row["bytes"], row["sha256"])
        archive_identity = {"filename": ZIP_NAME, "bytes": 27833621, "sha256": ZIP_SHA,
                            "artifact_id": ARTIFACT, "run": RUN, "job": JOB,
                            "source_commit": SOURCE}
        manifest = {"schema": "p196-original-selective-retry-failure2-zip-inventory-v1",
                    "archive": archive_identity, "member_namespace": "original_zip_archive_member",
                    "member_count": len(inventory), "uncompressed_bytes": sum(r["bytes"] for r in inventory),
                    "every_member_read_to_eof_and_zip_crc_verified": True,
                    "no_full_extraction": True, "archive_members": inventory}
        manifest_identity = save_json("original_artifact_manifest.json", manifest)
        report = {
            "schema": "p196-selective-retry-original-failure2-independent-intake-v1",
            "status": "EXACT_FAILURE_EVIDENCE_VERIFIED_NO_COHORT_ACCEPTANCE",
            "reviewer": "researcher8/runtime_inventory", "original_archive": archive_identity,
            "original_job": {"id": JOB, "run": RUN, "status": job["status"],
                             "conclusion": job["conclusion"], "steps": job["steps"]},
            "archive_manifest": manifest_identity,
            "native_outcome": {"module": witness["module"], "source_sha256": witness["sha256"],
                "source_bytes": witness["bytes"], "stage": "compile", "status": "TIMEOUT",
                "exit_code": 124, "seconds": stage["seconds"], "fresh_native_processes": 1,
                "fresh_completed_stage_records": 0, "fresh_replay_processes": 0,
                "full_cohort_audit_processes": 0, "old_compiles": 0, "old_replays": 0,
                "log_bytes": 0, "log_sha256": stage["log_sha256"],
                "object_present_in_original_artifact": False,
                "object_identity_present_in_stage_receipt": False,
                "current_progress_json_present": False,
                "qualification": "The failing stage has its own exact receipt; result.records is empty because the first fresh compile did not pass. Old progress survives only under partial_reuse/original_receipts. No fresh progress file, object, replay, or full audit is fabricated.",
                "exact_stalled_declaration": "UNKNOWN_EMPTY_LOG"},
            "control_sha256": control_sha, "full_unchanged_audit_sha256": AUDIT_SHA,
            "source_bindings": source_rows,
            "original_two_reuse": {"all_27_portable_members_sha_bytes_git_blob_match": True,
                "portable_archive": original_partial["pin"],
                "portable_manifest": {"path": str(manifest_path.relative_to(STAGING)),
                                     **ident(manifest_bytes)},
                "original_artifact_id": original_partial["original_artifact_id"],
                "original_run": original_partial["original_run"],
                "original_source_commit": original_partial["original_source_commit"],
                "original_successful_stage_count": 4, "fresh_replays_of_these_targets": 0,
                "targets": preserved_targets, "full_expanded_audit_still_pending": True},
            "original86": {"manifest_sha256": OLD_MANIFEST_SHA,
                "sources_directly_hash_checked": 86, "unified_objects_directly_hash_checked": 86,
                "real_trace_bindings": 75, "absent_trace_bindings": 11,
                "trace_bytes_present_and_checked_in_zip": traces_direct,
                "trace_bindings_hidden_from_zip_retained_by_original_archive_pins": traces_archive_bound,
                "qualification": "The upload excludes hidden .lake entries. Only directly transported bytes are claimed as independently rechecked; absent archive members are not manufactured."},
            "snapshots": {"preparation_count": prepared["snapshot_file_count"],
                "failure_receipt_count": len(snapshots),
                "direct_original_zip_matches": direct_snapshots,
                "not_directly_transported_count": len(missing_snapshots),
                "qualification": "Packet files, original containers, runtime files, and hidden archive members need not be transported in this Actions ZIP. The original snapshot map is preserved exactly; its untransported entries are not relabelled as directly verified."},
            "critical_evidence": {"manifest": "critical_evidence_manifest.json",
                                 "members": len(critical["critical_members"]),
                                 "bytes": sum(r["bytes"] for r in critical["critical_members"]),
                                 "all_extracted_bytes_match_original_zip": True},
            "original_receipt_identities": {
                n: ident(raw(n)) for n in ["evidence/control.json", "evidence/result.json",
                    "evidence/preparation.json", "evidence/snapshots.json",
                    "evidence/dependency-reuse.json", compile_member,
                    compile_member.removesuffix(".json") + ".log"]},
            "job_and_metadata_identities": {
                n: ident((HERE / n).read_bytes()) for n in ["job.log", "jobs.json", "artifacts.json"]},
            "review_actions": {"native_processes": 0, "downloads": 0, "remote_mutations": 0,
                               "packet_edits": 0, "arithmetic_evaluations": 0,
                               "full_zip_extractions": 0},
            "concrete_identity_errors": [],
            "conclusion": "The second attempt timed out in its sole fresh witness compile. Both original strict-compile/official-replay products remain byte-identical and retain only their original partial credit. The full four-type audit never ran. No new module or cohort acceptance is established, and no failed declaration can be identified from the empty log."
        }
        report_identity = save_json("artifact_intake.json", report)
    print(json.dumps({"archive_manifest": manifest_identity, "intake": report_identity,
                      "original_zip_members": len(inventory), "old_sources_checked": 86,
                      "old_unified_objects_checked": 86, "original_partial_members_checked": 27,
                      "direct_snapshot_matches": direct_snapshots,
                      "native_processes_in_intake": 0}, indent=2))
if __name__ == "__main__":
    main()
