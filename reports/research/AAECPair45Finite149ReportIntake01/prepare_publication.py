#!/usr/bin/env python3
"""Publish frozen accepted report snapshots through unchanged metadata gates.
Produce only a local candidate and exact pack. No remote ref is written.
"""
from __future__ import annotations
import base64, gzip, hashlib, json, os, pathlib, re, resource, subprocess, sys, time, zipfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
HERE = pathlib.Path(__file__).resolve().parent
BRANCH = "local/aaec-pair45-finite149-report-intake-01"
REPO = "taco-jpg/p196-algorithm"
EVIDENCE = pathlib.Path(os.environ["RUNNER_TEMP"]) / "aaec-pair45-finite149-report-intake"
SHA = re.compile(r"[0-9a-f]{40}\Z")
START = time.monotonic()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write(name, value):
    p = EVIDENCE / name
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(tmp, p)

def git(*args, check=True, input=None):
    r = subprocess.run(["git", *args], cwd=ROOT, input=input,
                       capture_output=True, text=True, timeout=300)
    if check and r.returncode:
        raise RuntimeError("Git operation failed: " + args[0] + " exit " + str(r.returncode))
    return r

def remote_head(branch):
    rows = git("ls-remote", "--heads", "origin", "refs/heads/" + branch).stdout.splitlines()
    if len(rows) != 1:
        raise RuntimeError("Expected exactly one remote branch")
    sha, ref = rows[0].split("\t")
    if not SHA.fullmatch(sha) or ref != "refs/heads/" + branch:
        raise RuntimeError("Invalid remote branch advertisement")
    return sha

def names(*args):
    return set(filter(None, git(args[0], "-z", *args[1:]).stdout.split("\0")))

def object_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def checked_path(name):
    p = pathlib.PurePosixPath(name)
    assert isinstance(name, str) and name and not p.is_absolute()
    assert str(p) == name and ".." not in p.parts and "\0" not in name
    return name

def file_at(commit, name):
    checked_path(name)
    rows = git("ls-tree", "-z", commit, "--", name).stdout.split("\0")
    rows = [x for x in rows if x]
    if not rows:
        return None
    assert len(rows) == 1
    meta, found = rows[0].split("\t", 1)
    mode, kind, sha = meta.split()
    assert found == name and mode == "100644" and kind == "blob"
    assert SHA.fullmatch(sha)
    return sha

def subtree(commit, name):
    value = git("rev-parse", commit + ":" + name).stdout.strip()
    assert SHA.fullmatch(value)
    return value

def check_file(name, pin):
    checked_path(name)
    p = ROOT / name
    assert p.is_file() and not p.is_symlink(), name
    raw = p.read_bytes()
    assert len(raw) == pin["bytes"] and object_id(raw) == pin["git_blob"], name
    if pin.get("sha256"):
        assert digest(raw) == pin["sha256"], name
    return raw

def run_gate(index, command):
    if time.monotonic() - START >= 1500:
        raise RuntimeError("Metadata job wall budget exhausted")
    log = EVIDENCE / ("gate-%02d.log" % index)
    begin = time.monotonic()
    with log.open("wb") as stream:
        p = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT,
                           timeout=min(1200, max(1, 1500-(time.monotonic()-START))))
    row = {"command":command, "native_returncode":p.returncode,
           "wall_seconds":time.monotonic()-begin,
           "log":log.name, "log_sha256":digest(log.read_bytes())}
    if p.returncode:
        write("GATE_FAILURE.json", row)
        raise RuntimeError("Metadata gate " + str(index) + " failed, exit " + str(p.returncode))
    return row

def retain_candidate_pack(candidate, main_head, head):
    assert SHA.fullmatch(candidate) and SHA.fullmatch(main_head) and SHA.fullmatch(head)
    assert git("rev-parse", candidate + "^1").stdout.strip() == main_head
    assert git("rev-parse", candidate + "^2").stdout.strip() == head
    pack = EVIDENCE / "candidate.pack"
    error_log = EVIDENCE / "candidate-pack.log"
    remaining = 1500 - (time.monotonic() - START)
    if remaining <= 0:
        raise RuntimeError("Metadata job wall budget exhausted before candidate retention")
    with pack.open("xb") as out, error_log.open("xb") as err:
        process = subprocess.run(
            ["git", "pack-objects", "--revs", "--stdout"],
            input=(candidate + "\n^" + main_head + "\n^" + head + "\n").encode("ascii"),
            cwd=ROOT, stdout=out, stderr=err, timeout=min(180, remaining))
    assert process.returncode == 0, "Candidate pack creation failed"
    assert 0 < pack.stat().st_size <= 32 * 1024**2, "Candidate pack exceeds its retention bound"
    remaining = 1500 - (time.monotonic() - START)
    if remaining <= 0:
        raise RuntimeError("Metadata job wall budget exhausted before candidate pack validation")
    verified = subprocess.run(
        ["git", "index-pack", "--strict", str(pack)], cwd=ROOT,
        capture_output=True, text=True, timeout=min(180, remaining))
    assert verified.returncode == 0, "Candidate pack validation failed"
    assert SHA.fullmatch(verified.stdout.strip()), "Unexpected candidate pack identity"
    index = pack.with_suffix(".idx")
    assert index.is_file() and not index.is_symlink() and index.stat().st_size <= 1024**2
    return {
        "status":"PASS", "native_pack_returncode":process.returncode,
        "native_index_returncode":verified.returncode,
        "pack_sha1":verified.stdout.strip(),
        "pack":{"file":pack.name,"sha256":digest(pack.read_bytes()),"bytes":pack.stat().st_size},
        "index":{"file":index.name,"sha256":digest(index.read_bytes()),"bytes":index.stat().st_size},
        "excluded_existing_parents":[main_head,head], "remote_ref_mutations":0
    }

def verify_evidence(m):
    # Exact completed targets may be retained before their batch finishes.
    # Recognize only the explicitly independently reviewed partial-container schemas.
    partial = {
        "p196.root.pair45_first94_actual_review.v1": (
            "PASS_ACTUAL_COMPILE0_OFFICIAL_SAME_OBJECT_REPLAY0", "raw_report_status", ()),
        "p196.root.pair45_second54_actual_review.v1": (
            "PASS_ACTUAL_COMPILE0_OFFICIAL_SAME_OBJECT_REPLAY0", "raw_report_status", ()),
        "p196.root.gate35_window_actual_review.v1": (
            "PASS_ACTUAL_COMPILE0_OFFICIAL_SAME_OBJECT_REPLAY0", "raw_report_status", ()),
        "p196.independent.prefix3_small_reflection_partial_actual_review.v1": (
            "PASS_TARGET_ONLY_SMALL_REFLECTION", "whole_gate_status",
            ("all121_pairs_rehashed_before_and_after_whole_gate_failure",)),
        "p196.prefix3.stationary_batch_actual_review.v1": (
            "PASS_COMPLETED_TARGETS_ONLY", "snapshot_whole_gate_status",
            ("all122_source_object_pairs_rehashed_before_after",)),
        "p196.prefix3.moving_batch_actual_review.v1": (
            "PASS_COMPLETED_TARGETS_ONLY", "snapshot_whole_gate_status",
            ("all125_source_object_pairs_rehashed_before_after",)),
        "p196.prefix3.split_gate_actual_review.v1": (
            "PASS_COMPLETED_TARGETS_ONLY", "snapshot_whole_gate_status",
            ("all125_prior_records_unchanged", "all250_retained_carrier_members_hash_checked")),
        "p196.independent.local_four_data_partial_actual_review.v1": (
            "PASS_TARGET_ONLY_LOCAL_CUT_DATA", "whole_gate_status",
            ("all109_pairs_rehashed_before_after",)),
        "p196.local_four_gate33.actual_review.v1": (
            "PASS_131_TARGETS_ONLY_CONTAINER_FAILED", None,
            ("all110_prior_pairs_rehashed_after_terminal_failure",
             "all_direct_dependencies_exact_at_each_target",
             "all_native_compile_and_same_object_replay_exits_zero",
             "all_source_object_log_receipt_bytes_checked")),
    }

    def reviewed_targets(review, payload, spec):
        root_schemas = {
            "p196.root.pair45_first94_actual_review.v1": (94, "failed"),
            "p196.root.pair45_second54_actual_review.v1": (54, "failed"),
            "p196.root.pair45_final1_recovery04_actual_review.v1": (1, "passed"),
        }
        if review["schema"] in root_schemas:
            count, status = root_schemas[review["schema"]]
            assert review["status"] == "PASS_ACTUAL_COMPILE0_OFFICIAL_SAME_OBJECT_REPLAY0"
            assert review["compiler_calls_by_reviewer"] == review["replay_calls_by_reviewer"] == 0
            assert review["accepted_count"] == count
            assert review["raw_report_status"] == spec["container_status"] == status
            assert review["input_manifest_sha256"] == spec["manifest_sha256"]
            report = json.loads(payload[spec["report_member"]])
            targets = review["accepted_records"]
            assert isinstance(targets, dict) and len(targets) == count
            selected_modules = spec["selected_modules_in_snapshot"]
            assert selected_modules == sorted(set(selected_modules)) and selected_modules
            assert set(selected_modules) <= set(targets)
            assert set(targets) == {n for n,t in report["targets"].items() if t["passed"] is True}
            if review["schema"] != "p196.root.pair45_first94_actual_review.v1":
                assert sorted(targets) == selected_modules
            expected_files = {}
            source_aliases = {}
            for module, target in targets.items():
                assert target == report["targets"][module] and target["passed"] is True
                rel = module.replace(".", "/")
                stem = "verification/" + module.replace(".", "_") + ".ci_None"
                expected_files["overlay/" + rel + ".lean"] = target["source_sha256"]
                expected_files["overlay/" + rel + ".olean"] = target["olean_sha256"]
                expected_files[stem + ".source.lean"] = target["source_sha256"]
                source_aliases["overlay/" + rel + ".lean"] = "source/" + rel + ".lean"
                source_aliases[stem + ".source.lean"] = "source/" + rel + ".lean"
                receipt = stem + ".json"
                assert json.loads(payload[receipt]) == target
                expected_files[receipt] = digest(payload[receipt])
                for step in target["steps"]:
                    expected_files[step["log"]] = step["log_sha256"]
            assert review["bound_files"] == expected_files and len(expected_files) == 6 * count
            assert json.loads(payload["SOURCE_ALIASES.json"]) == source_aliases
            # Each bounded evidence group stores raw objects for its disjoint
            # selected subset. The complete original review and non-object
            # evidence remain byte-identical in every group.
            selected_objects = {"overlay/"+n.replace(".","/")+".olean" for n in selected_modules}
            assert {n for n in payload if n.endswith(".olean")} == selected_objects
            assert not any(n.endswith(".olean.gz") for n in payload)
            for name, expected in expected_files.items():
                member = source_aliases.get(name, name)
                if name.endswith(".olean") and name not in selected_objects:
                    assert member not in payload
                    continue
                assert digest(payload[checked_path(member)]) == expected
            assert review["prior_pairs_freshly_hashed"] == spec["prior_pairs"]
            assert review["P196_decided"] is False
            assert review["prefix_included_in_full149"] is True
            if review["schema"] == "p196.root.pair45_second54_actual_review.v1":
                assert review["native_terminal_exit"] == 1
                assert digest(payload["NATIVE_LAUNCH01.json"]) == review["native_launch_sha256"]
            if review["schema"] == "p196.root.pair45_final1_recovery04_actual_review.v1":
                assert review["native_terminal_exit"] == 0 and review["native_session_id"] == 6048
                assert digest(payload["NATIVE_LAUNCH01.json"]) == review["native_launch_sha256"]
                assert digest(payload["NATIVE_SESSION_TERMINAL04.json"]) == review["native_terminal_receipt_sha256"]
                assert review["previous_invocation"] == {"not_resumed": True, "session_id": 21475, "status": "UNKNOWN_OUTPUT_LOST"}
                loss = json.loads(payload["history/SESSION21475_LOSS_OBSERVATION.json"])
                assert loss["schema"] == "p196.pair45.session21475.recovery_observation.v1"
                prior = loss["original_cached_record"]
                assert prior["launch"]["session_id"] == 21475
                assert prior["poll"]["native_exit_observed"] is False
                assert prior["proof_outcome"] == "UNKNOWN_PENDING_NATIVE_EVIDENCE_RECOVERY"
            return list(targets.values())
        if review["schema"] in ("p196.local_four_gate33.actual_review.v1",
                                 "p196.local_four_gate36.actual_review.v1"):
            raw_inventory=payload[spec["actual_review_inventory_member"]]
            assert digest(raw_inventory) == review["accepted_inventory_sha256"]
            inventory=json.loads(raw_inventory)
            if review["schema"] == "p196.local_four_gate33.actual_review.v1":
                assert inventory["actual_container_report_sha256"] == spec["report_sha256"]
                assert inventory["parent_manifest_sha256"] == spec["manifest_sha256"]
                assert inventory["container_status"] == spec["container_status"] == "failed"
                targets=inventory["accepted_targets"]
                assert [x["module"] for x in targets] == review["accepted_targets"]
                assert len(targets) == review["accepted_count"] == 131
                assert review["whole_batch_accepted"] is False
                assert review["full_local_cut_application_accepted"] is False
                return targets
            assert inventory["module"] == review["accepted_target"]
            assert review["all241_prior_pairs_rehashed_after_completion"] is True
            assert review["all_direct_dependencies_match_actual_accepted_pairs"] is True
            assert review["namespace_repair_exact_and_statements_unchanged"] is True
            assert review["prior33_failed_container_preserved"] is True
            return [inventory]
        for key in ("accepted_targets", "targets"):
            if key in review:
                value=review[key]
                return list(value.values()) if isinstance(value,dict) else value
        for key in ("accepted_target", "target"):
            if key in review:
                return [review[key]]
        raise AssertionError("Missing independently reviewed target list")

    payload_cache={}
    def payload_for(spec):
        assert spec["storage"] == "zip"
        parts=spec["archive_parts"]
        assert 1 <= len(parts) <= 6 and len(set(parts)) == len(parts)
        assert parts[0] == spec["archive_path"]
        cache_key=tuple(parts)
        if cache_key in payload_cache:
            previous,payload=payload_cache[cache_key]
            assert previous == spec["members"]
            return payload
        payload={}
        total=0
        for path in parts:
            assert path in m["publication_files"]
            with zipfile.ZipFile(ROOT / checked_path(path)) as z:
                entries=z.infolist()
                assert len(entries) <= 128 and len({x.filename for x in entries}) == len(entries)
                total+=sum(x.file_size for x in entries)
                assert total <= 8*1024**2
                for entry in entries:
                    name=checked_path(entry.filename)
                    assert name not in payload
                    payload[name]=z.read(entry)
        assert set(payload) == set(spec["members"])
        for name, raw in payload.items():
            assert len(raw) == spec["members"][name]["bytes"]
            assert digest(raw) == spec["members"][name]["sha256"]
        payload_cache[cache_key]=(spec["members"],payload)
        return payload

    def container(payload, spec):
        raw = payload[spec["report_member"]]
        assert digest(raw) == spec["report_sha256"]
        report = json.loads(raw)
        assert report["schema"] == "p196.standalone_target_gate.v1"
        assert report["method"] == "standalone_source_object_bound_target_compile_and_official_kernel_replay"
        assert digest(payload["manifest.json"]) == spec["manifest_sha256"] == report["input_manifest_sha256"]
        manifest = json.loads(payload["manifest.json"])
        assert report["requested_modules"] == manifest["pending_modules"]
        assert list(report["targets"]) == report["requested_modules"][:len(report["targets"])]
        assert report["dependency_rebuilds"] == report["protected_baseline_dependency_rebuilds"] == report["invented_lake_traces"] == 0
        assert report["canonical_whole_closure_gate"] is False
        assert report["rules"] == "passed_using_unchanged_canonical_lean_source_functions"
        assert report["runner_sha256"] == manifest["runner_sha256"] == digest(payload["run_targets_provenance.py"]) == "5b4f596d4ff5678cb5a35c0581ed67cb1d2b49bf6c46e4d17037948338f1b9a0"
        assert report["toolchain"] == manifest["toolchain"] == payload["lean-toolchain"].decode().strip() == "leanprover/lean4:v4.19.0"
        assert report["compiler_binary_sha256"] == manifest["expected_compiler_binary_sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
        assert report["official_checker_binary_sha256"] == manifest["expected_checker_binary_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
        assert report["official_checker_commit"] == manifest["official_checker_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f"
        assert manifest["resource_contract"] == {"address_space_bytes":8*1024**3,"cpu_seconds":1200,
            "official_replay_required":True,"threads":1,"wall_seconds_per_command":1200,"warning_as_error":True}
        for module in report["requested_modules"]:
            source = payload["source/"+module.replace(".","/")+".lean"]
            assert digest(source) == manifest["modules"][module]["source_sha256"]
        selection=json.loads(payload[spec["selection_member"]])
        assert selection["schema"] == "p196.partial_batch.report_snapshot_selection.v1"
        assert selection["raw_report_sha256"] == spec["report_sha256"]
        assert selection["container_status"] == report["status"]
        chosen=sorted(s["module"] for s in m["accepted_report_evidence"]
                      if s["snapshot_id"] == spec["snapshot_group"])
        assert selection["selected_modules"] == spec["selected_modules_in_snapshot"] == chosen
        receipts=selection["receipt_members"]
        omitted=selection["historical_incomplete_receipts_unavailable"]
        assert set(receipts)|set(omitted) == set(report["targets"])
        assert not set(receipts)&set(omitted) and set(chosen) <= set(receipts)
        for module, target in report["targets"].items():
            assert target["module"] == module and target["source_unchanged"] is True
            assert target["source_sha256"] == manifest["modules"][module]["source_sha256"]
            assert target["official_checker_binary_sha256"] == report["official_checker_binary_sha256"]
            assert target["official_checker_commit"] == report["official_checker_commit"]
            receipt = "verification/"+module.replace(".","_")+".ci_None.json"
            if module in receipts:
                assert receipts[module] == receipt and json.loads(payload[receipt]) == target
            else:
                assert module not in chosen and target["passed"] is False
                assert report["status"] == "incomplete" and receipt not in payload
                assert all(s["exit"] == s["native_returncode"] == 0 for s in target["steps"])
                # A later rewritten receipt is not represented as this earlier snapshot.
            for step in target["steps"]:
                assert step["exit"] == step["native_returncode"]
                assert digest(payload[step["log"]]) == step["log_sha256"]
        return report, manifest

    observations = []
    assert len(m["accepted_report_evidence"]) == 149
    assert len({s["module"] for s in m["accepted_report_evidence"]}) == 149
    groups = {"first94a":47, "first94b":47, "second54":54, "final1":1}
    assert set(m["evidence_snapshots"]) == set(groups)
    for group, count in groups.items():
        snapshot = m["evidence_snapshots"][group]
        assert snapshot["snapshot_group"] == group
        chosen = sorted(s["module"] for s in m["accepted_report_evidence"] if s["snapshot_id"] == group)
        assert len(chosen) == count and snapshot["selected_modules_in_snapshot"] == chosen
    first = m["evidence_snapshots"]["first94a"]
    second = m["evidence_snapshots"]["first94b"]
    for field in ("report_sha256", "manifest_sha256", "actual_review_sha256", "prior_pairs"):
        assert first[field] == second[field]
    a, b = set(first["selected_modules_in_snapshot"]), set(second["selected_modules_in_snapshot"])
    assert not a & b and len(a | b) == 94
    reviewed = json.loads(payload_for(first)[first["actual_review_member"]])["accepted_records"]
    assert a | b == set(reviewed)
    for selected in m["accepted_report_evidence"]:
        snapshot=m["evidence_snapshots"][selected["snapshot_id"]]
        assert not (set(snapshot)&set(selected)-{"gate"})
        assert selected["gate"] == snapshot["gate"]
        spec={**snapshot,**selected}
        payload = payload_for(spec)
        report, manifest = container(payload,spec)
        assert report["status"] == spec["container_status"]
        assert report["errors"] == spec["container_errors"]
        assert list(report["targets"]) == spec["container_target_modules"]
        assert report["requested_modules"] == spec["container_requested_modules"]
        target = report["targets"][spec["module"]]
        assert target["passed"] is True and target["source_unchanged"] is True
        assert target["source_sha256"] == spec["source_sha256"]
        assert target["compiled_olean_sha256"] == target["post_replay_olean_sha256"] == target["olean_sha256"] == spec["object_sha256"]
        assert [x["step"] for x in target["steps"]] == ["compile","kernel_replay"]
        assert all(x["exit"] == x["native_returncode"] == 0 for x in target["steps"])
        assert target["axioms"] == spec["axioms"]
        assert spec["endpoints"] == len(target["axioms"])
        assert all(set(a) <= {"propext","Quot.sound","Classical.choice"} for a in target["axioms"].values())
        assert set(target["axioms"]) == set(manifest["modules"][spec["module"]]["expected_endpoints"])
        assert set(spec["log_members"]) == {"compile","kernel_replay"}
        for step in target["steps"]:
            assert spec["log_members"][step["step"]] == step["log"]
        assert digest(payload[spec["source_member"]]) == spec["source_sha256"]
        assert 0 < len(payload[spec["object_member"]]) <= 8*1024**2
        assert digest(payload[spec["object_member"]]) == spec["object_sha256"]
        assert digest((ROOT/checked_path(spec["source_snapshot"])).read_bytes()) == spec["source_sha256"]
        assert digest(payload[spec["actual_review_member"]]) == spec["actual_review_sha256"]
        review = json.loads(payload[spec["actual_review_member"]])
        assert isinstance(review["status"],str) and review["status"].startswith("PASS")
        assert review["status"] == spec["actual_review_status"]
        assert review.get("report_sha256",review.get("raw_report_snapshot_sha256",review.get("raw_report_sha256"))) == spec["report_sha256"]
        assert review.get("manifest_sha256",review.get("input_manifest_sha256")) == spec["manifest_sha256"]
        reviewed=[x for x in reviewed_targets(review,payload,spec) if x["module"] == spec["module"]]
        assert len(reviewed)==1
        selected_review=reviewed[0]
        assert selected_review["source_sha256"] == spec["source_sha256"]
        assert selected_review.get("object_sha256",selected_review.get("olean_sha256",selected_review.get("compiled_olean_sha256"))) == spec["object_sha256"]
        assert selected_review["axioms"] == spec["axioms"]
        if spec["actual_review_inventory_member"] is not None:
            assert selected_review["steps"] == target["steps"]
            assert selected_review["dependency_source_object_hashes"] == target["dependency_source_object_hashes"]
            assert selected_review["expected_endpoints"] == manifest["modules"][spec["module"]]["expected_endpoints"]
            receipt_member="verification/"+spec["module"].replace(".","_")+".ci_None.json"
            assert digest(payload[receipt_member]) == selected_review["native_receipt_sha256"]
        inventory = json.loads(payload[spec["inventory_member"]])
        prior = {k:v for k,v in manifest["modules"].items() if v["status"] == "previously_verified"}
        assert inventory["count"] == len(prior) == spec["prior_pairs"] == report["validated_previous_dependency_objects"]
        assert set(inventory["module_pairs"]) == set(prior)
        assert inventory["manifest_sha256"] == spec["manifest_sha256"]
        assert inventory["raw_report_sha256"] == spec["report_sha256"]
        assert inventory["archive_sha256"] == manifest["archive_sha256"]
        assert inventory["accepted_archive_members_read_only_rehashed"] is True
        assert inventory["compiler_checker_solver_calls"] == 0
        for module, pair in inventory["module_pairs"].items():
            assert pair["source_sha256"] == prior[module]["source_sha256"]
            assert pair["olean_sha256"] == prior[module]["olean_sha256"]
            assert pair["source_bytes"] > 0 and pair["olean_bytes"] > 0
        assert report["validated_pending_targets"] == len(manifest["pending_modules"])
        assert report["validated_input_files"] == 2*len(prior)+len(manifest["pending_modules"])
        imports = {x for x in manifest["modules"][spec["module"]]["imports"] if x.startswith("P196.")}
        assert set(target["dependency_source_object_hashes"]) == imports
        for module, pair in target["dependency_source_object_hashes"].items():
            pin = manifest["modules"][module]
            assert pair["source_sha256"] == pin["source_sha256"]
            if pin["status"] == "previously_verified":
                assert pair["olean_sha256"] == pin["olean_sha256"]
            else:
                previous = report["targets"][module]
                assert previous["passed"] is True
                assert pair["olean_sha256"] == previous["compiled_olean_sha256"] == previous["post_replay_olean_sha256"]
        if report["status"] == "passed":
            assert not report["errors"] and report["previous_dependencies_unchanged"] is True
            assert list(report["targets"]) == manifest["pending_modules"]
            assert all(t["passed"] is True for t in report["targets"].values())
            assert report["fresh_target_compiles"] == report["fresh_target_official_replays"] == len(report["targets"])
            assert report["target_endpoints_audited"] == sum(len(t["axioms"]) for t in report["targets"].values())
        else:
            assert report["status"] in ("failed","incomplete") and review["schema"] in partial
            exact_status,status_field,rehashed_fields=partial[review["schema"]]
            assert review["status"] == exact_status
            if status_field is None:
                assert review["schema"] == "p196.local_four_gate33.actual_review.v1"
                assert json.loads(payload[spec["actual_review_inventory_member"]])["container_status"] == report["status"]
            else:
                assert review[status_field] == report["status"]
            assert all(review[field] is True for field in rehashed_fields)
            assert "previous_dependencies_unchanged" not in report and "target_endpoints_audited" not in report
            if "whole_gate_completion_claimed" in review:
                assert review["whole_gate_completion_claimed"] is False
            if report["status"] == "failed":
                assert report["errors"]
                assert any(t["passed"] is False and any(s["native_returncode"] != 0 for s in t["steps"])
                           for t in report["targets"].values())
            else:
                assert not report["errors"]

        observations.append({"module":spec["module"],"source_sha256":spec["source_sha256"],
            "object_sha256":spec["object_sha256"],"actual_report_sha256":spec["report_sha256"],
            "historical_whole_gate_status":report["status"],"selected_target_passed":True,
            "whole_gate_acceptance_claimed":report["status"]=="passed",
            "manifest_log_bytes_checked_here":True,"object_bytes_rehashed_here":True,
            "prior_pairs_bound_to_exact_archive_inventory":len(prior),
            "native_exits":[0,0],"verification_scope":"previous standalone target acceptance; evidence checked without rerun"})
    assert sum(s["endpoints"] for s in m["accepted_report_evidence"]) == 153
    for spec in m["failed_history"]:
        payload=payload_for(spec)
        raw=payload[spec["report_member"]]
        assert digest(raw)==spec["report_sha256"]
        report=json.loads(raw)
        assert report["status"] == spec["status"] == "failed"
        assert report["errors"] == spec["errors"] and report["errors"]
        assert list(report["targets"]) == spec["target_modules"]
        assert spec["selected_as_accepted"] is False
        assert report["dependency_rebuilds"] == report["protected_baseline_dependency_rebuilds"] == 0
        assert not report["targets"] or any(t["passed"] is False for t in report["targets"].values())
        # Earlier accepted leaves in a later failed report retain only their
        # separately selected immutable acceptance records above.

    return observations


def verify_inputs(m, main_head):
    for name,pin in {**m["publication_files"],**m["control_files"]}.items():
        check_file(name,pin)
    assert (HERE/"manifest.json").read_bytes() == MANIFEST_BYTES
    tree = git("write-tree").stdout.strip()
    for path,sha in m["protected_subtrees"].items():
        assert subtree(tree,path) == subtree(main_head,path) == sha, path
    for name,sha in m["protected_git_blobs"].items():
        assert file_at(tree,name) == file_at(main_head,name) == sha, name
    sensitive = names("diff","--name-only",main_head,tree,"--","lean","tools","research","AGENTS.md",".github")
    assert not sensitive, sorted(sensitive)
    return tree

def main():
    global MANIFEST_BYTES
    EVIDENCE.mkdir(parents=True,exist_ok=False)
    result={"schema":"p196.pair45_finite149_reports.metadata_result.v1","status":"RUNNING",
            "main_modified":False,"P196_decided":False,"new_Lean_compiles":0,"new_kernel_replays":0}
    write("RESULT.json",result)
    try:
        resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
        resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
        if hasattr(os,"sched_getaffinity"):
            os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
        assert os.environ.get("GITHUB_REPOSITORY") == REPO
        assert os.environ.get("GITHUB_REF_NAME") == BRANCH
        head=git("rev-parse","HEAD").stdout.strip()
        assert head == os.environ["GITHUB_SHA"] and SHA.fullmatch(head)
        assert not git("status","--porcelain","--untracked-files=all").stdout
        MANIFEST_BYTES=(HERE/"manifest.json").read_bytes()
        m=json.loads(MANIFEST_BYTES)
        assert m["schema"] == "p196.pair45_finite149_reports.no_ref_input.v1"
        assert m["publication_mode"] == "local_unreferenced_candidate"
        assert m["remote_ref_mutations"] == 0 and m["active_Lean_additions"] == []
        manifest_path=str((HERE/"manifest.json").relative_to(ROOT))
        allowed_payload=set(m["publication_files"])|set(m["control_files"])|{manifest_path}
        assert all(p.startswith("reports/research/") for p in allowed_payload)
        assert all(not p.endswith(".lean") for p in allowed_payload)
        for name,pin in {**m["publication_files"],**m["control_files"]}.items():
            check_file(name,pin)
        git("merge-base","--is-ancestor",m["main_snapshot"],head)
        assert names("diff","--name-only",m["main_snapshot"],head,"--") == allowed_payload
        for path,sha in m["protected_subtrees"].items():
            assert subtree(head,path) == sha,path
        acceptance=verify_evidence(m)
        main_head=remote_head("main")
        git("fetch","--no-tags","origin",main_head)
        git("merge-base","--is-ancestor",m["main_snapshot"],main_head)
        for path,sha in m["protected_subtrees"].items():
            assert subtree(main_head,path) == sha,"Owner source tree advanced: "+path
        for name,sha in m["protected_git_blobs"].items():
            assert file_at(main_head,name) == sha,"Owner policy file advanced: "+name
        preimages={}
        for name in sorted(allowed_payload):
            expected=file_at(head,name)
            actual=file_at(main_head,name)
            assert expected and actual in (None,expected),"Publication conflict: "+name
            preimages[name]=actual
        git("read-tree","--reset","-u",main_head)
        git("restore","--source="+head,"--staged","--worktree","--",*sorted(allowed_payload))
        input_tree=verify_inputs(m,main_head)
        assert names("diff","--name-only",main_head,input_tree,"--") <= allowed_payload
        write("INPUT_BINDING.json",{"status":"PASS","draft_commit":head,"observed_main":main_head,
            "manifest_sha256":digest(MANIFEST_BYTES),"protected_subtrees":m["protected_subtrees"],
            "report_preimages":preimages,"actual_standalone_evidence":acceptance,
            "active_Lean_sources_unchanged":True,"current_owner_tools_unchanged":True,
            "source_object_evidence_not_reexecuted":True})
        sys.path.insert(0,str(ROOT/"tools"))
        import research_catalog
        outputs=tuple(research_catalog.OUTPUTS)
        assert len(outputs)==14 and all(p.startswith("docs/") for p in outputs)
        commands=[
            [sys.executable,"-B","-m","unittest","discover","-s","tools","-p","test_*.py"],
            [sys.executable,"-B","tools/research_catalog.py","--write"],
            [sys.executable,"-B","tools/research_catalog.py","--check"],
            [sys.executable,"-B","tools/check_references.py","--check"],
            [sys.executable,"-B","tools/audit_checkpoints.py","--check"],
            [sys.executable,"-B","tools/audit_preservation.py","--check"],
            [sys.executable,"-B","calculation/new_structures/U44/test_alert_check.py"],
            [sys.executable,"-B","tools/verify.py","--changed",head],
        ]
        steps=[]
        for i,command in enumerate(commands):
            steps.append(run_gate(i,command))
            write("STEPS.json",{"status":"RUNNING","steps":steps})
        verify_log=(EVIDENCE/"gate-07.log").read_text()
        assert "0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)" in verify_log
        assert "[axioms] 0 endpoints checked" in verify_log
        assert "ALL CHECKS PASSED (changed files only" in verify_log
        verify_inputs(m,main_head)
        worktree_changes=names("diff","--name-only","--")|names("ls-files","--others","--exclude-standard")
        assert worktree_changes <= set(outputs),sorted(worktree_changes-set(outputs))
        git("add","--",*outputs)
        tree=verify_inputs(m,main_head)
        publication_delta=names("diff","--name-only",main_head,tree,"--")
        assert publication_delta <= allowed_payload|set(outputs),sorted(publication_delta-allowed_payload-set(outputs))
        candidate=git("-c","user.name=github-actions[bot]",
            "-c","user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit-tree",tree,"-p",main_head,"-p",head,
            input="Publish retained pair45 finite certificate and conditional application\n").stdout.strip()
        assert SHA.fullmatch(candidate)
        pack=retain_candidate_pack(candidate,main_head,head)
        observed_after=remote_head("main")
        result.update(status="VERIFIED_UNREFERENCED_CANDIDATE",candidate_commit=candidate,
            candidate_tree=tree,observed_main=main_head,draft_commit=head,steps=steps,
            changed_from_main=sorted(publication_delta),protected_subtrees=m["protected_subtrees"],
            current_owner_tools_unchanged=True,active_Lean_sources_unchanged=True,
            actual_standalone_evidence=acceptance,source_object_evidence_not_reexecuted=True,
            generated_catalog={p:{"sha256":digest((ROOT/p).read_bytes()),"bytes":(ROOT/p).stat().st_size} for p in outputs},
            candidate_pack=pack,remote_ref_mutations=0,git_push_invocations=0,
            main_snapshot_still_current=observed_after==main_head,observed_main_after=observed_after,
            main_ref_update_requires_final_expected_head_review=True,
            candidate_commit_is_local_until_exact_object_export=True,wall_seconds=time.monotonic()-START)
        write("STEPS.json",{"status":"PASS","steps":steps});write("RESULT.json",result)
        print(json.dumps({k:result[k] for k in ["status","candidate_commit","candidate_tree","observed_main",
            "main_snapshot_still_current","main_modified","new_Lean_compiles","new_kernel_replays","remote_ref_mutations"]},sort_keys=True),flush=True)
        return 0
    except Exception as exc:
        result.update(status="FAILED_OR_UNCONFIRMED",error=type(exc).__name__+": "+str(exc),
                      wall_seconds=time.monotonic()-START)
        write("RESULT.json",result)
        print(json.dumps({"status":result["status"],"error":result["error"]},sort_keys=True),flush=True)
        return 1

if __name__=="__main__":
    raise SystemExit(main())
