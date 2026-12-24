#!/usr/bin/env python3
"""Read exact completed Actions artifacts; never execute their contents."""
import hashlib, json, os, pathlib, re, shutil, sys, traceback
HERE = pathlib.Path(__file__).resolve().parent
name = sys.argv[1]
download = pathlib.Path(sys.argv[2]).resolve()
out = pathlib.Path(sys.argv[3]).resolve()
sha = lambda raw: hashlib.sha256(raw).hexdigest()
assert os.environ.get("GITHUB_ACTIONS") == "true"
assert shutil.disk_usage(pathlib.Path.cwd()).free >= 64 * 1024 * 1024
assert download.is_dir() and not download.is_symlink()
assert not out.exists() and not out.is_relative_to(download)
cfg = json.loads((HERE / "targets.json").read_bytes())[name]
assert sha(pathlib.Path(__file__).read_bytes()) == cfg["reader_sha256"]
out.mkdir(parents=True, exist_ok=False)
retained = out / "original_members"
retained.mkdir()
files = []
total = 0

def dump(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

try:
    for p in sorted(download.rglob("*")):
        assert not p.is_symlink()
        assert p.resolve().is_relative_to(download)
        if not p.is_file():
            assert p.is_dir()
            continue
        relative = p.relative_to(download).as_posix()
        assert ".." not in pathlib.PurePosixPath(relative).parts
        assert p.stat().st_size <= 128 * 1024 * 1024
        total += p.stat().st_size
        assert total <= 512 * 1024 * 1024 and len(files) < 10000
        destination = retained / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, destination)
        raw = destination.read_bytes()
        assert raw == p.read_bytes()
        files.append({"path": relative, "bytes": len(raw), "sha256": sha(raw)})
    dump(out / "retained_members.json", {"files": files, "total_bytes": total})
    assert len(files) == cfg["expected_member_count"]
    roots = {p.parent.parent for p in retained.rglob("source_receipt.json")
        if re.fullmatch(r"round_[0-9]{4}", p.parent.name)}
    assert len(roots) == 1, "Expected one original output root."
    root = roots.pop()

    def read(relative):
        p = root / relative
        assert p.resolve().is_relative_to(root) and not p.is_symlink()
        assert p.is_file()
        return p.read_bytes()

    def obj(relative):
        return json.loads(read(relative))

    def digest_record(relative):
        raw = read(relative)
        return {"path": relative, "bytes": len(raw), "sha256": sha(raw)}

    intake_raw = (HERE / cfg["intake"]["stored_path"]).read_bytes()
    assert sha(intake_raw) == cfg["intake"]["sha256"]
    intake = json.loads(intake_raw)
    assert intake["base"] == cfg["base"] and intake["P196_resolved"] is False
    own = {p[5:-5].replace("/", "."): h for p,h in intake["source_modules"].items()}
    assert set(cfg["sources"]) == set(intake["source_modules"])
    for path, pin in cfg["sources"].items():
        raw = (HERE / pin["stored_path"]).read_bytes()
        assert sha(raw) == pin["sha256"] == intake["source_modules"][path]
        assert len(raw) == pin["bytes"]
    projects = {}
    for path, pin in cfg["registries"].items():
        raw = (HERE / pin["stored_path"]).read_bytes()
        assert sha(raw) == pin["sha256"] and len(raw) == pin["bytes"]
        listed = [row for row in intake["payload"] if row["path"] == path]
        assert len(listed) == 1
        assert listed[0]["sha256"] == pin["sha256"] and listed[0]["bytes"] == pin["bytes"]
        projects.update(json.loads(raw))
    actual_round_names = {p.name for p in root.glob("round_*") if p.is_dir() and list(p.rglob("*"))}
    expected_round_names = {"round_%04d" % number for number in cfg["round_numbers"]}
    assert actual_round_names == expected_round_names
    assert not (root / "publication_receipt.json").exists(), "An unanticipated final publication must be reviewed."
    rounds = []
    for number in cfg["round_numbers"]:
        prefix = "round_%04d/" % number
        expected = cfg["rounds"][str(number)]
        source = obj(prefix + "source_receipt.json")
        build = obj(prefix + "full_build_receipt.json")
        bundle = obj(prefix + "bundle_receipt.json")
        assert source == expected["source_receipt"]
        assert build == expected["build_receipt"]
        assert source["bootstrap"] == cfg["bootstrap"]
        assert source["base"] == bundle["prerequisite"] == cfg["base"]
        assert source["commit"] == build["source_commit"] == bundle["head"]
        assert sha(read(prefix + "full_build.log")) == build["log_sha256"]
        assert len(read(prefix + "full_build.log")) == build["log_bytes"]
        assert sha(read(prefix + "checked_source.bundle")) == bundle["sha256"]
        assert len(read(prefix + "checked_source.bundle")) == bundle["bytes"]
        receipt = {"round": number, "source": source, "build": build, "bundle": bundle,
            "receipt_files": [digest_record(prefix + file) for file in
                ("source_receipt.json","full_build_receipt.json","bundle_receipt.json")],
            "full_build": digest_record(prefix + "full_build.log"),
            "source_bundle": digest_record(prefix + "checked_source.bundle")}
        if cfg["kind"] == "passed_rounds_publication_blocked":
            assert build["exit_code"] == 0
            report_raw = read(prefix + "verification.json")
            report = json.loads(report_raw)
            published = obj(prefix + "publication_receipt.json")
            assert report["status"] == "passed" and report["errors"] == []
            assert report["mode"] == "changed" and report["base"] == cfg["base"]
            assert report["source_commit"] == source["commit"]
            assert report["toolchain"] == "leanprover/lean4:v4.19.0"
            assert report["verification_script_sha256"] == cfg["verifier_sha256"]
            assert report["verification_support_sha256"]["lean_source.py"] == cfg["parser_sha256"]
            assert set(report["allowed_axioms"]) == {"propext","Classical.choice","Quot.sound"}
            for phase in ("rules","build","kernel_replay","axioms"):
                assert report["phases"][phase]["status"] == "passed"
            replay = report["phases"]["kernel_replay"]
            assert replay["incomplete_count"] == 0
            assert replay["module_count"] == expected["selected_modules"]
            assert replay["requested_replay_count"] == expected["fresh_official_replays"]
            assert replay["accepted_unchanged_count"] == expected["accepted_unchanged_replays"]
            for module, digest in own.items():
                assert report["source_modules_sha256"][module] == digest
                assert module in replay["accepted_module_keys"]
            tree_material = {"modules": report["source_modules_sha256"],
                "registry": report["registry_sha256"], "toolchain": report["toolchain"]}
            assert sha(json.dumps(tree_material, sort_keys=True).encode()) == report["source_tree_sha256"]
            audits = {}
            for key, project in projects.items():
                audit = report["endpoint_audits"][key]
                assert set(audit["requested"]) == set(project["endpoints"]) == set(audit["observed_axioms"])
                assert all(set(a).issubset({"propext","Classical.choice","Quot.sound"})
                    for a in audit["observed_axioms"].values())
                audits[key] = audit
            assert published["status"] == "NOT_PUSHED_MAIN_ADVANCED"
            assert published["commit"] == source["commit"] and published["force"] is False
            assert published["expected_main"] == source["main_before_gate"]
            if expected.get("observed_main_after_gate") is not None:
                assert published["observed_main"] == expected["observed_main_after_gate"]
            else:
                assert re.fullmatch(r"[0-9a-f]{40}", published["observed_main"])
                assert published["observed_main"] != published["expected_main"]
            receipt.update(status="ACTUAL_PASSED_CANONICAL_ROUND_NOT_PUBLISHED",
                report_sha256=sha(report_raw), report_bytes=len(report_raw),
                source_tree_sha256=report["source_tree_sha256"],
                phases=report["phases"], own_source_hashes=own, own_endpoint_audits=audits,
                publication=published,
                verification_log=digest_record(prefix + "verification.log"),
                publication_receipt=digest_record(prefix + "publication_receipt.json"))
        else:
            assert cfg["kind"] == "failed_prebuild_no_canonical_gate"
            assert build["exit_code"] == expected["build_exit_code"] != 0
            assert not (root / prefix / "verification.json").exists()
            assert not (root / prefix / "publication_receipt.json").exists()
            receipt.update(status="ACTUAL_PREBUILD_FAILURE_NO_CANONICAL_ACCEPTANCE",
                canonical_verification_report_present=False,
                official_replay_claimed=False, endpoint_acceptance_claimed=False)
        rounds.append(receipt)
    result = {"schema": "p196-read-only-completed-artifact-bindings-v2",
        "status": "READ_ONLY_EXTRACTED_MEMBER_AND_RECEIPT_BINDINGS_PASS",
        "target": name, "original_run": cfg,
        "reader_source_commit": os.environ.get("GITHUB_SHA"),
        "original_output_root": root.relative_to(retained).as_posix(),
        "final_publication_receipt_present": False, "main_publication_claimed": False,
        "rounds": rounds, "files": files, "retained_member_bytes": total,
        "all_original_files_retained_without_execution": True,
        "solver_calls_executed_by_recovery": 0, "Lean_runs_executed_by_recovery": 0,
        "original_bundle_commands_executed": 0, "replay_cache_entries_written": 0,
        "compressed_archive_digest_is_metadata_pin": True,
        "compressed_archive_bytes_independently_hashed_by_this_script": False,
        "P196_resolved": False}
    payload = json.dumps(result, indent=2, sort_keys=True) + "\n"
    (out / (name + "_extraction.json")).write_text(payload)
    print("P196_EVIDENCE_JSON " + json.dumps(result, separators=(",",":")), flush=True)
    print(json.dumps({"extraction_file": name + "_extraction.json",
        "bytes": len(payload.encode()), "sha256": sha(payload.encode())}), flush=True)
except Exception as exc:
    failure = {"status":"READ_ONLY_VALIDATION_FAILED_EVIDENCE_PRESERVED",
        "target": name, "error_type":type(exc).__name__, "error":str(exc),
        "traceback":traceback.format_exc(), "retained_files": files,
        "retained_member_bytes":total, "Lean_runs":0, "solver_calls":0,
        "P196_resolved":False}
    dump(out / "validation_failure.json", failure)
    print(json.dumps(failure), flush=True)
    raise
