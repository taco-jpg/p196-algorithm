#!/usr/bin/env python3
"""Read completed, pinned Actions artifacts without executing their contents."""
import gzip, hashlib, json, os, pathlib, shutil, sys
HERE = pathlib.Path(__file__).resolve().parent
name = sys.argv[1]
download = pathlib.Path(sys.argv[2]).resolve()
out = pathlib.Path(sys.argv[3]).resolve()
assert os.environ.get("GITHUB_ACTIONS") == "true"
assert shutil.disk_usage(pathlib.Path.cwd()).free >= 64 * 1024 * 1024
cfg = json.loads((HERE / "targets.json").read_bytes())[name]
sha = lambda b: hashlib.sha256(b).hexdigest()
roots = [p.parent for p in download.rglob("publication_receipt.json")
    if list(p.parent.glob("round_*"))]
assert len(roots) == 1
root = roots[0]
def read(relative):
    p = root / relative
    assert p.resolve().is_relative_to(root.resolve()) and not p.is_symlink()
    return p.read_bytes()
def obj(relative):
    return json.loads(read(relative))
intake_raw = pathlib.Path(cfg["intake_path"]).read_bytes()
assert sha(intake_raw) == cfg["intake_sha256"]
intake = json.loads(intake_raw)
own = {p[5:-5].replace("/", "."): h for p,h in intake["source_modules"].items()}
for p,h in intake["source_modules"].items():
    assert sha(pathlib.Path(p).read_bytes()) == h
projects = {}
for row in intake["payload"]:
    if row["path"].startswith("lean/registry.d/"):
        raw = pathlib.Path(row["path"]).read_bytes()
        assert sha(raw) == row["sha256"] and len(raw) == row["bytes"]
        projects.update(json.loads(raw))
publication = obj("publication_receipt.json")
assert publication["status"] == "PUSH_SUCCEEDED_READBACK_MATCH"
assert publication["force"] is False
assert publication["commit"] == publication["readback"] == cfg["accepted_commit"]
assert publication["report_sha256"] == cfg["report_sha256"]
rounds = []
for directory in sorted(root.glob("round_*")):
    prefix = directory.name + "/"
    report_raw = read(prefix + "verification.json")
    report = json.loads(report_raw)
    source = obj(prefix + "source_receipt.json")
    build = obj(prefix + "full_build_receipt.json")
    bundle = obj(prefix + "bundle_receipt.json")
    published = obj(prefix + "publication_receipt.json")
    assert report["status"] == "passed" and report["errors"] == []
    assert report["source_commit"] == source["commit"] == build["source_commit"] == bundle["head"] == published["commit"]
    assert source["bootstrap"] == cfg["bootstrap"]
    assert report["base"] == source["base"] == bundle["prerequisite"] == "0917dc08877b51075682104beba7dcd12ceeb643"
    assert report["verification_script_sha256"] == "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
    assert report["verification_support_sha256"]["lean_source.py"] == "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
    assert all(report["phases"][p]["status"] == "passed" for p in ("rules","build","kernel_replay","axioms"))
    assert report["phases"]["kernel_replay"]["incomplete_count"] == 0
    assert build["exit_code"] == 0
    assert sha(read(prefix + "full_build.log")) == build["log_sha256"]
    assert len(read(prefix + "full_build.log")) == build["log_bytes"]
    assert sha(read(prefix + "checked_source.bundle")) == bundle["sha256"]
    assert len(read(prefix + "checked_source.bundle")) == bundle["bytes"]
    for module,digest in own.items():
        assert report["source_modules_sha256"][module] == digest
        assert module in report["phases"]["kernel_replay"]["accepted_module_keys"]
    audits = {}
    for key,project in projects.items():
        audit = report["endpoint_audits"][key]
        assert set(audit["requested"]) == set(project["endpoints"]) == set(audit["observed_axioms"])
        assert all(set(a).issubset({"propext","Classical.choice","Quot.sound"}) for a in audit["observed_axioms"].values())
        audits[key] = audit
    if source["commit"] == cfg["accepted_commit"]:
        assert sha(report_raw) == cfg["report_sha256"]
        assert published == publication
    else:
        assert published["status"] == "NOT_PUSHED_MAIN_ADVANCED"
    rounds.append({"round": directory.name, "source": source, "build": build, "bundle": bundle,
        "report_sha256": sha(report_raw), "source_tree_sha256": report["source_tree_sha256"],
        "phases": report["phases"], "own_source_hashes": own, "own_endpoint_audits": audits,
        "publication": published})
assert any(r["source"]["commit"] == cfg["accepted_commit"] for r in rounds)
files = []
for p in sorted(root.rglob("*")):
    assert not p.is_symlink()
    if p.is_file():
        raw = p.read_bytes()
        files.append({"path": p.relative_to(root).as_posix(), "bytes": len(raw), "sha256": sha(raw)})
result = {"status": "READ_ONLY_EXTRACTED_MEMBER_AND_RECEIPT_BINDINGS_PASS",
    "target": name, "original_run": cfg, "publication": publication, "rounds": rounds,
    "files": files, "solver_calls_executed_by_recovery": 0, "Lean_runs_executed_by_recovery": 0,
    "compressed_archive_digest_is_metadata_pin": True,
    "compressed_archive_bytes_independently_hashed_by_this_script": False,
    "P196_resolved": False}
if name == "right24":
    retained = {}
    for relative in ["data_validation.json","native_invocation.json","native_data_validation_receipt.json",
        "native_venv_receipt.json","native_dependency_install_receipt.json","native_query_receipt.json",
        "native_invocation_complete.json","native_invocation_failure.json",
        "query/canonical_gate_binding.json","query/query_frozen.json","query/solver_call_intent.json",
        "query/solver_returned.json","query/native_result.json","query/actual_failure.json"]:
        if (root / relative).is_file():
            retained[relative] = obj(relative)
    for label in ("native_data_validation","native_venv","native_dependency_install","native_query"):
        receipt = retained[label + "_receipt.json"]
        assert receipt["actual_exit_code"] == 0 and receipt["wall_timeout"] is False
        assert sha(read(label + ".log")) == receipt["log_sha256"]
        assert len(read(label + ".log")) == receipt["log_bytes"]
    frozen = retained["query/query_frozen.json"]
    assert frozen["query_manifest_sha256"] == cfg["query_sha256"]
    assert frozen["period"] == 684 and frozen["free_width"] == 24 and frozen["cut"] == 2
    assert frozen["closure"] == [683,0] and frozen["extra_filters"] == []
    assert sha(read("query/query.smt2.gz")) == frozen["compressed_sha256"]
    digest = hashlib.sha256()
    count = 0
    with gzip.GzipFile(filename=str(root / "query/query.smt2.gz"), mode="rb") as f:
        while True:
            block = f.read(1048576)
            if not block:
                break
            count += len(block)
            assert count <= 536870912
            digest.update(block)
    assert count == frozen["query_bytes"] and digest.hexdigest() == frozen["query_sha256"]
    native = retained["query/native_result.json"]
    assert native["checks_called"] == 1 and native["status"] in ("sat","unsat","unknown")
    assert native["query_sha256"] == frozen["query_sha256"]
    assert native["Lean_exclusion"] is False and native["P196_resolved"] is False
    assert retained["query/solver_returned.json"]["answer"] == native["status"]
    assert retained["query/canonical_gate_binding.json"]["report_sha256"] == cfg["report_sha256"]
    controls = obj("query/encoding_controls.json")
    assert controls["status"] == "PASS" and controls["closed_solver_queries"] == 0
    assert controls["positive"] > 0 and controls["negative"] > 0
    assert controls["mutated_targets_rejected"] == controls["positive"]
    result["native_records"] = retained
    result["control_summary"] = {k:v for k,v in controls.items() if k != "cases"}
    result["native_query_log"] = read("native_query.log").decode()
    for relative in ("query/candidate_rows_unverified.json","query/candidate_rows.json"):
        if (root / relative).is_file():
            result[relative] = obj(relative)
out.mkdir(parents=True, exist_ok=False)
payload = json.dumps(result, indent=2, sort_keys=True) + "\n"
(out / (name + "_extraction.json")).write_text(payload)
print("P196_EVIDENCE_JSON " + json.dumps(result, separators=(",",":")), flush=True)
print(json.dumps({"extraction_file": name + "_extraction.json",
    "bytes": len(payload.encode()), "sha256": sha(payload.encode())}), flush=True)
