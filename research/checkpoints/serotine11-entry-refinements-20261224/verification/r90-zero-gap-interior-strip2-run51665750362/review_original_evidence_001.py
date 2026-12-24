#!/usr/bin/env python3
"""Read-only original-evidence intake. Never invokes Lean, Lake, or a checker."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, re, stat, time, zipfile

ROOT = Path(__file__).resolve().parent
CP = ROOT.parents[1]
ART = ROOT / "artifact"
MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerOutput"
SOURCE_COMMIT = "9d1b596ed53f8549e58026b1bf60f49b6aadd692"
EXPECTED_KEY = "7a4a548d3bb1f69007db92ea302ba430225e956aeb5c5e28f0ebe88fa0df36a9"
EXPECTED_SOURCE = "cfeace15e96b13861ee880a5c5b25312ac3d04aabfef75e1bd43d47d74c1e593"
EXPECTED_OBJECT = "f073168d19e77d0e5bf510722760d3bf08975847f2c282b2b4902ec5ed352894"
ENDPOINTS = [MODULE + "." + n for n in ("first_marker_output_strip", "long_zero_gap_has_first_high_output")]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
checks, errors = [], []
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
t0 = time.monotonic()

def read_json(p):
    return json.loads(p.read_bytes())

def binding(p):
    b = p.read_bytes()
    return {"path": str(p), "bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}

def ck(label, condition):
    value = bool(condition)
    checks.append({"check": label, "passed": value})
    if not value:
        errors.append(label)

def match(p, expected, label):
    b = binding(p)
    ck(label + ": bytes", b["bytes"] == expected["bytes"])
    ck(label + ": sha256", b["sha256"] == expected["sha256"])
    return b

run = read_json(ROOT / "original-run-metadata.json")
job = read_json(ROOT / "original-job-metadata.json")["jobs"]
artifacts = read_json(ROOT / "original-artifact-metadata.json")["artifacts"]
ck("run identity and source", run["id"] == 51665750362 and run["head_sha"] == SOURCE_COMMIT)
ck("run succeeded on first attempt", run["status"] == "completed" and run["conclusion"] == "success" and run["run_attempt"] == 1)
jobs = [j for j in job if j["id"] == 159705682257]
ck("one observed job", len(jobs) == 1)
j = jobs[0]
ck("job success", j["status"] == "completed" and j["conclusion"] == "success" and j["run_id"] == run["id"])
ck("all recorded job steps succeeded", all(s["status"] == "completed" and s["conclusion"] == "success" for s in j["steps"]))
ars = [a for a in artifacts if a["id"] == 17799733235]
ck("one observed artifact", len(ars) == 1)
a = ars[0]
ck("artifact identity", a["name"] == "serotine90-strip-evidence-51665750362-1" and not a["expired"])
ck("artifact source/run", a["workflow_run"]["head_sha"] == SOURCE_COMMIT and a["workflow_run"]["id"] == run["id"])
zb = match(ROOT / "original-ci-artifact.zip", {"bytes": 7578210, "sha256": "8b9f7b464bc756a5221c6a7d7e71b89b269f776577402b98f6daf671a9d0f955"}, "original ZIP")
ck("metadata ZIP identity", a["size_in_bytes"] == zb["bytes"] and a["digest"] == "sha256:" + zb["sha256"])
index = read_json(ART / "artifact-bindings.json")
ck("index identity", index["source_commit"] == SOURCE_COMMIT and index["run_id"] == str(run["id"]) and index["run_attempt"] == "1")
ck("index completeness", len(index["files"]) == 68 and index["missing"] == [])
with zipfile.ZipFile(ROOT / "original-ci-artifact.zip") as z:
    names = z.namelist()
    ck("69 distinct original members", len(names) == 69 and len(set(names)) == 69)
    ck("68 bindings plus their index", set(names) == set(index["files"]) | {"artifact-bindings.json"})
    for item in z.infolist():
        p = PurePosixPath(item.filename)
        ck("safe member " + item.filename, not p.is_absolute() and ".." not in p.parts and not stat.S_ISLNK(item.external_attr >> 16))
        ck("retained bytes " + item.filename, z.read(item) == (ART / item.filename).read_bytes())
    for name, rec in index["files"].items():
        match(ART / name, rec, "bound member " + name)

report = read_json(ART / "serotine90-strip-verification.json")
accept = read_json(ART / "serotine90-strip-acceptance.json")
printed_acceptances = []
for line in (ROOT / "original-job.log").read_text(encoding="utf-8-sig").splitlines():
    if '"status": "EXACT_NEW_MODULE_ACCEPTED"' in line:
        try:
            candidate = json.loads(line[line.index("{"):])
            if candidate.get("fresh_module") == MODULE:
                printed_acceptances.append(candidate)
        except (ValueError, json.JSONDecodeError):
            pass
ck("one actual postcheck in original job log", len(printed_acceptances) == 1)
with (ROOT / "acceptance-printed-in-original-job-log.json").open("x", encoding="utf-8") as f:
    json.dump(printed_acceptances[0], f, indent=2)
    f.write("\n")
marker_report = read_json(ART / "original/marker-verification.json")
old_report = read_json(ART / "original/92af-active-verification.json")
forward_report = read_json(ART / "original/forward-verification.json")
input_receipt = read_json(ART / "serotine90-strip-intake.json")
ledger = read_json(ART / "lean/.lake/kernel-replay-ok.json")
ck("canonical result", report["status"] == "passed" and report["errors"] == [] and report["source_commit"] == SOURCE_COMMIT)
ck("unchanged canonical script", report["verification_script_sha256"] == "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9" == binding(ART / "tools/verify.py")["sha256"])
ck("unchanged canonical support", report["verification_support_sha256"]["lean_source.py"] == "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764" == binding(ART / "tools/lean_source.py")["sha256"])
ck("exact toolchain", report["toolchain"] == (ART / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0")
ck("compiler identity", report["compiler_version"] == "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)")
ck("exact changed-mode base", report["mode"] == "changed" and report["base"] == "4f24b4ac5fdaca61c59c46bad7b9417c8087da54")
ck("exact selected module/project", report["requested_build_modules"] == [MODULE] and report["requested_audit_projects"] == ["Actual196ZeroGapMarkerOutput"])
for phase in ("rules", "build", "kernel_replay", "axioms"):
    ck("passed phase " + phase, report["phases"][phase]["status"] == "passed")
ck("one successful build", report["phases"]["build"]["selected_module_count"] == 1 and report["phases"]["build"]["returncode"] == 0)
kr = report["phases"]["kernel_replay"]
ck("one fresh replay", kr["module_count"] == kr["requested_replay_count"] == kr["batch_size"] == 1 and kr["accepted_unchanged_count"] == kr["incomplete_count"] == 0 and kr["errors"] == [])
ck("selected replay key", kr["accepted_module_keys"] == {MODULE: EXPECTED_KEY})
ck("two imported audit endpoints", report["phases"]["axioms"]["endpoint_entries_checked"] == 2 and report["phases"]["axioms"]["errors"] == [])
audit = report["endpoint_audits"]["Actual196ZeroGapMarkerOutput"]
ck("exact audited names", audit["requested"] == ENDPOINTS and set(audit["observed_axioms"]) == set(ENDPOINTS))
ck("exact standard axiom allowlist", set(report["allowed_axioms"]) == ALLOWED)
for endpoint in ENDPOINTS:
    ck("actual axiom list " + endpoint, set(audit["observed_axioms"][endpoint]) == ({"propext", "Quot.sound"} if endpoint.endswith("first_marker_output_strip") else ALLOWED))
registry = read_json(ART / "lean/registry.d/Actual196ZeroGapMarkerOutput.json")["Actual196ZeroGapMarkerOutput"]
ck("registry binding", registry["roots"] == registry["modules"] == [MODULE] and registry["endpoints"] == ENDPOINTS and registry["endpoint_modules"] == dict.fromkeys(ENDPOINTS, MODULE))

rel = MODULE.replace(".", "/")
src = ART / ("lean/" + rel + ".lean")
obj = ART / ("lean/.lake/build/lib/lean/" + rel + ".olean")
trace = ART / ("lean/.lake/build/lib/lean/" + rel + ".trace")
source_binding = match(src, {"bytes": 4674, "sha256": EXPECTED_SOURCE}, "selected source")
object_binding = match(obj, {"bytes": 725496, "sha256": EXPECTED_OBJECT}, "selected object")
trace_binding = binding(trace)
source_git_sha = hashlib.sha1(b"blob " + str(src.stat().st_size).encode() + bytes([0]) + src.read_bytes()).hexdigest()
ck("source Git blob identity", source_git_sha == "1bc7851ebd208b73d0c59f0039e6eaebaa3109b4")
ck("report source identity", report["source_modules_sha256"][MODULE] == EXPECTED_SOURCE)
ck("checkpoint source snapshot", src.read_bytes() == (ART / "research/checkpoints/serotine90-zero-gap-predecessor/strip/ZeroGapMarkerOutput.lean.txt").read_bytes())
recomputed_key = hashlib.sha256(report["toolchain"].encode() + obj.read_bytes() + trace.read_bytes()).hexdigest()
ck("SAME-object trace replay identity", recomputed_key == EXPECTED_KEY == ledger[MODULE])
ck("original postcheck identity", accept["source_commit"] == SOURCE_COMMIT and accept["fresh_module"] == MODULE and accept["status"] == "EXACT_NEW_MODULE_ACCEPTED" and accept["fresh_replay_key"] == recomputed_key)
ck("postcheck endpoints", accept["audited_endpoints"] == ENDPOINTS)
ck("postcheck original stdout", accept == read_json(ROOT / "acceptance-printed-in-original-job-log.json"))
source = src.read_text()
imports = re.findall(r"^import ([A-Za-z0-9_.]+)$", source, re.M)
expected_imports = ["P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker"]
ck("exact sole import", imports == expected_imports)
ck("public theorem inventory", re.findall(r"^theorem ([A-Za-z0-9_]+)", source, re.M) == [e.rsplit(".", 1)[1] for e in ENDPOINTS])
ck("source printed audits", re.findall(r"^#print axioms ([A-Za-z0-9_]+)$", source, re.M) == [e.rsplit(".", 1)[1] for e in ENDPOINTS])
definition = None
statements = {e: re.search(r"(?ms)^theorem " + re.escape(e.rsplit(".", 1)[1]) + r"\b.*?(?= := by)", source).group(0) for e in ENDPOINTS}

manifest_path = CP / "verification/short-bundle-005-manifest.json"
manifest_binding = match(manifest_path, {"bytes": manifest_path.stat().st_size, "sha256": "e2a91f6a7aa3630f08f9f23e25e6b17a85ad59821bc32ceb7d03ebbd944f94fe"}, "existing 005 dependency manifest")
manifest = read_json(manifest_path)
rows = {x["module"]: x for x in manifest["dependencies"]}
baseline_modules = set(rows)
marker_root = CP / "verification/r90-zero-gap-interior-marker2-run51664605023"
marker_intake_path = marker_root / "accepted-intake.json"
marker_intake_binding = match(marker_intake_path, {"bytes": 62773, "sha256": "607dbce8c483bb0a0208914addac5937d6848962cc5bc72dfe594ddcd668f779"}, "freshly retained Marker2 original intake")
marker_intake = read_json(marker_intake_path)
ck("Marker2 accepted intake status", marker_intake["status"] == "ACCEPTED_FROM_ORIGINAL_EVIDENCE" and marker_intake["errors"] == [])
marker_module = "P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker"
rows[marker_module] = {
    "source_sha256": marker_intake["source"]["sha256"], "source_bytes": marker_intake["source"]["bytes"],
    "object_sha256": marker_intake["object"]["sha256"], "object_bytes": marker_intake["object"]["bytes"],
    "imports": ["P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion", "P196.Foundations.IncomingCarry"],
    "acceptance_record_sha256": marker_intake_binding["sha256"]
}
for old_name, new_name in [
    ("serotine90-marker-verification.json", "original/marker-verification.json"),
    ("serotine90-marker-acceptance.json", "original/marker-acceptance.json"),
    ("artifact-bindings.json", "original/marker-artifact-bindings.json"),
    ("serotine90-marker-intake.json", "original/marker-intake.json"),
    ("lean/.lake/kernel-replay-ok.json", "original/marker-kernel-replay-ok.json")
]:
    ck("byte-identical original Marker2 receipt " + old_name, (marker_root / "artifact" / old_name).read_bytes() == (ART / new_name).read_bytes())
deps = {}
for module, rec in accept["dependency_identities_unchanged"].items():
    path = module.replace(".", "/")
    sp = ART / ("lean/" + path + ".lean")
    op = ART / ("lean/.lake/build/lib/lean/" + path + ".olean")
    tp = ART / ("lean/.lake/build/lib/lean/" + path + ".trace")
    sb, ob, tb = binding(sp), binding(op), binding(tp)
    key = hashlib.sha256(report["toolchain"].encode() + op.read_bytes() + tp.read_bytes()).hexdigest()
    row = rows[module]
    ck("dependency key " + module, key == rec["accepted_key"] == input_receipt["accepted_module_keys"][module])
    ck("dependency source " + module, sb["sha256"] == rec["source_sha256"] == report["source_modules_sha256"][module] == row["source_sha256"] and sb["bytes"] == row["source_bytes"])
    ck("dependency object " + module, ob["sha256"] == row["object_sha256"] and ob["bytes"] == row["object_bytes"])
    original = marker_report if module == marker_module else forward_report if module.endswith("ZeroGapCarryCompletion") else old_report
    ck("original accepted status " + module, original["status"] == "passed" and original["errors"] == [] and all(original["phases"][p]["status"] == "passed" for p in ("rules", "build", "kernel_replay", "axioms")))
    ck("original source/key " + module, original["source_modules_sha256"][module] == sb["sha256"] and original["phases"]["kernel_replay"]["accepted_module_keys"][module] == key)
    depimports = re.findall(r"^import ([A-Za-z0-9_.]+)$", sp.read_text(), re.M)
    ck("dependency imports " + module, depimports == row["imports"])
    deps[module] = {"source": sb, "object": ob, "trace": tb, "imports": depimports, "accepted_kernel_key": key, "original_acceptance_source_commit": original["source_commit"], "baseline_acceptance_record_sha256": row["acceptance_record_sha256"]}
ck("exact project closure", set(deps) == set(expected_imports) | {"P196.Foundations.LychrelDigitSums", "P196.Foundations.IncomingCarry", "P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion"})
ck("three baseline rows plus newly accepted Marker2", set(deps) - {marker_module} <= baseline_modules and marker_module not in baseline_modules)
ck("fresh target absent from baseline", MODULE not in rows)
ck("original full report identity", binding(ART / "original/92af-active-verification.json")["sha256"] == "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d")
ck("original Forward3 report identity", binding(ART / "original/forward-verification.json")["sha256"] == "adb3df529a0fb422c8f94605b6b394af841d9b818253e77408aa08fadaeb7612")
canonical_log = (ART / "serotine90-strip-verification.log").read_text()
job_log = (ROOT / "original-job.log").read_text(encoding="utf-8-sig")
for literal in ["Built " + MODULE, "[build] OK", "[kernel replay] 1 module(s); 0 unchanged since lean4checker last accepted them; 1 to re-check", "[kernel replay] 1/1 re-checked", "[axioms] 2 endpoints checked", "ALL CHECKS PASSED"]:
    ck("canonical log " + literal, literal in canonical_log and literal in job_log)
unexpected = [line for line in canonical_log.splitlines() if any(d in line for d in deps) and any(word in line for word in ("Built ", "Rebuilt ", "Compiling "))]
ck("no dependency build in retained canonical log", unexpected == accept["unexpected_dependency_build_log_lines"] == [])
for literal in [str(a["id"]), str(zb["bytes"]), zb["sha256"], EXPECTED_KEY]:
    ck("job upload/acceptance " + literal, literal in job_log)
ck("original restoration had no native calls", all(input_receipt[k] == 0 for k in ("compiler_invocations", "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results", "ledger_entries_synthesized", "source_overwrites")))
for group in ["protected_checkout_files", "installed_original_files"]:
    for name, rec in input_receipt[group].items():
        original_path = ART / ("original/marker-kernel-replay-ok.json" if name == "lean/.lake/kernel-replay-ok.json" else name)
        match(original_path, rec, "original restoration " + name)
candidate_inputs = read_json(ART / "research/checkpoints/serotine90-zero-gap-predecessor/strip/candidate-inputs.json")
ck("original source Git pin", candidate_inputs["source_git_blob"] == source_git_sha)
ck("original module/import/endpoints pins", candidate_inputs["source_module"] == MODULE and candidate_inputs["imports"] == imports and candidate_inputs["endpoints"] == ENDPOINTS)
ck("original dependency key pins", candidate_inputs["accepted_dependencies"] == {k: v["accepted_kernel_key"] for k, v in deps.items()})
ck("report chronology", report["started_at_utc"] <= report["updated_at_utc"])
api = {"module": MODULE, "definition": definition, "theorem_statements": statements, "scope": "Generic SAME complete admissible source; no actual196 occurrence, branch exclusion, or conjecture resolution."}
accepted = {
    "schema": "research11-original-strip2-accepted-intake-v1",
    "status": "ACCEPTED_FROM_ORIGINAL_EVIDENCE" if not errors else "FAILED_READ_ONLY_INTAKE",
    "reviewer": "root11/long_nongrowth_entry",
    "started_at_utc": started,
    "finished_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "read_only_elapsed_seconds": time.monotonic() - t0,
    "actual_source_commit": SOURCE_COMMIT,
    "actual_run_id": run["id"], "actual_job_id": j["id"], "actual_artifact_id": a["id"],
    "archive": zb, "original_members": 69, "bound_members": 68,
    "source": source_binding, "source_git_blob_sha": source_git_sha,
    "object": object_binding, "trace": trace_binding,
    "accepted_kernel_key": recomputed_key,
    "canonical_report": binding(ART / "serotine90-strip-verification.json"),
    "original_postcheck": binding(ART / "serotine90-strip-acceptance.json"),
    "canonical_log": binding(ART / "serotine90-strip-verification.log"),
    "original_job_log": binding(ROOT / "original-job.log"),
    "toolchain": report["toolchain"], "compiler_version": report["compiler_version"],
    "genuine_original_phases": report["phases"], "imported_endpoint_audits": audit,
    "complete_project_dependency_closure": deps, "existing_manifest": manifest_binding,
    "additional_baseline_modules_needed": [marker_module, MODULE], "marker2_original_intake": marker_intake_binding,
    "theorem_api": api,
    "historical_input_restoration": {k: input_receipt[k] for k in ("status", "compiler_invocations", "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results", "ledger_entries_synthesized", "source_overwrites")},
    "evidence_limits": [
        "No Lean, Lake, or kernel replay was run during this intake.",
        "Canonical original verification retained a bounded build-output tail; the original job log is separately retained.",
        "Imported audit temporary source and raw process stdout were not separate artifact members; the unchanged canonical verifier and its actual structured report bind the two imported endpoint audits.",
        "Strip2 original input restoration records zero compiler, Lake, and kernel-replay calls; its retained Marker2 donor intake separately records the earlier one support build. No earlier compilation is erased.",
        "Original decoded job log and archive bytes were retained exactly; a serializer-added newline on run metadata was removed before this intake."
    ],
    "native_processes_started_by_this_intake": 0,
    "checks": checks, "check_count": len(checks), "errors": errors
}
for name, data in [("accepted-intake.json", accepted), ("theorem-api.json", api)]:
    with (ROOT / name).open("x", encoding="utf-8") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
        f.write("\n")
print(json.dumps({"status": accepted["status"], "check_count": len(checks), "errors": errors, "accepted_intake": binding(ROOT / "accepted-intake.json"), "theorem_api": binding(ROOT / "theorem-api.json")}, indent=2))
raise SystemExit(1 if errors else 0)
