#!/usr/bin/env python3
"""Original-evidence intake only. No Lean, Lake, checker, or proof execution."""
from pathlib import Path, PurePosixPath
import datetime, hashlib, json, re, stat, time, zipfile
ROOT = Path(__file__).resolve().parent
CP = ROOT.parents[1]
ART = ROOT / "artifact"
COMMIT = "931e8cd0ed16957f8d75c3ca447caec9a4abc021"
PREFIX = "P196.Actual196NongrowthAdjacency."
MODULES = [PREFIX + "ZeroGapMarkerSecondGrowth", PREFIX + "ZeroGapMarkerLowExit"]
ENDPOINTS = [
    MODULES[0] + ".high_marker_output_strip",
    MODULES[0] + ".first_marker_two_step_output",
    MODULES[1] + ".low_marker_exit_iff"
]
PINS = {
    MODULES[0]: {
        "source_bytes": 7695,
        "source_sha256": "415c8d86fbf84cce949464c37cb4d472e2961ecc8c0f7807000790b54644d08d",
        "source_git_blob": "da26c656778f0fb9840d203bbe777bd7e12ba71f",
        "object_bytes": 1720384,
        "object_sha256": "7677f7228ff5d35d6b41bf1de565e40d711ea0aacd9fcdde9b87c1b1a471a9f6",
        "accepted_kernel_key": "c93b4379ebc40702d43fa9896a380d4fa07d013b37bd2ab778748592f81ef891",
        "imports": [PREFIX + "ZeroGapMarkerOutput"],
        "endpoints": ENDPOINTS[:2]
    },
    MODULES[1]: {
        "source_bytes": 1616,
        "source_sha256": "50a6843f7f08d2bba8807cfbccaef920b47fef5249ff9004784b3789c5753e61",
        "source_git_blob": "15278efdca92d513ac7415bfa05472513f1bdc28",
        "object_bytes": 182608,
        "object_sha256": "901d5f9fceb3a1212a7d44abfd70e6bc1c9dd61fa0f2055ac2cfc5d1a699f5c2",
        "accepted_kernel_key": "285ee0eec578893bc4644ed1d279c1f03c75d6d0f527144f8852387111b6e4ef",
        "imports": ["P196.Foundations.LychrelDigitSums"],
        "endpoints": ENDPOINTS[2:]
    }
}
checks, errors = [], []
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
t0 = time.monotonic()
def jread(p):
    return json.loads(p.read_bytes())
def bind(p):
    b = p.read_bytes()
    return {"path": str(p), "bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}
def ck(label, condition):
    passed = bool(condition)
    checks.append({"check": label, "passed": passed})
    if not passed:
        errors.append(label)
def match(p, expected, label):
    got = bind(p)
    ck(label + ": bytes", got["bytes"] == expected["bytes"])
    ck(label + ": sha256", got["sha256"] == expected["sha256"])
    return got
def gitblob(p):
    b = p.read_bytes()
    return hashlib.sha1(b"blob " + str(len(b)).encode() + bytes([0]) + b).hexdigest()
def replay_key(obj, trace):
    return hashlib.sha256(b"leanprover/lean4:v4.19.0" + obj.read_bytes() + trace.read_bytes()).hexdigest()
run = jread(ROOT / "original-run-metadata.json")
jobs = jread(ROOT / "original-job-metadata.json")["jobs"]
arts = jread(ROOT / "original-artifact-metadata.json")["artifacts"]
ck("run identity/source", run["id"] == 51667518395 and run["head_sha"] == COMMIT)
ck("successful first run attempt", run["status"] == "completed" and run["conclusion"] == "success" and run["run_attempt"] == 1)
selected_jobs = [j for j in jobs if j["id"] == 159711518199]
ck("one exact observed job", len(selected_jobs) == 1)
job = selected_jobs[0]
ck("job identity/result", job["run_id"] == run["id"] and job["status"] == "completed" and job["conclusion"] == "success")
ck("recorded job steps succeeded", all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"]))
selected_arts = [a for a in arts if a["id"] == 17801338631]
ck("one exact observed artifact", len(selected_arts) == 1)
artifact = selected_arts[0]
ck("artifact identity", artifact["name"] == "serotine90-second-growth-evidence-51667518395-1" and not artifact["expired"])
ck("artifact bound to source/run", artifact["workflow_run"]["head_sha"] == COMMIT and artifact["workflow_run"]["id"] == run["id"])
zip_binding = match(ROOT / "original-ci-artifact.zip", {"bytes": 8533094, "sha256": "9fe23c146e0c799b8ab9fd3ed8f1a72ef87ca8e91bf5f7b2c764114a4cd70c5b"}, "original ZIP")
ck("artifact metadata digest", artifact["size_in_bytes"] == zip_binding["bytes"] and artifact["digest"] == "sha256:" + zip_binding["sha256"])
index = jread(ART / "artifact-bindings.json")
ck("index source/run/attempt", index["source_commit"] == COMMIT and index["run_id"] == str(run["id"]) and index["run_attempt"] == "1")
ck("88 complete original bindings", len(index["files"]) == 88 and index["missing"] == [])
with zipfile.ZipFile(ROOT / "original-ci-artifact.zip") as z:
    names = z.namelist()
    ck("89 distinct original members", len(names) == 89 and len(set(names)) == 89)
    ck("exact archive membership", set(names) == set(index["files"]) | {"artifact-bindings.json"})
    for info in z.infolist():
        p = PurePosixPath(info.filename)
        ck("safe member " + info.filename, not p.is_absolute() and ".." not in p.parts and not stat.S_ISLNK(info.external_attr >> 16))
        ck("retained original member " + info.filename, z.read(info) == (ART / info.filename).read_bytes())
    for name, expected in index["files"].items():
        match(ART / name, expected, "original member binding " + name)
report = jread(ART / "serotine90-second-growth-verification.json")
acceptance = jread(ART / "serotine90-second-growth-acceptance.json")
restore = jread(ART / "serotine90-second-growth-intake.json")
candidate = jread(ART / "research/checkpoints/serotine90-zero-gap-predecessor/second-growth/candidate-inputs.json")
registry = jread(ART / "lean/registry.d/Actual196ZeroGapMarkerContinuation.json")["Actual196ZeroGapMarkerContinuation"]
ledger = jread(ART / "lean/.lake/kernel-replay-ok.json")
ck("canonical report success", report["status"] == "passed" and report["errors"] == [] and report["source_commit"] == COMMIT)
ck("unchanged canonical verifier", report["verification_script_sha256"] == bind(ART / "tools/verify.py")["sha256"] == "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9")
ck("unchanged canonical support", report["verification_support_sha256"]["lean_source.py"] == bind(ART / "tools/lean_source.py")["sha256"] == "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764")
ck("exact toolchain", report["toolchain"] == (ART / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0")
ck("exact compiler", report["compiler_version"] == "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)")
ck("exact changed-mode base", report["mode"] == "changed" and report["base"] == candidate["base_commit"] == "0bbc326dbd6d6626fb2cc6860cc15769d59597b8")
ck("exact two selected modules", report["requested_build_modules"] == sorted(MODULES))
ck("one exact combined audit project", report["requested_audit_projects"] == ["Actual196ZeroGapMarkerContinuation"])
for name in ("rules", "build", "kernel_replay", "axioms"):
    ck("passed original phase " + name, report["phases"][name]["status"] == "passed")
ck("two selected builds succeeded", report["phases"]["build"]["selected_module_count"] == 2 and report["phases"]["build"]["returncode"] == 0)
kr = report["phases"]["kernel_replay"]
ck("two fresh official replay selections", kr["module_count"] == kr["requested_replay_count"] == 2 and kr["accepted_unchanged_count"] == kr["incomplete_count"] == 0 and kr["batch_size"] == 1 and kr["errors"] == [])
ck("exact fresh replay keys", kr["accepted_module_keys"] == {m: PINS[m]["accepted_kernel_key"] for m in MODULES})
ck("three imported endpoint audits", report["phases"]["axioms"]["endpoint_entries_checked"] == 3 and report["phases"]["axioms"]["errors"] == [])
audit = report["endpoint_audits"]["Actual196ZeroGapMarkerContinuation"]
ck("exact audited endpoints", audit["requested"] == ENDPOINTS and set(audit["observed_axioms"]) == set(ENDPOINTS))
ck("standard global axiom allowlist", set(report["allowed_axioms"]) == {"propext", "Classical.choice", "Quot.sound"})
for endpoint in ENDPOINTS:
    ck("actual imported axiom list " + endpoint, set(audit["observed_axioms"][endpoint]) == {"propext", "Quot.sound"})
ck("registry target and endpoint inventory", registry["roots"] == registry["modules"] == MODULES and registry["endpoints"] == ENDPOINTS)
ck("postcheck identity", acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED" and acceptance["source_commit"] == COMMIT and acceptance["fresh_modules"] == MODULES)
ck("postcheck exact keys/audits", acceptance["fresh_replay_keys"] == kr["accepted_module_keys"] and acceptance["audited_endpoints"] == ENDPOINTS and acceptance["observed_axioms"] == audit["observed_axioms"])
ck("explicit stipulated-port scope", acceptance["scope_limit"] == "Scalar ports are stipulated; no actual product-path-to-port implication is certified here.")
targets, api_modules = [], {}
for module in MODULES:
    pins = PINS[module]
    item = next(x for x in candidate["targets"] if x["module"] == module)
    rel = module.replace(".", "/")
    source = ART / ("lean/" + rel + ".lean")
    obj = ART / ("lean/.lake/build/lib/lean/" + rel + ".olean")
    trace = ART / ("lean/.lake/build/lib/lean/" + rel + ".trace")
    sb = match(source, {"bytes": pins["source_bytes"], "sha256": pins["source_sha256"]}, "selected source " + module)
    ob = match(obj, {"bytes": pins["object_bytes"], "sha256": pins["object_sha256"]}, "selected object " + module)
    tb = bind(trace)
    key = replay_key(obj, trace)
    ck("selected source Git pin " + module, gitblob(source) == item["source_git_blob"] == pins["source_git_blob"])
    ck("selected source report pin " + module, report["source_modules_sha256"][module] == sb["sha256"])
    ck("original source snapshot " + module, source.read_bytes() == (ART / item["source_checkpoint_path"]).read_bytes())
    ck("SAME-object replay identity " + module, key == pins["accepted_kernel_key"] == ledger[module] == acceptance["fresh_replay_keys"][module])
    text = source.read_text()
    imports = re.findall(r"^import ([A-Za-z0-9_.]+)$", text, re.M)
    suffixes = re.findall(r"^theorem ([A-Za-z0-9_]+)", text, re.M)
    prints = re.findall(r"^#print axioms ([A-Za-z0-9_]+)$", text, re.M)
    ck("exact import list " + module, imports == item["imports"] == pins["imports"])
    ck("public declaration inventory " + module, [module + "." + n for n in suffixes] == pins["endpoints"] == item["endpoints"])
    ck("printed axiom inventory " + module, prints == suffixes)
    ck("registry endpoint-module mapping " + module, all(registry["endpoint_modules"][e] == module for e in pins["endpoints"]))
    statements = {e: re.search(r"(?ms)^theorem " + re.escape(e.rsplit(".", 1)[1]) + r"\b.*?(?= := by)", text).group(0) for e in pins["endpoints"]}
    definition = re.search(r"(?ms)^def LowMarkerExit.*?(?=\n\n)", text).group(0) if module.endswith("LowExit") else None
    api_modules[module] = {"imports": imports, "source": sb, "theorem_statements": statements, "definition": definition}
    targets.append({"module": module, "source": sb, "source_git_blob_sha": gitblob(source), "object": ob, "trace": tb, "imports": imports, "accepted_kernel_key": key, "endpoints": pins["endpoints"]})
strip_root = CP / "verification/r90-zero-gap-interior-strip2-run51665750362"
strip_intake_path = strip_root / "accepted-intake.json"
strip_intake_binding = match(strip_intake_path, {"bytes": 71734, "sha256": "97827e1ed84aac4246ee4b467ad072bffd742babcbbfb50883705b9075278fae"}, "already accepted Strip2 intake")
strip_intake = jread(strip_intake_path)
ck("prior intake accepted", strip_intake["status"] == "ACCEPTED_FROM_ORIGINAL_EVIDENCE" and strip_intake["errors"] == [])
prior = dict(strip_intake["complete_project_dependency_closure"])
strip_module = PREFIX + "ZeroGapMarkerOutput"
prior[strip_module] = {"source": strip_intake["source"], "object": strip_intake["object"], "trace": strip_intake["trace"], "imports": [PREFIX + "ZeroGapInteriorMarker"], "accepted_kernel_key": strip_intake["accepted_kernel_key"]}
ck("exact five old inputs", set(acceptance["dependency_identities_unchanged"]) == set(prior) and len(prior) == 5)
for old, new in [
    ("serotine90-strip-verification.json", "original/strip-verification.json"),
    ("serotine90-strip-acceptance.json", "original/strip-acceptance.json"),
    ("artifact-bindings.json", "original/strip-artifact-bindings.json"),
    ("serotine90-strip-intake.json", "original/strip-intake.json"),
    ("lean/.lake/kernel-replay-ok.json", "original/strip-kernel-replay-ok.json"),
    ("original/92af-active-verification.json", "original/92af-active-verification.json"),
    ("original/forward-verification.json", "original/forward-verification.json"),
    ("original/marker-verification.json", "original/marker-verification.json")
]:
    ck("original donor receipt unchanged " + old, (strip_root / "artifact" / old).read_bytes() == (ART / new).read_bytes())
dependencies = {}
for module, previous in prior.items():
    rel = module.replace(".", "/")
    sp = ART / ("lean/" + rel + ".lean")
    op = ART / ("lean/.lake/build/lib/lean/" + rel + ".olean")
    tp = ART / ("lean/.lake/build/lib/lean/" + rel + ".trace")
    sb = match(sp, previous["source"], "old source " + module)
    ob = match(op, previous["object"], "old object " + module)
    tb = match(tp, previous["trace"], "old trace " + module)
    key = replay_key(op, tp)
    current = acceptance["dependency_identities_unchanged"][module]
    ck("old source unchanged in current report " + module, report["source_modules_sha256"][module] == current["source_sha256"] == sb["sha256"])
    ck("old accepted replay key unchanged " + module, key == previous["accepted_kernel_key"] == current["accepted_key"] == restore["accepted_module_keys"][module] == candidate["accepted_dependencies"][module])
    ck("all eight old source/products unchanged " + module, current["unchanged_file_count"] == 8)
    imports = re.findall(r"^import ([A-Za-z0-9_.]+)$", sp.read_text(), re.M)
    ck("old import list unchanged " + module, imports == previous["imports"])
    authority = "original/92af-active-verification.json"
    if module.endswith("ZeroGapCarryCompletion"):
        authority = "original/forward-verification.json"
    elif module.endswith("ZeroGapInteriorMarker"):
        authority = "original/marker-verification.json"
    elif module.endswith("ZeroGapMarkerOutput"):
        authority = "original/strip-verification.json"
    original = jread(ART / authority)
    ck("original authority passed " + module, original["status"] == "passed" and original["errors"] == [] and all(original["phases"][p]["status"] == "passed" for p in ("rules", "build", "kernel_replay", "axioms")))
    ck("original authority source/key " + module, original["source_modules_sha256"][module] == sb["sha256"] and original["phases"]["kernel_replay"]["accepted_module_keys"][module] == key)
    dependencies[module] = {"source": sb, "object": ob, "trace": tb, "imports": imports, "accepted_kernel_key": key, "original_acceptance_report": bind(ART / authority), "original_acceptance_source_commit": original["source_commit"]}
ck("zero old native restoration calls", all(restore[k] == 0 for k in ("compiler_invocations", "lake_build_invocations", "kernel_replay_invocations", "ledger_entries_synthesized", "new_mathematical_results", "source_overwrites")))
for group in ("protected_checkout_files", "installed_original_files"):
    for name, rec in restore[group].items():
        path = ART / ("original/strip-kernel-replay-ok.json" if name == "lean/.lake/kernel-replay-ok.json" else name)
        match(path, rec, "original restoration binding " + name)
log = (ART / "serotine90-second-growth-verification.log").read_text()
job_log = (ROOT / "original-job.log").read_text(encoding="utf-8-sig")
for literal in ["[build] OK", "[kernel replay] 2 module(s); 0 unchanged since lean4checker last accepted them; 2 to re-check", "[kernel replay] 2/2 re-checked", "[axioms] 3 endpoints checked", "ALL CHECKS PASSED"]:
    ck("actual canonical/job log " + literal, literal in log and literal in job_log)
for module in MODULES:
    ck("actual new build line " + module, "Built " + module in log and "Built " + module in job_log)
unexpected = [line for line in log.splitlines() if any(m in line for m in prior) and any(word in line for word in ("Built ", "Rebuilt ", "Compiling "))]
ck("no old builds in retained canonical log", unexpected == acceptance["unexpected_dependency_build_log_lines"] == [])
for literal in [str(artifact["id"]), str(zip_binding["bytes"]), zip_binding["sha256"]]:
    ck("original upload log " + literal, literal in job_log)
parsed = []
for line in job_log.splitlines():
    if '"status": "EXACT_NEW_MODULES_ACCEPTED"' in line:
        try:
            value = json.loads(line[line.index("{"):])
            if value.get("fresh_modules") == MODULES:
                parsed.append(value)
        except (ValueError, json.JSONDecodeError):
            pass
ck("one exact original postcheck stdout", len(parsed) == 1 and parsed[0] == acceptance)
with (ROOT / "acceptance-printed-in-original-job-log.json").open("x", encoding="utf-8") as f:
    json.dump(parsed[0], f, indent=2)
    f.write("\n")
ck("report chronology", report["started_at_utc"] <= report["updated_at_utc"])
api = {
    "modules": api_modules,
    "high_marker_index_lower_bound": 5,
    "two_step_index_lower_bound": 5,
    "physical_scope": "SecondGrowth retains the SAME complete sources, successor functions, widths, and actual carries.",
    "low_exit_scope": acceptance["scope_limit"],
    "low_exit_actual_path_implication": "NOT_PROVED_BY_THIS_PACKAGE",
    "low_exit_hypotheses": "LowMarkerExit x includes x <= 8 and existential independently bounded a,b,c together with the displayed three scalar constraints. These are not asserted as actual carry values.",
    "four_entry_prefix_local_lookup": {"found": False, "extra_old_archive_downloads": 0, "exact_type_or_final_conjunct_claimed": False}
}
record = {
    "schema": "research11-original-second-growth2-low-exit1-accepted-intake-v1",
    "status": "ACCEPTED_FROM_ORIGINAL_EVIDENCE" if not errors else "FAILED_READ_ONLY_INTAKE",
    "reviewer": "root11/long_nongrowth_entry",
    "started_at_utc": started,
    "finished_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "read_only_elapsed_seconds": time.monotonic() - t0,
    "actual_source_commit": COMMIT,
    "actual_run_id": run["id"], "actual_job_id": job["id"], "actual_artifact_id": artifact["id"],
    "archive": zip_binding, "original_members": 89, "bound_members": 88,
    "accepted_targets": targets, "accepted_kernel_keys": kr["accepted_module_keys"],
    "canonical_report": bind(ART / "serotine90-second-growth-verification.json"),
    "original_postcheck": bind(ART / "serotine90-second-growth-acceptance.json"),
    "canonical_log": bind(ART / "serotine90-second-growth-verification.log"),
    "original_job_log": bind(ROOT / "original-job.log"),
    "toolchain": report["toolchain"], "compiler_version": report["compiler_version"],
    "genuine_original_phases": report["phases"], "imported_endpoint_audits": audit,
    "unchanged_old_project_inputs": dependencies,
    "prior_original_intake": strip_intake_binding,
    "original_restoration_counters": {k: restore[k] for k in ("compiler_invocations", "lake_build_invocations", "kernel_replay_invocations", "ledger_entries_synthesized", "new_mathematical_results", "source_overwrites")},
    "theorem_api": api,
    "scope_limit": acceptance["scope_limit"],
    "evidence_limits": [
        "No Lean, Lake, checker, mathematical experiment, or proof process was run during this intake.",
        "The original canonical verifier retains a bounded build-output tail; its structured report and the separately retained actual job log bind the original phases.",
        "Temporary imported-audit source and raw audit stdout were not separate artifact members. The unchanged canonical verifier and actual structured report bind all three imported endpoint audits.",
        "The five old source/object/trace sets retain their original accepted identities. Current input restoration records zero native calls, and the retained canonical log contains no old project-module build.",
        "LowExit remains a stipulated-port scalar theorem. No actual-path-to-port implication, actual196 occurrence, branch exclusion, or P196 verdict is inferred."
    ],
    "native_processes_started_by_this_intake": 0,
    "checks": checks, "check_count": len(checks), "errors": errors
}
for name, data in [("accepted-intake.json", record), ("theorem-api.json", api)]:
    with (ROOT / name).open("x", encoding="utf-8") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
        f.write("\n")
print(json.dumps({"status": record["status"], "check_count": len(checks), "errors": errors, "accepted_intake": bind(ROOT / "accepted-intake.json"), "theorem_api": bind(ROOT / "theorem-api.json")}, indent=2))
raise SystemExit(1 if errors else 0)
