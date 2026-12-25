from pathlib import Path
import hashlib, json, re

HERE = Path(__file__).resolve().parent
PACKAGE = Path("/tmp/p196_fixed_cut_chain_original_custody_51819971414/publication")
E = json.loads((HERE / "expected.json").read_bytes())
checks = []
def ck(name, value):
    checks.append({"check": name, "pass": bool(value)})
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
def raw(path):
    p = PACKAGE / path
    if not p.resolve().is_relative_to(PACKAGE.resolve()):
        raise ValueError("Outside original custody: " + str(path))
    return p.read_bytes()
def data(path):
    return json.loads(raw(path))
def audit(raw_text):
    found = re.findall(r"^'([^']+)' (does not depend on any axioms|depends on axioms: \[([\s\S]*?)\])", raw_text, re.M)
    return [{"endpoint": name, "axioms": [] if not values else [x.strip() for x in values.split(",")]} for name, _, values in found]
def descriptor(row, label):
    b = raw(row["path"])
    ck(label + "_raw_identity", len(b) == row["bytes"] and sha(b) == row["sha256"] and git_blob(b) == row["git_blob"])
    return b

v = data("verification.json")
ck("raw_primary", sha(raw("verification.json")) == E["primary_sha256"])
ck("original_run", (v["official_execution_commit"], v["official_execution_run"], v["official_execution_job"], v["official_execution_attempt"]) == (E["source_commit"], E["run"], E["job"], E["attempt"]))
ck("three_eleven_pass", v["status"] == "PASS" and v["module_count"] == 3 and v["strict_compiles"] == 3 and v["fresh_kernel_replays"] == 3 and v["fresh_endpoint_audits"] == 11 and v["incomplete_modules"] == 0)
ck("root_acceptance_not_fabricated", v["independent_original_result_acceptance"] is None and v["independent_original_result_acceptance_status"] == "PENDING_ROOT_REVIEW" and v["runtime_generated_bindings_are_independent_reviews"] is False)
ck("original_base81", len(E["base_pins"]) == 81 and v["accepted_module_pins"] == E["base_pins"])
ck("known_batch_plan_review", v["plan_sha256"] == E["batch_plan_sha256"] and v["independent_execution_review_sha256"] == E["batch_review_sha256"])
ck("original_no_old_proofs", all(v[k] == 0 for k in ["accepted_dependency_compiles", "accepted_dependency_replays", "source_recompiles_during_official_gate", "assembly_compiler_calls", "assembly_checker_calls", "assembly_controls", "native_queries", "solver_calls"]))
ck("original_log_and_archive_boundary", v["original_job_log_failed_zero_byte_reads"] == 2 and v["original_job_log_successful_reads"] == 0 and v["stdout_decoder_calls"] == 0 and v["present_original_roles"] == 56 and v["selected_original_roles"] == 58)
for role in ["original_batch_certificate", "original_evidence_validation"]:
    descriptor(v[role], role)
certificate = data(v["original_batch_certificate"]["path"])
validation = data(v["original_evidence_validation"]["path"])
base = dict(E["base_pins"])
results = []
for index, (m, spec) in enumerate(zip(v["modules"], E["stages"])):
    name, module = spec["name"], spec["module"]
    label = str(index) + "_" + name
    prefix = "evidence/" + name + "/"
    c = data(prefix + "compile_receipt.json")
    o = data(prefix + "official/receipt.json")
    i = data(prefix + "invocation.json")
    p = data(prefix + "actual_plan.json")
    s = data(prefix + "stage_verified.json")
    expected_eps = [spec["namespace"] + "." + ep for ep in spec["endpoints"]]
    ck(label + "_exact_source_scope", m["module"] == module and m["source_sha256"] == spec["source_sha256"] and m["source_bytes"] == spec["source_bytes"] and m["endpoints"] == expected_eps)
    for n, row in enumerate(m["files"]):
        descriptor(row, label + "_original_file_" + str(n))
    ob = descriptor(m["object_transport"], label + "_object")
    ck(label + "_source_snapshot", any(x["sha256"] == spec["source_sha256"] and x["bytes"] == spec["source_bytes"] and x["path"].startswith("sources/") for x in m["files"]))
    ck(label + "_strict_result", c["status"] == "COMPILER_SUCCESS" and c["returncode"] == 0 and c["module"] == module and c["source_sha256"] == spec["source_sha256"])
    ck(label + "_same_original_object", sha(ob) == m["object_sha256"] == c["object_sha256"] == s["object_sha256"] and len(ob) == m["object_bytes"] == c["object_bytes"] == s["object_bytes"])
    ck(label + "_strict_receipt_digest", sha(raw(prefix + "compile_receipt.json")) == m["compile_receipt_sha256"] == s["compile_receipt_sha256"])
    ck(label + "_strict_resource_limits", c["timeout_seconds"] == 60 and c["virtual_memory_limit_bytes"] == 8589934592 and c["command"][1:4] == ["-j1", "-s262144", "-DwarningAsError=true"] and c["command"][-1].endswith("/" + module.replace(".", "/") + ".lean"))
    ck(label + "_strict_protection_unchanged", c["protected_inputs_before"] == c["protected_inputs_after"] == s["compile_protected_inputs"] and len(c["protected_inputs_before"]) == E["compile_map_counts"][index] and c["protected_inputs_unchanged"] is True)
    ck(label + "_all_original1339_inputs_retained", len(E["base_protected"]) == 1339 and all(c["protected_inputs_before"].get(x["path"]) == x["sha256"] for x in E["base_protected"]))
    ck(label + "_original_tools", c["compiler_sha256"] == o["compiler_sha256"] == p["compiler_sha256"] == E["compiler_sha256"] and o["checker_sha256"] == p["checker_sha256"] == E["checker_sha256"] and i["helper_sha256"] == E["helper_sha256"])
    expected_closure = dict(base)
    expected_closure[module] = {"source": spec["source_sha256"], "object": m["object_sha256"]}
    ck(label + "_exact_closure", len(expected_closure) == 82 + index and o["before"] == o["after"] == i["expected_closure"] == s["closure"] == v["closures"][name] == expected_closure)
    ck(label + "_accepted_imports_previous_same_objects", p["accepted_module_pins"] == base and len(base) == 81 + index and all(c["protected_inputs_before"].get(E["original_root"] + "/anchored_successor_normalization/native/lean/" + key.replace(".", "/") + ".olean") == pair["object"] for key, pair in base.items()))
    plan_map = {key: val["sha256"] for key, val in p["files"].items()}
    expected_map = dict(plan_map)
    for key, pair in base.items():
        absolute = E["original_root"] + "/anchored_successor_normalization/native/lean/" + key.replace(".", "/")
        expected_map[absolute + ".lean"] = pair["source"]
        expected_map[absolute + ".olean"] = pair["object"]
    ck(label + "_exact_official_protection", i["protected_before"] == i["protected_after"] == expected_map and len(expected_map) == E["official_map_counts"][index])
    ck(label + "_plan_original_binding", p["batch_plan_sha256"] == s["batch_plan_sha256"] == E["batch_plan_sha256"] and p["batch_review_sha256"] == s["batch_review_sha256"] == E["batch_review_sha256"] and p["binding_guard_sha256"] == E["binding_guard_sha256"] and p["future_stage_object_pins"] is None)
    ck(label + "_plan_receipt_identifiers", sha(raw(prefix + "actual_plan.json")) == m["plan_sha256"] == i["plan_sha256"] and sha(raw(prefix + "official/receipt.json")) == m["official_receipt_sha256"] == i["official_receipt_sha256"] == s["official_receipt_sha256"] and sha(raw(prefix + "invocation.json")) == m["invocation_receipt_sha256"] == s["invocation_sha256"])
    ck(label + "_official_success_limits", o["status"] == i["status"] == "PASS" and o["address_space_limit_bytes"] == 8589934592 and o["timeout_per_step"] == 1200 and o["source_recompile"] is False and i["source_recompile"] is False)
    ck(label + "_single_original_execution", s["compile_helper_invocations"] == s["official_helper_invocations"] == i["official_replays"] == 1 and s["fresh_endpoint_audits"] == i["fresh_endpoint_audits"] == spec["endpoint_count"] and s["old_import_compiles"] == s["old_import_replays"] == i["accepted_import_replays"] == 0 and s["independent_acceptance"] == "PENDING_EXTERNAL_ORIGINAL_EVIDENCE_REVIEW")
    steps = o["steps"]
    ck(label + "_two_exact_successful_steps", len(steps) == 2 and [x["stage"] for x in steps] == ["official_kernel_replay", "imported_axiom_audit"] and all(x["returncode"] == 0 and 0 <= x["seconds"] <= 1200 for x in steps))
    ck(label + "_same_module_checker_command", steps[0]["command"] == [E["original_root"] + "/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker", "--verbose", module])
    log = raw(prefix + "official/imported_axiom_audit.log")
    compiler_log = raw(prefix + "compiler.log")
    replay = raw(prefix + "official/official_kernel_replay.log")
    printed = audit(log.decode("utf-8"))
    ck(label + "_ordered_original_audits", [x["endpoint"] for x in printed] == expected_eps and all(len(x["axioms"]) == len(set(x["axioms"])) and set(x["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"} for x in printed) and audit(compiler_log.decode("utf-8")) == printed and {x["endpoint"]:x["axioms"] for x in printed} == m["ordered_axiom_audit"] == i["ordered_axiom_audit"] == s["ordered_axiom_audit"])
    ck(label + "_original_log_digests", sha(log) == steps[1]["log_sha256"] and sha(replay) == steps[0]["log_sha256"] and sha(compiler_log) == c["compiler_log_sha256"])
    query = raw(prefix + "official/AxiomAudit.lean.txt").decode("utf-8")
    ck(label + "_fresh_import_query", re.findall(r"^import (.+)$", query, re.M) == [module] and re.findall(r"^#print axioms (.+)$", query, re.M) == expected_eps)
    normalized = {key if key.startswith("/") else E["original_root"] + "/" + key: val for key, val in plan_map.items()}
    ck(label + "_normalized_protection_count", len(normalized) == m["official_normalized_protection_count"])
    base[module] = expected_closure[module]
    results.append({"module": module, "source_sha256": m["source_sha256"], "object_sha256": m["object_sha256"], "object_bytes": m["object_bytes"], "object_git_blob": m["object_transport"]["git_blob"], "compile_receipt_sha256": m["compile_receipt_sha256"], "official_receipt_sha256": m["official_receipt_sha256"], "invocation_receipt_sha256": m["invocation_receipt_sha256"], "endpoints": expected_eps, "closure": len(base), "compile_protections": len(c["protected_inputs_before"]), "official_protections": len(expected_map), "normalized_protections": len(normalized), "compile_seconds": c["wall_seconds"], "replay_seconds": steps[0]["seconds"], "audit_seconds": steps[1]["seconds"]})
ck("final84_exact", len(base) == 84 and v["logical_module_count"] == 84)
ck("all_final_normalized_protection", v["protected_inputs"] == normalized and v["protected_file_count"] == len(normalized) == 1503)
ck("original_scope_retained", v["original_dfa_lower_bound"] == 21 and v["full_saved_native22_refutation"] is False and v["P196"] == "UNRESOLVED")
result = {"schema":"p196-fixed-cut-chain-root-original-evidence-checks-v1", "status":"PASS" if all(x["pass"] for x in checks) else "FAIL", "check_count":len(checks), "checks":checks, "modules":results, "primary_sha256":E["primary_sha256"], "final_closure":base, "original_certificate_status":certificate.get("status"), "peer_validation_status":validation.get("status"), "root_compiler_calls":0,"root_checker_calls":0,"root_archive_reads":0,"root_original_log_requests":0,"P196":"UNRESOLVED"}
(HERE / "root_checks.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print(json.dumps({"status":result["status"],"checks":len(checks),"failed":[x["check"] for x in checks if not x["pass"]],"module_count":len(results)}))
raise SystemExit(0 if result["status"] == "PASS" else 1)
