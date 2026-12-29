#!/usr/bin/env python3
"""One same-object kernel check and one fresh ordered-endpoint query after strict new compilation."""
import argparse, contextlib, hashlib, importlib.util, json, os, pathlib, re, sys
sys.dont_write_bytecode = True
ROOT = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile")
OUT = pathlib.Path("/home/runner/work/_temp/p196-original196-recurrent-product-continuation-conflict-0001-first-compile-output")
B = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile/project/lean")
T = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile/toolchain/lean-4.19.0-linux")
C = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile/toolchain/p196-checker-4265/bin/lean4checker")
MODULE = "P196.FoldedDFAMonitor.Original196RecurrentProductContinuationConflict0001"
NAME = "Original196RecurrentProductContinuationConflict0001"
REQUIREMENTS_SHA = "3aca9227c43dcc2466effbf101ca7a5969fd7461d7e7fa463df5ab8f300d989c"
INVENTORY_SHA = "88f411671cf2aefceb1baa4032e1b9d0c07df31f9b1c0cb018fd0ae93d6de272"
ENDPOINT_SHA = "1ac1a7f92fd63f7f3963ff6e77f9f903618ccb2b639ba3e9e057291c8724c98c"
HELPER_SHA = "64e31e6e9fe0069b4edfdf57f7d98c3c6c304dfe120eaf6bfe6b3c5c53d4aed7"
GATE_HELPER_SHA = "bdabae5371d6a48e90e11c63a13695c72becde5d20b34e6d8a972afbb58067cf"
COMPILE_HELPER_SHA = "1936aa51f79c736791627b0303e58f52a4af5f7bdc6b6daa37bc805220808576"
SOURCE_SHA = "eaf7bd00c7505f1cb13acd3a975e217bc766823a0ea60f5c0d1391d5d645abd7"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def pin(path):
    return {"bytes": path.stat().st_size, "sha256": sha(path)}

def checked(path, expected):
    need(path.is_file() and not path.is_symlink(), "Exact regular stage input")
    need(pin(path) == {"bytes": expected["bytes"], "sha256": expected["sha256"]},
         "Whole pinned stage input")
    return path

def read(path, digest):
    need(path.is_file() and not path.is_symlink() and sha(path) == digest, "Frozen stage metadata")
    return json.loads(path.read_bytes())

def write(path, value, exclusive=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    if exclusive:
        with path.open("x") as stream:
            json.dump(value, stream, indent=2); stream.write("\n")
            stream.flush(); os.fsync(stream.fileno())
    else:
        tmp = path.with_name(path.name + ".tmp")
        with tmp.open("w") as stream:
            json.dump(value, stream, indent=2); stream.write("\n")
            stream.flush(); os.fsync(stream.fileno())
        os.replace(tmp, path)

def _audit(raw, endpoints):
    observed = {}
    order = []
    text = raw.decode("utf-8")
    position = 0
    pattern = re.compile(
        r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while position < len(text):
        match = pattern.match(text, position)
        need(match is not None, "Unexpected fresh axiom-audit output")
        name, values = match.groups()
        need(name not in observed, "Duplicate axiom-audit endpoint")
        axioms = [] if values is None else [v.strip() for v in values.split(",") if v.strip()]
        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
             "Unapproved or duplicate axiom")
        observed[name] = axioms
        order.append(name)
        position = match.end()
    need(order == endpoints, "Fresh axiom audit does not cover the exact ordered endpoints")
    return observed

def snapshot(package, plan, requirements, source, object_pin):
    protected = {}
    for row in requirements["destinations"]:
        path = pathlib.Path(row["path"])
        need(path.is_absolute() and path.is_relative_to(ROOT) and ".." not in path.parts, "Owned input path")
        checked(path, row)
        need(path.stat().st_mode & 0o222 == 0, "Prior input read-only")
        protected[str(path)] = pin(path)
    need(len(protected) == 52, "Exact52 restored inputs")
    checked(source, {"bytes": 17534, "sha256": SOURCE_SHA})
    obj = source.with_suffix(".olean"); checked(obj, object_pin)
    need(source.stat().st_mode & 0o222 == obj.stat().st_mode & 0o222 == 0,
         "New source and same new object read-only")
    protected[str(source)] = pin(source); protected[str(obj)] = pin(obj)
    expected_project = {str(pathlib.Path(p).relative_to(B)) for p in protected if pathlib.Path(p).is_relative_to(B)}
    actual_project = set()
    for p in B.rglob("*"):
        need(not p.is_symlink(), "No project resolver symlink")
        need(p.is_file() or p.is_dir(), "No special project resolver entry")
        need(p.stat().st_mode & 0o222 == 0, "Project resolver read-only")
        if p.is_file(): actual_project.add(str(p.relative_to(B)))
    need(actual_project == expected_project and len(actual_project) == 52,
         "Exact project source/object/trace/toolchain inventory")
    controls = dict(plan["frozen_controls"])
    runtime_path = OUT / "runtime_controls.json"
    runtime = json.loads(runtime_path.read_bytes())
    need(runtime["schema"] == "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.runtime_controls.v1",
         "Exact current runtime controls")
    for relative, value in runtime["controls"].items():
        need(relative not in controls or controls[relative] == value, "Consistent runtime control pins")
        controls[relative] = value
    for relative, expected in controls.items():
        path = package / relative
        need(path.resolve().is_relative_to(package) and ".." not in pathlib.PurePosixPath(relative).parts,
             "Owned frozen control path")
        checked(path, expected)
        need(path.stat().st_mode & 0o222 == 0, "Frozen package control read-only")
        protected["@package/" + relative] = pin(path)
    for relative in ("runtime_controls.json", "actual_context.json", "operation_claim.json"):
        path = OUT / relative
        need(path.is_file() and not path.is_symlink() and path.stat().st_mode & 0o222 == 0,
             "Frozen actual invocation binding")
        protected["@runtime/" + relative] = pin(path)
    return protected

def main():
    need(__debug__ and sys.flags.optimize == 0, "Assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", type=pathlib.Path, required=True)
    parser.add_argument("--plan-sha256", required=True)
    args = parser.parse_args(); package = args.package.resolve()
    plan = read(package / "plan.json", args.plan_sha256)
    need(plan["module"] == MODULE and plan["endpoint_count"] == 1 and
         plan["resources"]["same_object_kernel_seconds"] == 120 and
         plan["resources"]["fresh_axiom_audit_seconds"] == 60, "Frozen Sparse official scope")
    gp = package / "require_dependency_FULL.py"
    need(gp.is_file() and not gp.is_symlink() and sha(gp) == GATE_HELPER_SHA, "Frozen admission helper")
    spec = importlib.util.spec_from_file_location("sparse_gate_official", gp)
    gate = importlib.util.module_from_spec(spec); spec.loader.exec_module(gate)
    gate.verify(package, "before_kernel")
    requirements = read(package / "requirements.json", REQUIREMENTS_SHA)
    inventory = read(package / "import_inventory.json", INVENTORY_SHA)
    endpoint_plan = read(package / "endpoint_plan.json", ENDPOINT_SHA)
    names = [r["qualified_name"] for r in endpoint_plan["endpoints"]]
    need(names == plan["endpoints"] and len(names) == 1, "Exact ordered endpoints")
    need(len(inventory["modules"]) == 24 and inventory["required_dependency_modules"] == 24 and
         inventory["target_closure_modules"] == 25 and inventory["pending_full_dependency_modules"] == [], "Exact24 imported source/object pairs")
    source = B.joinpath(*MODULE.split(".")).with_suffix(".lean")
    stage = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile_staging") / NAME / "attempt_0001"
    rec_path = stage / "receipt.json"
    rec = json.loads(rec_path.read_bytes())
    need(rec["schema"] == "p196-owned-new-module-local-compile-v2" and
         rec["module"] == MODULE and rec["status"] == "COMPILER_SUCCESS" and rec["returncode"] == 0 and
         rec["source_sha256"] == SOURCE_SHA and rec["harness_sha256"] == COMPILE_HELPER_SHA and
         rec["old_import_build"] is False and rec["official_replay"] is False and
         rec["timeout_seconds"] == 120 and rec["virtual_memory_limit_bytes"] == 8589934592 and
         rec["protected_inputs_unchanged"] is True, "Genuine successful current new-source receipt")
    expected_before = {r["path"]: r["sha256"] for r in requirements["destinations"]}
    expected_before[str(source)] = SOURCE_SHA
    need(rec["protected_inputs_before"] == expected_before == rec["protected_inputs_after"] and
         len(expected_before) == 53, "Independent exact53 compiler-protection map")
    need(rec["LEAN_PATH"] == str(B) and rec["LEAN_SYSROOT"] == str(T), "Exact compiler import environment")
    obj_pin = {"bytes": rec["object_bytes"], "sha256": rec["object_sha256"]}
    need(type(obj_pin["bytes"]) is int and obj_pin["bytes"] >= 64, "Actual newly produced object size")
    staged_object = checked(stage / "module.olean", obj_pin)
    installed_object = checked(source.with_suffix(".olean"), obj_pin)
    need(staged_object.open("rb").read(5) == b"olean", "Serialized object header")
    need(sha(stage / "compiler.log") == rec["compiler_log_sha256"], "Complete actual compiler log identity")
    mirrors = json.loads((stage / "mirrors.json").read_bytes())
    need(mirrors["receipt_sha256"] == sha(rec_path) and
         mirrors["mirrors"]["installed_object"]["status"] == "MATCH" and
         mirrors["mirrors"]["attempt_object"]["status"] == "MATCH", "Exact successful object transfer")
    installed_object.chmod(0o444)
    for p in sorted(B.rglob("*"), key=lambda p: len(p.parts), reverse=True):
        need(not p.is_symlink(), "No project symlink before read-only freeze")
        p.chmod(p.stat().st_mode & 0o555)
    B.chmod(B.stat().st_mode & 0o555)
    loader = ROOT / "loader_empty"
    loader.mkdir(exist_ok=False); loader.chmod(0o555)
    helper_path = package / "official/replay_owned_module.py"
    need(sha(helper_path) == HELPER_SHA, "Frozen same-object helper")
    spec = importlib.util.spec_from_file_location("sparse_same_object_helper", helper_path)
    helper = importlib.util.module_from_spec(spec); spec.loader.exec_module(helper)
    helper.R = ROOT; helper.D = OUT / "official"; helper.B = B; helper.T = T; helper.C = C
    helper.NS = "P196.FoldedDFAMonitor."
    helper.TIMEOUTS = {"official_kernel_replay": 120, "imported_axiom_audit": 60}
    helper.TARGETS = {NAME: ("Original196RecurrentProductContinuationConflict0001",
                           [n.removeprefix("Agent104.DFASafety.Original196RecurrentProductContinuationConflict0001.") for n in names],
                           SOURCE_SHA, obj_pin["sha256"])}
    expected_closure = {m["module"]: {"source": m["source"]["sha256"], "object": m["object"]["sha256"]}
                        for m in inventory["modules"]}
    expected_closure[MODULE] = {"source": SOURCE_SHA, "object": obj_pin["sha256"]}
    need(len(expected_closure) == 25 and helper.closure(MODULE) == expected_closure,
         "Exact complete25 source/object closure before official entry")
    need(not (OUT / "official_invocation.json").exists() and not helper.D.exists(),
         "One fresh same-object helper invocation")
    before = snapshot(package, plan, requirements, source, obj_pin)
    actual = json.loads((OUT / "actual_context.json").read_bytes())
    invocation = {"schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.official_invocation.v1",
                  "status": "ENTERED_ONCE_NO_RETRY", "actual": actual,
                  "compile_receipt": pin(rec_path), "object": obj_pin,
                  "source_compilations": 0, "planned_kernel_calls": 1, "planned_fresh_audit_calls": 1}
    write(OUT / "official_invocation.json", invocation, exclusive=True)
    called = []
    def stage_guard(kind):
        expected = ["official_kernel_replay", "imported_axiom_audit"]
        need(len(called) < 2 and kind == expected[len(called)], "One ordered call per official stage")
        gate.verify(package, "before_kernel" if kind == expected[0] else "before_axiom_audit")
        need(snapshot(package, plan, requirements, source, obj_pin) == before, "Unchanged official protected inputs")
        need(helper.closure(MODULE) == expected_closure, "Unchanged complete import closure")
        called.append(kind)
        write(OUT / "official_stage_claims.json",
              {"schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.official_stage_claims.v1",
               "stages_entered": list(called), "retries": 0})
    helper.STAGE_GUARD = stage_guard
    old_argv = sys.argv[:]
    os.environ["LEAN_SYSROOT"] = str(T)
    try:
        sys.argv = [str(helper_path), NAME]
        with (OUT / "official_wrapper_stdout.log").open("w") as stream, contextlib.redirect_stdout(stream):
            helper.main()
    finally:
        sys.argv = old_argv
        for name in ("official_kernel_replay", "imported_axiom_audit"):
            p = helper.D / "transport_kernel_verification" / NAME / "attempt_0001" / (name + ".log")
            if p.is_file(): (OUT / (name + ".log")).write_bytes(p.read_bytes())
    helper_receipt = helper.D / "transport_kernel_verification" / NAME / "attempt_0001/receipt.json"
    report = json.loads(helper_receipt.read_bytes())
    write(OUT / "official_helper_receipt.json", report, exclusive=True)
    need(report["status"] == "PASS" and report["before"] == expected_closure == report["after"] and
         report["source_recompile"] is False and report["address_space_limit_bytes"] == 8589934592 and
         report["timeout_by_stage"] == helper.TIMEOUTS, "Genuine complete same-object official receipt")
    need(called == ["official_kernel_replay", "imported_axiom_audit"], "Exactly kernel1 and audit1")
    need([r["stage"] for r in report["steps"]] == called and all(r["returncode"] == 0 for r in report["steps"]),
         "Actual two successful subprocess receipts")
    for row in report["steps"]:
        need(sha(OUT / (row["stage"] + ".log")) == row["log_sha256"], "Whole official stage log identity")
    audit_rows = _audit((OUT / "imported_axiom_audit.log").read_bytes(), names)
    after = snapshot(package, plan, requirements, source, obj_pin)
    need(before == after and helper.closure(MODULE) == expected_closure, "Same exact object and context after both stages")
    result = {"schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.actual_official_evidence.v1",
              "status": "ACTUAL_STAGES_SUCCESS_INDEPENDENT_REVIEW_PENDING",
              "actual": actual, "module": MODULE, "source": {"bytes": 17534, "sha256": SOURCE_SHA},
              "object": obj_pin, "compile_receipt": pin(rec_path),
              "helper_receipt": pin(helper_receipt), "closure": expected_closure,
              "protected_before": before, "protected_after": after, "protected_unchanged": True,
              "ordered_axiom_rows": [{"endpoint": n, "axioms": audit_rows[n]} for n in names],
              "source_compilations_in_official_stage": 0, "kernel_calls": 1, "fresh_axiom_audit_calls": 1,
              "old_import_kernel_replays": 0, "Root_FULL": False, "P196": "UNRESOLVED"}
    write(OUT / "official_report.json", result, exclusive=True)
    print(json.dumps({"status": result["status"], "module": MODULE}))

if __name__ == "__main__":
    main()
