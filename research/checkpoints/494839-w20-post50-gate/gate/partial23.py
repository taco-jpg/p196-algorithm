"""Restore twenty-one actual unreplayed objects from a failed build; never write a replay ledger."""
from __future__ import annotations
import importlib.util, json, math, os, runpy, sys
from pathlib import Path

STATUS = "UNACCEPTED_TWENTY_ONE_OBJECTS_RESTORED"
REPORT = "w20-partial23-intake.json"
LEDGER = ".lake/kernel-replay-ok.json"
REUSED = {"P196.W20ScalarT240.StationaryNineTail","P196.W20ScalarT240.Terminal48Back","P196.W20ScalarT240.Terminal48BackFinite","P196.W20ScalarT240.Terminal49OneBack","P196.W20ScalarT240.Terminal49OneBackFinite","P196.W20ScalarT240.Terminal53B13Back","P196.W20ScalarT240.Terminal53B13BackFinite","P196.W20ScalarT240.Terminal53B13FifthsFinite","P196.W20ScalarT240.Terminal53C13Back","P196.W20ScalarT240.Terminal53C13BackFinite","P196.W20ScalarT240.Terminal53C13Boundary","P196.W20ScalarT240.Terminal53C13BoundaryFinite","P196.W20ScalarT240.Terminal53C4Back","P196.W20ScalarT240.Terminal53C4BackFinite","P196.W20ScalarT240.Terminal53FourteenBack","P196.W20ScalarT240.Terminal53FourteenBackFinite","P196.W20ScalarT240.Terminal53SixFourthRefinement","P196.W20ScalarT240.Terminal53SixPredecessor","P196.W20ScalarT240.Terminal53TwelveBack","P196.W20ScalarT240.Terminal53TwelveBackFinite","P196.W20ScalarT240.WidthSix"}
INHERITED = {"P196.W20ScalarT240.StationaryNineTail","P196.W20ScalarT240.Terminal48Back","P196.W20ScalarT240.Terminal48BackFinite","P196.W20ScalarT240.Terminal49OneBack","P196.W20ScalarT240.Terminal49OneBackFinite","P196.W20ScalarT240.Terminal53B13Back","P196.W20ScalarT240.Terminal53B13BackFinite","P196.W20ScalarT240.Terminal53B13FifthsFinite","P196.W20ScalarT240.Terminal53C13Back","P196.W20ScalarT240.Terminal53C13BackFinite","P196.W20ScalarT240.Terminal53C13BoundaryFinite","P196.W20ScalarT240.Terminal53C4Back","P196.W20ScalarT240.Terminal53C4BackFinite","P196.W20ScalarT240.Terminal53FourteenBack","P196.W20ScalarT240.Terminal53FourteenBackFinite","P196.W20ScalarT240.Terminal53SixFourthRefinement","P196.W20ScalarT240.Terminal53SixPredecessor","P196.W20ScalarT240.Terminal53TwelveBack","P196.W20ScalarT240.Terminal53TwelveBackFinite","P196.W20ScalarT240.WidthSix"}
EARLIER_EIGHTEEN = {"P196.W20ScalarT240.StationaryNineTail","P196.W20ScalarT240.Terminal48Back","P196.W20ScalarT240.Terminal48BackFinite","P196.W20ScalarT240.Terminal49OneBack","P196.W20ScalarT240.Terminal49OneBackFinite","P196.W20ScalarT240.Terminal53B13BackFinite","P196.W20ScalarT240.Terminal53B13FifthsFinite","P196.W20ScalarT240.Terminal53C13Back","P196.W20ScalarT240.Terminal53C13BackFinite","P196.W20ScalarT240.Terminal53C13BoundaryFinite","P196.W20ScalarT240.Terminal53C4BackFinite","P196.W20ScalarT240.Terminal53FourteenBack","P196.W20ScalarT240.Terminal53FourteenBackFinite","P196.W20ScalarT240.Terminal53SixFourthRefinement","P196.W20ScalarT240.Terminal53SixPredecessor","P196.W20ScalarT240.Terminal53TwelveBack","P196.W20ScalarT240.Terminal53TwelveBackFinite","P196.W20ScalarT240.WidthSix"}
EARLIER_TEN = {"P196.W20ScalarT240.StationaryNineTail","P196.W20ScalarT240.Terminal48Back","P196.W20ScalarT240.Terminal48BackFinite","P196.W20ScalarT240.Terminal49OneBackFinite","P196.W20ScalarT240.Terminal53B13BackFinite","P196.W20ScalarT240.Terminal53C13BackFinite","P196.W20ScalarT240.Terminal53C13BoundaryFinite","P196.W20ScalarT240.Terminal53SixFourthRefinement","P196.W20ScalarT240.Terminal53SixPredecessor","P196.W20ScalarT240.WidthSix"}
EARLIEST = {"P196.W20ScalarT240.StationaryNineTail","P196.W20ScalarT240.Terminal53C13BoundaryFinite","P196.W20ScalarT240.WidthSix"}
ORIGINAL = "7d515326fae0df880bc220496e63ba612c537c77"

def need(condition, message):
    if not condition:
        raise AssertionError(message)

def outputs(module):
    stem = module.replace(".", "/")
    return {".lake/build/lib/lean/" + stem + suffix for suffix in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")} | {
            ".lake/build/ir/" + stem + suffix for suffix in (".c", ".c.hash")}

def cost(value):
    return type(value) in (int, float) and math.isfinite(value) and 0 <= value <= 1200

def runtime():
    root = Path(os.environ["GATE_ROOT"])
    foundation = runpy.run_path(str(root / "gate/foundation50.py"))
    cfg, root, gate, helper, safe, temp = foundation["runtime"]()
    raw = safe["read_regular"](Path.cwd(), str(root / "gate/partial23.py"))
    safe["check_pin"](raw, cfg["support_files"]["gate/partial23.py"], "partial23 helper")
    need(raw == gate["git_file"](os.environ["GITHUB_SHA"], root / "gate/partial23.py"),
         "Uncommitted partial helper")
    need(Path(__file__).resolve() == (Path.cwd() / root / "gate/partial23.py").resolve(),
         "Unexpected partial helper location")
    return cfg, root, gate, foundation, safe, temp

def authenticate(raw, pins, cfg, foundation, safe, temp):
    """Read and hash the original ZIP and all758 original members; install nothing."""
    need(pins["schema"] == "p196-post50-twenty-one-unreplayed-intake-v1"
         and pins["status"] == "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
         and pins["source_commit"] == ORIGINAL
         and (pins["run_id"], pins["job_id"], pins["run_attempt"], pins["artifact_id"])
             == (51664253620, 159700693301, 1, 17800765168), "Original failed-attempt identity differs")
    need(set(pins["reuse_modules"]) == REUSED and len(pins["repairs"]) == 1
         and len(pins["absent_modules"]) == 2 and not REUSED.intersection(pins["repairs"]),
         "Twenty-one-object/repair scope differs")
    files = foundation["zip_members"](raw, pins["zip"], safe)
    for name, pin in pins["raw_pins"].items():
        safe["check_pin"](files[name], pin, name)
    meta = safe["json_data"](files["artifact-source.json"])
    need(meta["status"] == "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
         and meta["acceptance_inferred"] is False and meta["ledger_modified"] is False
         and meta["ledger_present"] is True and meta["source_commit"] == ORIGINAL,
         "Failed artifact must retain its original label")
    env = meta["environment"]
    need(env["GITHUB_RUN_ID"] == str(pins["run_id"])
         and env["GITHUB_RUN_ATTEMPT"] == "1" and env["CANONICAL_OUTCOME"] == "failure",
         "Original artifact environment differs")
    need(set(files) == set(meta["preserved_files"]) | {"artifact-source.json", "lake.tar.zst"}
         and len(files) == 141 and len(meta["preserved_files"]) == pins["expected"]["preserved_members"],
         "Original ZIP membership differs")
    for name, pin in meta["preserved_files"].items():
        safe["check_pin"](files[name], pin, name)
    safe["check_pin"](files["lake.tar.zst"], pins["archive"], "Original partial archive")
    need(meta["archive_sha256"] == pins["archive"]["sha256"]
         and meta["archive_bytes"] == pins["archive"]["bytes"], "Archive binding differs")
    cache = safe["json_data"](files["cache-files.json"])
    need(cache["schema"] == 1 and cache["status"] == meta["status"]
         and cache["archive_kind"] == "partial-import-closure-builds-and-actual-ledger"
         and cache["ledger"] == LEDGER and len(cache["files"]) == 758,
         "Original cache schema differs")
    archive_path = temp / "w20-partial23-original.tar.zst"
    foundation["store_exact"](temp, archive_path.name, files["lake.tar.zst"], safe)
    members = foundation["scan_archive"](archive_path, cache, safe)
    need(sum(len(x) for x in members.values()) == pins["expected"]["expanded_payload_bytes"],
         "Expanded archive payload differs")
    original = safe["json_data"](files["evidence/INPUTS.json"])
    binding = safe["json_data"](files["evidence/w20-downstream-input-binding.json"])
    receipt = safe["json_data"](files["evidence/w20-downstream-verification.json"])
    resource = safe["json_data"](files["evidence/w20-resource-monitor.json"])
    closure = meta["current_import_closure_sha256"]
    need(len(closure) == 110 and closure == original["preservation_import_closure_sha256"]
         == binding["current_import_closure_sha256"] and set(cache["modules"]) == set(closure),
         "Original complete import closure differs")
    need(receipt["source_commit"] == ORIGINAL and receipt["status"] == "failed"
         and receipt["phases"]["rules"]["status"] == "passed"
         and receipt["phases"]["build"]["status"] == "failed"
         and receipt["phases"]["build"]["returncode"] != 0
         and "kernel_replay" not in receipt["phases"], "Original pre-replay failure differs")
    need(resource["source_commit"] == ORIGINAL and resource["status"] == "failed"
         and resource["canonical_returncode"] == 1 and resource["violations"] == []
         and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
         and resource["memory_limit_bytes"] == 6442450944
         and resource["replay_ledger_modified_by_monitor"] is False, "Original resource receipt differs")
    selected = {p[5:-5].replace("/", ".") for p in original["source_files"]}
    need(len(selected) == 23 and selected == REUSED | set(pins["absent_modules"])
         and set(cfg["source_files"]) == set(original["source_files"])
         and cfg["registry_files"] == original["registry_files"]
         and cfg["projects"] == original["projects"], "Retry expands or changes registered scope")
    need(set(resource["module_totals_seconds"]) == (REUSED - INHERITED) | set(pins["repairs"])
         and len(resource["invocations"]) == 2
         and all(x["kind"] == "compile" and x["module"] in resource["module_totals_seconds"]
                 for x in resource["invocations"]), "Original invocation scope differs")
    need(all(cost(v) for v in resource["module_totals_seconds"].values()), "Invalid prior cost")
    ledger_raw = members[LEDGER]
    safe["check_pin"](ledger_raw, pins["ledger"], "Actual original saved ledger")
    ledger = safe["ledger_data"](ledger_raw)
    need(all(m not in ledger for m in selected), "Failed attempt cannot supply a new accepted key")
    available, allowed = set(closure) - set(pins["absent_modules"]), {LEDGER}
    need(len(available) == 108 and set(cfg["expected_existing87_sha256"]) | REUSED == available,
         "Actual available-object scope differs")
    for module, fingerprint in closure.items():
        need(safe["digest"](files["sources/lean/" + module.replace(".", "/") + ".lean"]) == fingerprint,
             "Original source differs: " + module)
        expected = outputs(module) if module in available else (
            {".lake/build/lib/lean/" + module.replace(".", "/") + ".ilean"}
            if module in pins["repairs"] else set())
        need(set(cache["modules"][module]) == expected, "Original module output set differs")
        allowed.update(expected)
    need(set(members) == allowed, "Unrelated original output member")
    toolchain = files["evidence/lean-toolchain"].decode().strip()
    objects = {m: safe["object_info"](members, m, toolchain) for m in REUSED}
    expected_outputs = {p for m in REUSED for p in outputs(m)}
    need(set(pins["output_files"]) == expected_outputs and len(expected_outputs) == 147,
         "Restore scope must be exactly147 original outputs")
    for path, pin in pins["output_files"].items():
        need(pin == cache["files"][path], "Pinned output map differs")
        safe["check_pin"](members[path], pin, path)
    inherited = safe["json_data"](files["evidence/w20-partial23-intake.json"])
    inherited_resource_raw = files["evidence/w20-partial23-prior-resource.json"]
    inherited_resource = safe["json_data"](inherited_resource_raw)
    inherited_verification = safe["json_data"](files["evidence/w20-partial23-prior-verification.json"])
    inherited_sha = safe["digest"](inherited_resource_raw)
    ancestor_raw = files["evidence/w20-partial23-inherited-resource.json"]
    ancestor_resource = safe["json_data"](ancestor_raw)
    ancestor_sha = safe["digest"](ancestor_raw)
    ancestor_intake_raw = files["evidence/w20-partial23-inherited-intake.json"]
    ancestor_intake = safe["json_data"](ancestor_intake_raw)
    earliest_raw = files["evidence/w20-partial23-ancestor-resource.json"]
    earliest_resource = safe["json_data"](earliest_raw)
    earliest_sha = safe["digest"](earliest_raw)
    earliest_intake_raw = files["evidence/w20-partial23-ancestor-intake.json"]
    earliest_intake = safe["json_data"](earliest_intake_raw)
    oldest_raw = files["evidence/w20-partial23-earliest-resource.json"]
    oldest_resource = safe["json_data"](oldest_raw)
    oldest_sha = safe["digest"](oldest_raw)
    oldest_intake_raw = files["evidence/w20-partial23-earliest-intake.json"]
    oldest_intake = safe["json_data"](oldest_intake_raw)
    need(inherited["status"] == "UNACCEPTED_TWENTY_OBJECTS_RESTORED"
         and inherited["source_commit"] == ORIGINAL
         and inherited["inputs_sha256"] == safe["digest"](files["evidence/INPUTS.json"])
         and inherited["helper_sha256"] == original["support_files"]["gate/partial23.py"]["sha256"]
         and inherited["original_source_commit"] == "d81ee9c1ab806cc0eba034b654ade80d603f90cb"
         and inherited["original_run_id"] == 51661305272
         and inherited["original_canonical_status"] == "failed"
         and inherited["ledger_modified"] is False and inherited["acceptance_inferred"] is False
         and set(inherited["objects"]) == INHERITED
         and binding["unreplayed_reused_objects"] == inherited["objects"]
         and binding["partial_retry_intake_sha256"] == safe["digest"](files["evidence/w20-partial23-intake.json"])
         and inherited["ledger_before_sha256"] == inherited["ledger_after_sha256"] == safe["digest"](ledger_raw),
         "Inherited twenty-object provenance differs")
    need(inherited_resource["source_commit"] == inherited_verification["source_commit"]
             == inherited["original_source_commit"]
         and inherited_resource["status"] == inherited_verification["status"] == "failed"
         and inherited_resource["violations"] == []
         and "kernel_replay" not in inherited_verification["phases"]
         and all(x["kind"] == "compile" for x in inherited_resource["invocations"])
         and inherited_sha == inherited["raw_evidence"]["evidence/w20-resource-monitor.json"]["sha256"],
         "Inherited original resource evidence differs")
    need(ancestor_resource["source_commit"] == "433527977d87ab081a1a5325a3bbe7af2248cbfc"
         and ancestor_resource["status"] == "failed" and ancestor_resource["violations"] == []
         and all(x["kind"] == "compile" for x in ancestor_resource["invocations"])
         and ancestor_sha == inherited["raw_evidence"]["evidence/w20-partial23-prior-resource.json"]["sha256"]
         and safe["digest"](ancestor_intake_raw)
             == inherited["raw_evidence"]["evidence/w20-partial23-intake.json"]["sha256"]
         and ancestor_intake["status"] == "UNACCEPTED_EIGHTEEN_OBJECTS_RESTORED"
         and ancestor_intake["source_commit"] == inherited["original_source_commit"]
         and ancestor_intake["original_source_commit"] == ancestor_resource["source_commit"]
         and ancestor_intake["original_run_id"] == 51657381220
         and ancestor_intake["ledger_modified"] is False and ancestor_intake["acceptance_inferred"] is False
         and ancestor_intake["ledger_before_sha256"] == ancestor_intake["ledger_after_sha256"]
             == safe["digest"](ledger_raw)
         and set(ancestor_intake["objects"]) == EARLIER_EIGHTEEN,
         "Earlier eighteen-object evidence differs")
    need(earliest_resource["source_commit"] == "599f680b1581981b137ce3e37aa8d67f7b0ddd7a"
         and earliest_resource["status"] == "failed" and earliest_resource["violations"] == []
         and all(x["kind"] == "compile" for x in earliest_resource["invocations"])
         and earliest_sha == ancestor_intake["raw_evidence"]["evidence/w20-partial23-prior-resource.json"]["sha256"]
         and safe["digest"](earliest_intake_raw)
             == ancestor_intake["raw_evidence"]["evidence/w20-partial23-intake.json"]["sha256"]
         and earliest_intake["status"] == "UNACCEPTED_TEN_OBJECTS_RESTORED"
         and earliest_intake["source_commit"] == ancestor_resource["source_commit"]
         and earliest_intake["original_source_commit"] == earliest_resource["source_commit"]
         and earliest_intake["original_run_id"] == 51652801283
         and earliest_intake["ledger_modified"] is False and earliest_intake["acceptance_inferred"] is False
         and earliest_intake["ledger_before_sha256"] == earliest_intake["ledger_after_sha256"]
             == safe["digest"](ledger_raw)
         and set(earliest_intake["objects"]) == EARLIER_TEN,
         "Earlier ten-object evidence differs")
    need(oldest_resource["source_commit"] == "0c20449b6957b3602e14b71412baa82521c9a1e3"
         and oldest_resource["status"] == "failed" and oldest_resource["violations"] == []
         and all(x["kind"] == "compile" for x in oldest_resource["invocations"])
         and oldest_sha == earliest_intake["raw_evidence"]["evidence/w20-partial23-prior-resource.json"]["sha256"]
         and safe["digest"](oldest_intake_raw)
             == earliest_intake["raw_evidence"]["evidence/w20-partial23-intake.json"]["sha256"]
         and oldest_intake["status"] == "UNACCEPTED_THREE_OBJECTS_RESTORED"
         and oldest_intake["source_commit"] == earliest_resource["source_commit"]
         and oldest_intake["original_source_commit"] == oldest_resource["source_commit"]
         and oldest_intake["original_run_id"] == 51647487838
         and oldest_intake["ledger_modified"] is False and oldest_intake["acceptance_inferred"] is False
         and oldest_intake["ledger_before_sha256"] == oldest_intake["ledger_after_sha256"]
             == safe["digest"](ledger_raw)
         and set(oldest_intake["objects"]) == EARLIEST,
         "Earliest three-object evidence differs")
    costs = {}
    for module, obj in objects.items():
        if module in INHERITED:
            prior = inherited["objects"][module]
            seconds = prior["recognized_prior_compile_seconds"]
            if module in EARLIEST:
                origin, origin_sha, origin_run = oldest_resource, oldest_sha, 51647487838
            elif module in EARLIER_TEN:
                origin, origin_sha, origin_run = earliest_resource, earliest_sha, 51652801283
            elif module in EARLIER_EIGHTEEN:
                origin, origin_sha, origin_run = ancestor_resource, ancestor_sha, 51657381220
            else:
                origin, origin_sha, origin_run = inherited_resource, inherited_sha, 51661305272
            need(prior["accepted"] is False and prior["actual_saved_ledger_key"] is None
                 and prior["actual_object_key"] == obj["computed_key"]
                 and prior["olean_sha256"] == obj[".olean"]["sha256"]
                 and prior["trace_sha256"] == obj[".trace"]["sha256"]
                 and seconds == origin["module_totals_seconds"][module]
                 and prior["prior_resource_sha256"] == origin_sha
                 and prior["compile_cost_source_run"] == origin_run
                 and module not in resource["module_totals_seconds"],
                 "Inherited object must retain its actual original compile cost")
            earlier = []
            if module in EARLIER_EIGHTEEN:
                earlier.append(ancestor_intake["objects"][module])
            if module in EARLIER_TEN:
                earlier.append(earliest_intake["objects"][module])
            if module in EARLIEST:
                earlier.append(oldest_intake["objects"][module])
            for prior_entry in earlier:
                need(prior_entry["actual_object_key"] == prior["actual_object_key"]
                     and prior_entry["olean_sha256"] == prior["olean_sha256"]
                     and prior_entry["trace_sha256"] == prior["trace_sha256"]
                     and prior_entry["recognized_prior_compile_seconds"] == seconds
                     and prior_entry["prior_resource_sha256"] == origin_sha,
                     "Earlier same-object cost was reset or rebound")
            costs[module] = dict(seconds=seconds, source_run=origin_run, resource_sha256=origin_sha)
        else:
            costs[module] = dict(seconds=resource["module_totals_seconds"][module], source_run=pins["run_id"],
                                 resource_sha256=pins["raw_pins"]["evidence/w20-resource-monitor.json"]["sha256"])
        need(cost(costs[module]["seconds"]), "Invalid actual same-object cost")
        expected = pins["objects"][module]
        need(obj["computed_key"] == expected["actual_object_key"]
             and obj[".olean"]["sha256"] == expected["olean_sha256"]
             and obj[".trace"]["sha256"] == expected["trace_sha256"]
             and resource["module_totals_seconds"].get(module, 0) == expected["recognized_attempt_compile_seconds"]
             and costs[module]["seconds"] == expected["recognized_same_object_compile_seconds"]
             and costs[module]["source_run"] == expected["compile_cost_source_run"]
             and costs[module]["resource_sha256"] == expected["compile_cost_resource_sha256"],
             "Reused object/cost binding differs")
    return dict(files=files, members=members, original=original, binding=binding,
                receipt=receipt, resource=resource, closure=closure, cache=cache,
                ledger_raw=ledger_raw, ledger=ledger, objects=objects, toolchain=toolchain,
                costs=costs, inherited=inherited)

def bind_current(cfg, root, gate, foundation, safe, temp, bundle):
    repo, pins = Path.cwd(), cfg["partial_retry"]
    need(set(cfg["preservation_import_closure_sha256"]) == set(bundle["closure"]),
         "Current retained import closure differs")
    for module, old_hash in bundle["closure"].items():
        path = "lean/" + module.replace(".", "/") + ".lean"
        old, current = bundle["files"]["sources/" + path], safe["read_regular"](repo, path)
        need(current == gate["git_file"](os.environ["GITHUB_SHA"], path), "Uncommitted source")
        if module in pins["repairs"]:
            safe["check_pin"](old, pins["repairs"][module]["old"], "Exact failed source")
            safe["check_pin"](current, pins["repairs"][module]["new"], "Exact proof-only repair")
        else:
            need(current == old, "An unchanged source differs: " + module)
        need(safe["digest"](current) == cfg["preservation_import_closure_sha256"][module],
             "Current closure fingerprint differs")
    spec = importlib.util.spec_from_file_location("partial23_lean_source", "tools/lean_source.py")
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    seen, todo = set(), list(REUSED)
    while todo:
        module = todo.pop()
        if module == "Std" or module in seen:
            continue
        need(module in bundle["closure"] and module not in pins["repairs"],
             "A reused object depends on a repaired source")
        seen.add(module)
        todo.extend(parser.imports(safe["read_regular"](repo,
                    "lean/" + module.replace(".", "/") + ".lean").decode()))
    need(safe["read_regular"](repo, "lean/lean-toolchain") == bundle["files"]["evidence/lean-toolchain"],
         "Pinned toolchain differs")
    for path, fingerprint in [("tools/verify.py", bundle["receipt"]["verification_script_sha256"]),
        ("tools/lean_source.py", bundle["receipt"]["verification_support_sha256"]["lean_source.py"])]:
        need(gate["sha"](path) == fingerprint, "Protected verification tool differs")
    ledger_raw = safe["read_regular"](repo / "lean", LEDGER)
    need(ledger_raw == bundle["ledger_raw"], "Current actual serialized ledger differs")
    intake_raw = safe["read_regular"](temp, "w20-foundation50-intake.json")
    intake = safe["json_data"](intake_raw)
    need(intake["status"] == "accepted50-and-authenticated-full87-restored"
         and intake["source_commit"] == os.environ["GITHUB_SHA"]
         and intake["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and intake["ledger_after_closure_sha256"] == safe["digest"](ledger_raw),
         "Partial restore must follow this source's accepted50 intake")
    for module in cfg["expected_existing87_sha256"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name) == bundle["members"][name],
                 "Actual dependency output differs: " + name)
    for path in cfg["source_files"]:
        module = path[5:-5].replace("/", ".")
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name, missing=True) is None,
                 "Unexpected unbound new-cohort output")
    diagnostic = pins["diagnostic"]
    need(diagnostic["kind"] == "CANONICAL_BUILD_DIAGNOSTIC_ONLY"
         and diagnostic["source_commit"] == ORIGINAL
         and diagnostic["run_id"] == pins["run_id"] and diagnostic["job_id"] == pins["job_id"]
         and diagnostic["separate_diagnostic_run"] is False
         and diagnostic["modules"] == sorted(pins["repairs"])
             == ["P196.W20ScalarT240.Terminal53B13Fifths"],
         "Canonical-only repair diagnostic differs")
    tail = bundle["receipt"]["phases"]["build"]["diagnostic_tail"].encode()
    safe["check_pin"](tail, diagnostic["tail"], "Actual canonical diagnostic tail")
    need(b"Terminal53B13Fifths.lean:223:14: omega could not prove the goal:" in tail,
         "Actual diagnosed B13Fifths site is missing")
    log_path = pins["retention_root"] + "/full-job.log"
    log = safe["read_regular"](repo, log_path)
    safe["check_pin"](log, diagnostic["full_job_log"], "Actual complete failed job log")
    need(log == gate["git_file"](os.environ["GITHUB_SHA"], log_path),
         "Uncommitted failure evidence")
    return dict(ledger_raw=ledger_raw, foundation_sha256=safe["digest"](intake_raw),
                diagnostic=dict(compile_costs={}), reused_import_closure=sorted(seen))

def install_outputs(repo, pins, bundle, plan, safe):
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"], "Ledger changed before restore")
    for name in pins["output_files"]:
        need(safe["read_regular"](repo / "lean", name, missing=True) is None,
             "A restore target appeared after planning")
    actions = {}
    for name in sorted(pins["output_files"]):
        actions[name] = safe["atomic_write"](repo / "lean", name, bundle["members"][name], None)
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"], "Restore changed actual ledger")
    for module, obj in bundle["objects"].items():
        actual = {p: safe["read_regular"](repo / "lean", p) for p in outputs(module)}
        need(safe["object_info"](actual, module, bundle["toolchain"]) == obj, "Restored object differs")
    return actions

def main():
    need(sys.argv[1:] == ["install"], "usage: partial23.py install")
    cfg, root, gate, foundation, safe, temp = runtime()
    pins, repo = cfg["partial_retry"], Path.cwd()
    need(safe["read_regular"](temp, REPORT, missing=True) is None, "Intake receipt already exists")
    gate["fetch_commit"](pins["retention_commit"])
    descriptor = foundation["retained_bytes"](pins["retention_commit"], pins["retention_root"],
                                               pins["retention_descriptor"], safe)
    retained = safe["json_data"](descriptor)
    entry = next(x for x in retained["archives"] if x["name"] == "closure")
    need(retained["source_commit"] == ORIGINAL and retained["canonical_acceptance"] is False
         and entry["zip_sha256"] == pins["zip"]["sha256"]
         and entry["parts"] == pins["zip"]["parts"], "Immutable retention descriptor differs")
    raw = foundation["retained_bytes"](pins["retention_commit"], pins["retention_root"], pins["zip"], safe)
    bundle = authenticate(raw, pins, cfg, foundation, safe, temp)
    plan = bind_current(cfg, root, gate, foundation, safe, temp, bundle)
    actions = install_outputs(repo, pins, bundle, plan, safe)
    objects = {}
    for module, obj in bundle["objects"].items():
        actual = {p: safe["read_regular"](repo / "lean", p) for p in outputs(module)}
        need(safe["object_info"](actual, module, bundle["toolchain"]) == obj, "Restored object differs")
        objects[module] = dict(actual_object_key=obj["computed_key"], olean_sha256=obj[".olean"]["sha256"],
            trace_sha256=obj[".trace"]["sha256"], actual_saved_ledger_key=None,
            recognized_prior_compile_seconds=bundle["costs"][module]["seconds"],
            accepted=False, prior_resource_sha256=bundle["costs"][module]["resource_sha256"],
            compile_cost_source_run=bundle["costs"][module]["source_run"])
    for name, data in [
        ("w20-partial23-prior-resource.json", bundle["files"]["evidence/w20-resource-monitor.json"]),
        ("w20-partial23-prior-verification.json", bundle["files"]["evidence/w20-downstream-verification.json"]),
        ("w20-partial23-inherited-resource.json", bundle["files"]["evidence/w20-partial23-prior-resource.json"]),
        ("w20-partial23-inherited-intake.json", bundle["files"]["evidence/w20-partial23-intake.json"]),
        ("w20-partial23-ancestor-resource.json", bundle["files"]["evidence/w20-partial23-inherited-resource.json"]),
        ("w20-partial23-ancestor-intake.json", bundle["files"]["evidence/w20-partial23-inherited-intake.json"]),
        ("w20-partial23-earliest-resource.json", bundle["files"]["evidence/w20-partial23-ancestor-resource.json"]),
        ("w20-partial23-earliest-intake.json", bundle["files"]["evidence/w20-partial23-ancestor-intake.json"]),
        ("w20-partial23-oldest-resource.json", bundle["files"]["evidence/w20-partial23-earliest-resource.json"]),
        ("w20-partial23-oldest-intake.json", bundle["files"]["evidence/w20-partial23-earliest-intake.json"]),
        ("w20-partial23-diagnostic-resource.json", bundle["files"]["evidence/w20-partial23-diagnostic-resource.json"])]:
        foundation["store_exact"](temp, name, data, safe)
    receipt = dict(schema="p196-post50-twenty-one-unreplayed-intake-receipt-v1", status=STATUS,
        source_commit=os.environ["GITHUB_SHA"], inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=gate["sha"](root / "gate/partial23.py"),
        original_source_commit=ORIGINAL, original_run_id=pins["run_id"], original_job_id=pins["job_id"],
        original_canonical_status="failed", retention_commit=pins["retention_commit"],
        acceptance_inferred=False, compiler_or_checker_executed=False,
        archived_ledger_installed=False, ledger_modified=False,
        ledger_before_sha256=safe["digest"](plan["ledger_raw"]),
        ledger_after_sha256=safe["digest"](safe["read_regular"](repo / "lean", LEDGER)),
        foundation_intake_sha256=plan["foundation_sha256"],
        objects=objects, restored_module_count=21, restored_output_count=147, outputs=actions,
        reused_import_closure=plan["reused_import_closure"], repairs=pins["repairs"],
        missing_modules=pins["absent_modules"], raw_evidence=pins["raw_pins"],
        failed_attempt_costs_without_reusable_object={m:bundle["resource"]["module_totals_seconds"][m] for m in pins["repairs"]},
        diagnostic_compile_costs_without_reusable_object=plan["diagnostic"]["compile_costs"],
        diagnostic_evidence=pins["diagnostic"],
        inherited_attempt_history={k:bundle["inherited"][k] for k in
            ("original_source_commit", "original_run_id", "raw_evidence", "diagnostic_evidence",
             "failed_attempt_costs_without_reusable_object", "diagnostic_compile_costs_without_reusable_object",
             "inherited_attempt_history")},
        cost_policy="Add only actual same-object prior compilation to first replay; failed no-object and diagnostic costs remain separate evidence.")
    safe["atomic_write"](temp, REPORT, safe["json_bytes"](receipt), None)
    print("Twenty-one original unreplayed objects restored;147 outputs exact; saved ledger unchanged.")

if __name__ == "__main__":
    main()
