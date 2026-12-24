"""Selectively restore two genuine accepted Fourth53 cache entries.

This future-cohort helper restores fourteen original output files and merges only
the two entries read from the authenticated original ten-entry ledger. It does
not compile, replay, regenerate C, or infer acceptance for the new cohort.
"""
from __future__ import annotations
import io, json, os, runpy, sys, tarfile
from pathlib import Path

MODULES = {"P196.W20ScalarT240.OuterFourth53", "P196.W20ScalarT240.OuterFourth53Finite"}
LEDGER = ".lake/kernel-replay-ok.json"
REPORT = "w20-fourth2-intake.json"
SOURCE = "ea260a2412f0c3f4a9020ee1436dffc15879547c"
RETENTION = "6c0bef5feb837984036478204a2d38249bfda93a"

def need(condition, message):
    if not condition:
        raise AssertionError(message)

def outputs(module):
    stem = module.replace(".", "/")
    return {".lake/build/lib/lean/" + stem + suffix for suffix in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")} | {
            ".lake/build/ir/" + stem + suffix for suffix in (".c", ".c.hash")}

def read_archive(raw, pins, safe):
    safe["check_pin"](raw, pins["archive"], "Original Fourth2 archive")
    expected = pins["archive_members"]
    need(len(expected) == 21 and len({p.casefold() for p in expected}) == 21,
         "Exact original21 archive map required")
    result = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
        entries = archive.getmembers()
        need(len(entries) == 21 and {x.name for x in entries} == set(expected)
             and len({x.name.casefold() for x in entries}) == 21,
             "Fourth2 archive membership differs")
        need(sum(x.size for x in entries) == sum(p["bytes"] for p in expected.values())
             and sum(x.size for x in entries) <= 8 * 1024 * 1024,
             "Unexpected Fourth2 expansion")
        for entry in entries:
            safe["checked_parts"](entry.name)
            need(entry.isfile() and not entry.issym() and not entry.islnk()
                 and entry.size == expected[entry.name]["bytes"],
                 "Fourth2 archive member is not the exact regular file")
            stream = archive.extractfile(entry)
            need(stream is not None, "Missing Fourth2 archive member")
            with stream:
                data = stream.read()
            safe["check_pin"](data, expected[entry.name], entry.name)
            result[entry.name] = data
    return result

def authenticate(read, pins, safe):
    need(pins["schema"] == "p196-fourth2-genuine-cache-intake-v1"
         and pins["source_commit"] == SOURCE and pins["retention_commit"] == RETENTION,
         "Fourth2 immutable identity differs")
    need(set(pins["selected_sources"]) == set(pins["selected_keys"]) == MODULES,
         "Fourth2 module scope differs")
    retained = {}
    for name, pin in pins["retained_evidence"].items():
        safe["checked_parts"](name)
        need(pin["path"] == name, "Historical evidence path differs")
        retained[name] = read(name)
        safe["check_pin"](retained[name], pin, name)
    archive = retained[pins["archive"]["path"]]
    members = read_archive(archive, pins, safe)
    for historical, inside in [
        ("original-verification.json", "evidence/original-verification.json"),
        ("kernel-replay-ok.json", "lean/" + LEDGER),
        ("binding.json", "evidence/binding.json"),
        ("cache-status.json", "evidence/cache-status.json")]:
        need(retained[historical] == members[inside], "Retained/archive evidence differs")
    receipt = safe["json_data"](members["evidence/original-verification.json"])
    need(receipt["source_commit"] == SOURCE and receipt["status"] == "passed"
         and receipt["errors"] == [] and set(receipt["requested_build_modules"]) == MODULES
         and receipt["requested_audit_projects"] == ["W20ScalarT240OuterFourth53"],
         "Original Fourth2 canonical receipt differs")
    need(all(x["status"] == "passed" for x in receipt["phases"].values()),
         "Original Fourth2 canonical phase was not passed")
    replay = receipt["phases"]["kernel_replay"]
    need(replay["accepted_module_keys"] == pins["selected_keys"]
         and replay["requested_replay_count"] == replay["module_count"] == 2
         and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
         and replay["errors"] == [], "Original two official replays differ")
    audits = receipt["endpoint_audits"]["W20ScalarT240OuterFourth53"]
    need(len(audits["requested"]) == 3 and set(audits["requested"]) == set(audits["observed_axioms"])
         and all(set(values) <= {"propext", "Quot.sound", "Classical.choice"}
                 for values in audits["observed_axioms"].values()), "Original Fourth2 axiom audit differs")
    binding = safe["json_data"](members["evidence/binding.json"])
    original_run = safe["json_data"](retained["original-run.json"])
    extraction = safe["json_data"](retained["extraction-run.json"])
    jobs = safe["json_data"](retained["extraction-jobs.json"])["jobs"]
    need((original_run["id"], original_run["head_sha"], original_run["status"], original_run["conclusion"])
         == (51629654292, SOURCE, "completed", "failure"), "Original whole-run failure was relabelled")
    need((extraction["id"], extraction["head_sha"], extraction["status"], extraction["conclusion"])
         == (51647422286, pins["extraction_source"], "completed", "success")
         and len(jobs) == 1 and (jobs[0]["id"], jobs[0]["status"], jobs[0]["conclusion"])
             == (159644729816, "completed", "success"), "Actual cache extraction did not succeed")
    need(binding["original_source_commit"] == SOURCE
         and binding["original_run_conclusion"] == "failure"
         and binding["original_mathematical_stages"] == "passed"
         and binding["selected_keys"] == pins["selected_keys"]
         and binding["compiler_checker_verifier_invocations"] == [],
         "Cache recovery must preserve original mathematical and workflow status")
    cache = safe["json_data"](members["evidence/cache-status.json"])
    need(cache["cache_hit"] == "true"
         and cache["matched_key"] == cache["primary_key"] == cache["expected_key"] == pins["cache_key"]
         and cache["restore_action_outcome"] == cache["binding_step_outcome"] == "success",
         "Original cache was not an exact hit")
    inventory = safe["json_data"](retained["ARCHIVE_INVENTORY.json"])
    need(inventory["status"] == "ORIGINAL_CACHE_OUTPUTS_RECOVERED"
         and inventory["compiler_checker_verifier_invocations"] == []
         and inventory["c_outputs_generated_during_extraction"] is False
         and inventory["ledger_entries_synthesized"] is False
         and {f["path"]:{"bytes":f["bytes"],"sha256":f["sha256"]} for f in inventory["files"]}
             == pins["archive_members"], "Original cache inventory differs")
    ledger_raw = members["lean/" + LEDGER]
    safe["check_pin"](ledger_raw, pins["ledger"], "Original ten-entry ledger")
    ledger = safe["ledger_data"](ledger_raw)
    need(len(ledger) == 10 and {m:ledger.get(m) for m in MODULES} == pins["selected_keys"],
         "Original genuine selected ledger entries differ")
    toolchain = members["lean/lean-toolchain"].decode().strip()
    need(toolchain == receipt["toolchain"] == "leanprover/lean4:v4.19.0", "Toolchain differs")
    stripped = {p[5:]:data for p,data in members.items() if p.startswith("lean/.lake/")}
    objects = {m:safe["object_info"](stripped,m,toolchain) for m in MODULES}
    for module, obj in objects.items():
        need(obj["computed_key"] == ledger[module] == pins["selected_keys"][module],
             "Accepted key does not match actual original object and trace")
        source = pins["selected_sources"][module]
        safe["check_pin"](members[source["path"]], source, module)
        need(receipt["source_modules_sha256"][module] == source["sha256"],
             "Original source acceptance differs")
    need(len(pins["source_closure_sha256"]) == 27
         and all(receipt["source_modules_sha256"].get(m) == value
                 for m,value in pins["source_closure_sha256"].items()),
         "Original27 source/import fingerprint differs")
    return dict(members=members, objects=objects, ledger=ledger, ledger_raw=ledger_raw,
                receipt=receipt, toolchain=toolchain, retained=retained)

def check_foundation_binding(pins, cfg, foundation):
    accepted = pins.get("current23_acceptance")
    adoption = pins.get("foundation_adoption")
    need(isinstance(accepted, dict) and accepted == cfg.get("accepted23")
         and accepted == foundation.get("accepted23"),
         "Actual23 acceptance identity must match the configured authenticated intake")
    need(all(isinstance(accepted.get(k), str) and len(accepted[k]) == 40
             and all(c in "0123456789abcdef" for c in accepted[k])
             for k in ("source_commit", "receipt_commit"))
         and all(isinstance(accepted.get(k), int) and not isinstance(accepted[k], bool)
                 and accepted[k] > 0 for k in ("run_id", "job_id", "run_attempt"))
         and isinstance(accepted.get("verification"), dict)
         and isinstance(accepted["verification"].get("sha256"), str)
         and len(accepted["verification"]["sha256"]) == 64,
         "Actual23 source, run and raw-verification bindings are incomplete")
    need(isinstance(adoption, dict)
         and adoption.get("comparison_base_commit") == cfg.get("comparison_base_commit")
         and isinstance(adoption["comparison_base_commit"], str)
         and len(adoption["comparison_base_commit"]) == 40
         and all(c in "0123456789abcdef" for c in adoption["comparison_base_commit"])
         and adoption.get("accepted23_receipt_commit") == accepted["receipt_commit"]
         and adoption.get("selected_modules") == sorted(MODULES),
         "The pre-cohort Fourth2 source adoption is not bound")

def verify_adopted_base(reader, pins, safe):
    base = pins["foundation_adoption"]["comparison_base_commit"]
    for module, pin in pins["selected_sources"].items():
        need(pin["path"] == "lean/" + module.replace(".", "/") + ".lean",
             "Fourth2 source path differs")
        safe["check_pin"](reader.read(base, pin["path"]), pin,
                          "Fourth2 source in the changed-only comparison base")
    safe["check_pin"](reader.read(base, pins["registry"]["path"]), pins["registry"],
                      "Fourth2 registry in the changed-only comparison base")

def plan(repo, pins, cfg, bundle, safe, foundation):
    check_foundation_binding(pins, cfg, foundation)
    need(foundation["status"] == "accepted23-and-authenticated-full110-restored"
         and foundation["source_commit"] == os.environ["GITHUB_SHA"]
         and foundation["inputs_sha256"] == os.environ["INPUTS_SHA256"],
         "Actual accepted23 intake must precede Fourth2")
    need(len(foundation["objects"]) == len(cfg["expected_existing110_sha256"]) == 110
         and set(foundation["objects"]) == set(cfg["expected_existing110_sha256"])
         and not MODULES.intersection(foundation["objects"]), "Existing110 object scope differs")
    ledger_raw = safe["read_regular"](repo / "lean", LEDGER)
    need(safe["digest"](ledger_raw) == foundation["ledger_after_closure_sha256"],
         "Actual accepted23 ledger changed before Fourth2")
    ledger = safe["ledger_data"](ledger_raw)
    need(not MODULES.intersection(ledger), "Unbound Fourth2 ledger entries already exist")
    for module, original_hash in pins["source_closure_sha256"].items():
        source_path = "lean/" + module.replace(".", "/") + ".lean"
        need(safe["digest"](safe["read_regular"](repo,source_path)) == original_hash,
             "Fourth2 source/import bytes changed")
        if module not in MODULES:
            need(cfg["expected_existing110_sha256"].get(module) == original_hash,
                 "Fourth2 dependency is outside the accepted110 foundation")
    safe["check_pin"](safe["read_regular"](repo,pins["registry"]["path"]),pins["registry"],
                      "Adopted Fourth2 registry")
    need(safe["read_regular"](repo,"lean/lean-toolchain") == bundle["members"]["lean/lean-toolchain"],
         "Current toolchain changed")
    for path, fingerprint in [
        ("tools/verify.py", bundle["receipt"]["verification_script_sha256"]),
        ("tools/lean_source.py",bundle["receipt"]["verification_support_sha256"]["lean_source.py"])]:
        need(safe["digest"](safe["read_regular"](repo,path)) == fingerprint,
             "Original verification tool changed")
    before = {}
    for module, original in foundation["objects"].items():
        files = {p:safe["read_regular"](repo / "lean",p) for p in outputs(module)}
        actual = safe["object_info"](files,module,bundle["toolchain"])
        need(actual["computed_key"] == original["actual_object_key"]
             and actual[".olean"]["sha256"] == original["olean_sha256"]
             and actual[".trace"]["sha256"] == original["trace_sha256"],
             "An existing110 object changed before Fourth2")
        before.update({p:safe["digest"](data) for p,data in files.items()})
    for module in MODULES:
        for path in outputs(module):
            need(safe["read_regular"](repo / "lean",path,missing=True) is None,
                 "Unbound Fourth2 output already exists")
    merged = dict(ledger)
    for module in MODULES:
        merged[module] = bundle["ledger"][module]
    need(set(merged) - set(ledger) == MODULES
         and all(merged[m] == key for m,key in ledger.items()), "Merge changes unrelated ledger entries")
    return dict(ledger_raw=ledger_raw,ledger=ledger,merged=merged,old_output_sha256=before)

def install(repo,pins,bundle,planned,safe):
    need(safe["read_regular"](repo / "lean",LEDGER) == planned["ledger_raw"],
         "Ledger changed after Fourth2 planning")
    paths = {path for m in MODULES for path in outputs(m)}
    need(len(paths) == 14, "Fourth2 restore scope differs")
    for path in paths:
        need(safe["read_regular"](repo / "lean",path,missing=True) is None,
             "A Fourth2 target appeared after planning")
    actions = {}
    for path in sorted(paths):
        actions[path] = safe["atomic_write"](repo / "lean",path,bundle["members"]["lean/"+path],None)
    need(safe["read_regular"](repo / "lean",LEDGER) == planned["ledger_raw"],
         "Output installation modified the actual ledger")
    for module in MODULES:
        files = {p:safe["read_regular"](repo / "lean",p) for p in outputs(module)}
        need(safe["object_info"](files,module,bundle["toolchain"]) == bundle["objects"][module],
             "Installed Fourth2 output differs")
    for path, fingerprint in planned["old_output_sha256"].items():
        need(safe["digest"](safe["read_regular"](repo / "lean",path)) == fingerprint,
             "Existing foundation output changed")
    safe["atomic_write"](repo / "lean",LEDGER,safe["json_bytes"](planned["merged"]),planned["ledger_raw"])
    actual = safe["ledger_data"](safe["read_regular"](repo / "lean",LEDGER))
    need(actual == planned["merged"], "Selective genuine-ledger merge differs")
    return actions

def main():
    need(sys.argv[1:] == ["install"], "usage: fourth2_cache.py install")
    root = Path(os.environ["GATE_ROOT"])
    foundation_api = runpy.run_path(str(root/"gate/foundation23.py"))
    cfg,root,gate,_,safe,temp = foundation_api["runtime"]()
    pins=cfg["fourth2"]
    need(pins["current23_acceptance"] is not None and pins["foundation_adoption"] is not None,
         "Actual23 acceptance and pre-cohort Fourth2 source adoption are not bound")
    own=safe["read_regular"](Path.cwd(),str(root/"gate/fourth2_cache.py"))
    safe["check_pin"](own,cfg["support_files"]["gate/fourth2_cache.py"],"Fourth2 helper")
    need(own==gate["git_file"](os.environ["GITHUB_SHA"],root/"gate/fourth2_cache.py"),
         "Uncommitted Fourth2 helper")
    need(safe["read_regular"](temp,REPORT,missing=True) is None,"Fourth2 receipt already exists")
    gate["fetch_commit"](pins["retention_commit"])
    reader=safe["GitReader"](Path.cwd())
    bundle=authenticate(lambda name:reader.read(pins["retention_commit"],pins["retention_root"]+"/"+name),pins,safe)
    prior_raw=safe["read_regular"](temp,"w20-foundation23-intake.json")
    prior=safe["json_data"](prior_raw)
    check_foundation_binding(pins,cfg,prior)
    gate["fetch_commit"](pins["foundation_adoption"]["comparison_base_commit"])
    verify_adopted_base(reader,pins,safe)
    planned=plan(Path.cwd(),pins,cfg,bundle,safe,prior)
    actions=install(Path.cwd(),pins,bundle,planned,safe)
    resources={}
    for module,obj in bundle["objects"].items():
        resources[module]=dict(accepted_key=bundle["ledger"][module],
            olean_sha256=obj[".olean"]["sha256"],trace_sha256=obj[".trace"]["sha256"],
            compile_replay_seconds=pins["resource_evidence"]["conservative_same_object_compile_replay_upper_bounds_seconds"][module],
            cost_kind="conservative original build-command plus whole canonical-phase bound",
            exact_per_module_replay_seconds=None,original_vm_limit_bytes=8589934592,
            actual_6GiB_VM_limit_claimed=False,
            provenance=pins["resource_evidence"]["original_log_blob"])
    current_objects={module:dict(actual_object_key=obj["computed_key"],
        accepted_key=bundle["ledger"][module],olean_sha256=obj[".olean"]["sha256"],
        trace_sha256=obj[".trace"]["sha256"],source_sha256=pins["selected_sources"][module]["sha256"])
        for module,obj in bundle["objects"].items()}
    receipt=dict(schema="p196-fourth2-genuine-cache-intake-receipt-v1",
        status="TWO_AUTHENTIC_ACCEPTED_FOURTH53_ENTRIES_MERGED",
        source_commit=os.environ["GITHUB_SHA"],inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=safe["digest"](own),foundation23_intake_sha256=safe["digest"](prior_raw),
        original_source_commit=SOURCE,original_mathematical_acceptance="passed",
        original_whole_run_conclusion="failure",extraction_run_id=51647422286,
        extraction_conclusion="success",selected_modules=sorted(MODULES),objects=current_objects,
        accepted23_identity=pins["current23_acceptance"],foundation_adoption=pins["foundation_adoption"],
        selected_actual_ledger_entries={m:bundle["ledger"][m] for m in MODULES},
        restored_output_count=14,outputs=actions,original_ledger_sha256=safe["digest"](bundle["ledger_raw"]),
        ledger_before_sha256=safe["digest"](planned["ledger_raw"]),
        ledger_after_sha256=safe["digest"](safe["read_regular"](Path.cwd()/"lean",LEDGER)),
        prior_object_resources=resources,existing110_outputs_unchanged=True,
        actual_archived_entries_merged=2,archived_ledger_bulk_replaced=False,
        replay_keys_synthesized=False,c_outputs_regenerated=False,
        compiler_or_checker_executed=False,new_cohort_acceptance_inferred=False)
    safe["atomic_write"](temp,REPORT,safe["json_bytes"](receipt),None)
    print("Two authentic Fourth53 entries merged; fourteen original outputs retained.")

if __name__=="__main__":
    main()
