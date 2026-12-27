#!/usr/bin/env python3
"""Stage 331 authenticated original inputs and three B sources without Lean."""
import argparse, hashlib, importlib.util, json, os, re, sys
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite3_stage1"
RETAINED_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def control(root,policy):
    path = root/CONTROL/"common.py"
    require(path.is_file() and not path.is_symlink() and
            digest(path) == policy["program_sha256"][CONTROL+"/common.py"],
            "pinned common source controls")
    spec = importlib.util.spec_from_file_location("post36_common",path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def helpers(root,policy,common):
    completed = common.load(root,RETAINED_CONTROL+"/completed36.py",
        policy["program_sha256"][RETAINED_CONTROL+"/completed36.py"],"post36_completed_originals")
    fullhigh = common.load(root,RETAINED_CONTROL+"/full_high_original.py",
        policy["program_sha256"][RETAINED_CONTROL+"/full_high_original.py"],"post36_full_high_original")
    reader = common.load(root,common.READER,common.READER_SHA,"unchanged_original_reader")
    utility = common.load(root,policy["utility_path"],policy["utility_sha256"],
                          "unchanged_four_action_utility")
    return completed,fullhigh,reader,utility

def original_runtime(out,policy,common):
    path = out/"completed36/original/runtime.json"
    runtime = common.jread(path)
    require(runtime["status"] == "passed" and
            runtime["compiler_sha256"] == policy["runtime"]["compiler_sha256"] and
            runtime["checker_sha256"] == policy["runtime"]["checker_sha256"],
            "authenticated original36 runtime identity for original-input reuse")
    return runtime

def selections(root,policy,common,accepted,completed,external,finite8):
    base = common.jread(common.pinned(root,policy["base_selection_file"],
                                     policy["base_selection_sha256"]))
    need = common.need
    need(list(base) == policy["input_modules"]["original314"] and len(base) == 311 and
         all(accepted.get(name) == binding for name,binding in base.items()),
         "311 exact unchanged original input records")
    need(list(completed["selected"]) == policy["input_modules"]["completed36"] and
         len(completed["selected"]) == 11, "eleven exact completed36 inputs")
    name = "P196.Direct196Overflow.AZeroFullHighTrap"
    need(policy["input_modules"]["fullhigh"] == [name] and
         external["binding"]["source"] == "sources/"+name.replace(".","/")+".lean" and
         external["binding"]["object"] == "lib/"+name.replace(".","/")+".olean" and
         external["binding"]["source_sha256"] ==
            "a47b453b47327be636710f85670d4ffaffa53235d0da2ca527452ae6eb87e9ff" and
         external["binding"]["object_sha256"] ==
            "d34286d79356b4911c4f8afb17f2b4bd6f54109c1f13c7943e6116f6624c7067",
         "one exact original R94 input")
    bindings = dict(base)
    for module,item in completed["selected"].items():
        need(module not in bindings, "disjoint original completed input")
        bindings[module] = item["binding"]
    need(name not in bindings, "disjoint external original input")
    bindings[name] = external["binding"]
    need(list(finite8) == policy["input_modules"]["finite8"] and len(finite8) == 8,
         "eight exact authenticated original finite inputs")
    for module,binding in finite8.items():
        need(module not in bindings and binding["acceptance_source"] ==
             "original_finite8_isolated_contract", "disjoint original finite input")
        bindings[module] = binding
    need(len(bindings) == 331 and set(bindings) ==
         {n for group in policy["input_modules"].values() for n in group} and
         all(b["new_compilation"] is False and b["new_replay"] is False
             for b in bindings.values()), "331 originals and zero repeated proof actions")
    counts = {}
    for binding in bindings.values():
        kind = binding["acceptance_source"]
        counts[kind] = counts.get(kind,0) + 1
    need(counts == policy["expected_provenance_counts"], "exact selected original provenance counts")
    return bindings,counts

def parse_closure(root,out,policy,bindings,common):
    parser = common.load(root,"tools/lean_source.py",
        policy["protected_sha256"]["tools/lean_source.py"],"unchanged_95d3_post36_parser")
    allowed,visited,active,imports = set(bindings)|set(policy["targets"]),set(),set(),{}
    def visit(name):
        require(name in allowed and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name) is not None,
                "declared proof dependency")
        require(name not in active, "acyclic original and fresh source graph")
        if name in visited:
            return
        active.add(name)
        b = policy["targets"].get(name,bindings.get(name))
        path = out/"payload"/b["source"]
        require(path.is_file() and not path.is_symlink() and digest(path) == b["source_sha256"],
                "source-matched original or fresh dependency")
        deps = parser.imports(path.read_text())
        require(deps == b["imports"], "exact declared direct imports: "+name)
        imports[name] = deps
        for dep in deps:
            if dep.startswith("P196."):
                visit(dep)
        active.remove(name)
        visited.add(name)
    require(all(d in bindings for b in bindings.values() for d in b["imports"]
                if d.startswith("P196.")), "original331 context is import-closed")
    for name in list(bindings) + policy["target_order"]:
        visit(name)
    require(visited == allowed and len(visited) == 334,
            "exact complete331 original plus three new source graph")
    expected = common.jread(common.pinned(root,policy["imports_file"],policy["imports_sha256"]))
    require(imports == expected, "independently preserved complete import map")
    ready = set(bindings)
    for name in policy["target_order"]:
        require(all(d in ready for d in imports[name] if d.startswith("P196.")),
                "strict dependency order for new sources")
        ready.add(name)
    return imports

def intake_record(policy,bindings,counts):
    return {"schema":"p196.b-finite3-original-intake.v1",
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"policy_sha256":os.environ["PINS_SHA256"],
        "accepted_inputs":331,"accepted_provenance_counts":counts,"parsed_closure_count":334,
        "fresh_source_targets":1,"full_type_assertions":15,
        "fresh_full_type_assertions":5,"reused_source_targets":2,
        "original_bfive_actions_reused":4,"original_bfive_actions_repeated":0,
        "original_bfive_mathematical_assertions":6,
        "original_w_actions_reused":4,"original_w_actions_repeated":0,
        "original_w_mathematical_assertions":4,
        "original_target_actions_reused":8,"original_target_mathematical_assertions":10,
        "definition_signature_checks":0,"new_mathematical_modules":3,
        "new_definition_support_modules":0,"stage1_target_objects_restored":0,
        "selected_original_finite8_modules":8,"original_finite8_actions_reused":32,
        "original_finite8_actions_repeated":0,"original_finite8_mathematical_assertions":19,
        "original_finite8_definition_signatures":2,"original_finite8_definition_theorem_credit":0,
        "preserved_finite8":policy["retained_finite8"],
        "preserved_stage1":policy["retained_stage1"],
        "selected_original314_modules":311,"selected_completed36_modules":11,
        "selected_external_original_modules":1,
        "authenticated_completed36_original_contracts":36,
        "authenticated_completed36_original_actions":144,
        "earlier_nine_original_actions":68,
        "external_original_fullhigh_actions":3,
        "external_original_scope":"TARGET_ONLY",
        "source_inventory":policy["source_inventory"],
        "accepted_sources_recompiled":False,"accepted_objects_replayed":False,
        "ledger_writes":False,"traces_created":False,"Lean_invocations":0,
        "new_proof_acceptance_claimed":False,"canonical_full_gate_pass":False,
        "p196_status":"UNDECIDED"}

def validate_prepared_inputs(root,out,policy):
    common = control(root,policy)
    common.scope(policy)
    old,accepted,_ = common.original_inputs(root,out,policy)
    completed,fullhigh,_,utility = helpers(root,policy,common)
    prior = completed.validate(root,out,policy,old,common)
    cfg = common.jread(common.pinned(root,policy["full_high_file"],policy["full_high_sha256"]))
    external = fullhigh.validate(root,out,cfg,original_runtime(out,policy,common),accepted,utility)
    restorer = common.load(root,CONTROL+"/restore_eight.py",
        policy["program_sha256"][CONTROL+"/restore_eight.py"],"b_finite3_original_eight_validator")
    descriptor = restorer.load_descriptor(root,common,policy)
    finite8,locations,original323 = restorer.validate_restored(
        root,out,common,policy,descriptor,utility)
    bindings,counts = selections(root,policy,common,accepted,prior,external,finite8)
    require({n:b for n,b in bindings.items() if n not in finite8} == original323 and
            digest(out/"accepted323_inputs.json") == descriptor["accepted323"]["sha256"] and
            common.jread(out/"accepted323_inputs.json") == original323,
            "unchanged complete323 original catalog within the new331 context")
    require(common.jread(out/"accepted_inputs.json") == bindings,
            "complete331 original input map unchanged")
    for name,b in bindings.items():
        for kind in ("source","object"):
            p = out/"payload"/b[kind]
            require(p.is_file() and not p.is_symlink() and digest(p) == b[kind+"_sha256"],
                    "unchanged staged original "+kind+": "+name)
    imports = parse_closure(root,out,policy,bindings,common)
    require(common.jread(out/"parsed_imports.json") == imports and
            common.jread(out/"intake.json") == intake_record(policy,bindings,counts),
            "same exact completed intake and graph")
    return bindings,counts

def fixed_inputs(out):
    result = {}
    legacy = out/"original_post17"
    names = ("accepted_inputs.json","intake.json","policy.json","original_pins.json",
             "original/manifest.json","original/verification.json",
             "original/native_replay_ledger_binding.json","original/kernel-replay-ok.json",
             "accepted_input_origin_receipt.json","parsed_imports.json",
             "original/artifact.json","original/run.json","original/job.json",
             "original/Gate12/verification.zip","original/Gate12/verification.json",
             "original/Gate12/artifact.json","original/Gate12/run.json","original/Gate12/job.json")
    for name in names:
        path = legacy/name
        require(path.is_file() and not path.is_symlink(), "original fixed evidence file")
        result[path] = digest(path)
    for directory in (legacy/"accepted_packages",legacy/"complete_resume",
                      out/"completed36",out/"full_high_original"):
        for path in directory.rglob("*"):
            require(not path.is_symlink(), "confined immutable original evidence")
            if path.is_file():
                result[path] = digest(path)
    for name in ("accepted_inputs.json","accepted323_inputs.json","intake.json","policy.json","parsed_imports.json",
                 "accepted_input_origin_receipt.json"):
        path = out/name
        require(path.is_file() and not path.is_symlink(), "complete intake receipt")
        result[path] = digest(path)
    return result

def prepare(root,out,policy_path,policy,raw):
    common = control(root,policy)
    old = common.verify(root,out,policy_path,policy)
    require(out.is_dir() and {p.name for p in out.iterdir()} == {"original_post17"},
            "fresh second stage after the unchanged original-input preparation")
    _,accepted,_ = common.original_inputs(root,out,policy)
    completed,fullhigh,reader,utility = helpers(root,policy,common)
    prior = completed.prepare(root,out,policy,old,reader,common)
    cfg = common.jread(common.pinned(root,policy["full_high_file"],policy["full_high_sha256"]))
    external = fullhigh.prepare(root,out,cfg,original_runtime(out,policy,common),accepted,reader,utility)
    restorer = common.load(root,CONTROL+"/restore_eight.py",
        policy["program_sha256"][CONTROL+"/restore_eight.py"],"b_finite3_original_eight_preparation")
    descriptor = restorer.load_descriptor(root,common,policy)
    one = common.load(root,CONTROL+"/resume_one.py",
        policy["program_sha256"][CONTROL+"/resume_one.py"],"b_finite3_original_one_preparation")
    two = common.load(root,CONTROL+"/resume_two.py",
        policy["program_sha256"][CONTROL+"/resume_two.py"],"b_finite3_original_two_preparation")
    finite8,locations,original323 = two.acquire_and_restore_context(
        root,out,common,policy,descriptor,restorer,one,reader,utility)
    bindings,counts = selections(root,policy,common,accepted,prior,external,finite8)
    require({n:b for n,b in bindings.items() if n not in finite8} == original323,
            "new staging agrees with the original accepted323 catalog")
    payload = out/"payload"
    (payload/"sources").mkdir(parents=True)
    (payload/"lib").mkdir()
    for name in policy["input_modules"]["original314"]:
        b = bindings[name]
        for kind in ("source","object"):
            common.copy_exact(out/"original_post17/payload"/b[kind],payload/b[kind],b[kind+"_sha256"])
    for name,item in prior["selected"].items():
        b = bindings[name]
        for kind in ("source","object"):
            common.copy_exact(item[kind],payload/b[kind],b[kind+"_sha256"])
    b = bindings["P196.Direct196Overflow.AZeroFullHighTrap"]
    for kind in ("source","object"):
        common.copy_exact(external[kind],payload/b[kind],b[kind+"_sha256"])
    # All eight complete original contracts have passed before any finite object is copied.
    for name in policy["input_modules"]["finite8"]:
        b = bindings[name]
        for kind in ("source","object"):
            common.copy_exact(locations[name][kind],payload/b[kind],b[kind+"_sha256"])
    common.copy_exact(out/"original_eight/prior_four/accepted_inputs.json",
                      out/"accepted323_inputs.json",descriptor["accepted323"]["sha256"])
    audits = out/"audits"
    audits.mkdir()
    for name in policy["target_order"]:
        b = policy["targets"][name]
        common.copy_exact(root/b["source_file"],payload/b["source"],b["source_sha256"])
        common.copy_exact(root/b["audit_file"],audits/(name.rsplit(".",1)[1]+".lean"),b["audit_sha256"])
        require(not (payload/b["object"]).exists(), "fresh target has no original object")
    imports = parse_closure(root,out,policy,bindings,common)
    with (out/"policy.json").open("xb") as stream:
        stream.write(raw)
    common.atomic(out/"accepted_inputs.json",bindings)
    common.atomic(out/"parsed_imports.json",imports)
    common.atomic(out/"accepted_input_origin_receipt.json",{
        "status":"EXACT_331_ORIGINAL_BINDINGS_REUSED",
        "original314_selected":policy["input_modules"]["original314"],
        "completed36_selected":policy["input_modules"]["completed36"],
        "external_selected":policy["input_modules"]["fullhigh"],
        "original_finite8_selected":policy["input_modules"]["finite8"],
        "original_finite8_origins":descriptor["original_contract_origins"],
        "original_finite8_restoration_sha256":digest(out/"original_eight/restoration.json"),
        "original323_sha256":descriptor["accepted323"]["sha256"],
        "completed36_staging_receipt_sha256":digest(out/"completed36/staging_receipt.json"),
        "fullhigh_staging_receipt":external["receipt"],
        "old_policy_sha256":common.OLD_POLICY_SHA,
        "new_compilations":0,"new_replays":0,"ledger_writes":False,"traces_created":False})
    record = intake_record(policy,bindings,counts)
    common.atomic(out/"intake.json",record)
    validate_prepared_inputs(root,out,policy)
    print(json.dumps(record,sort_keys=True),flush=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--policy",required=True)
    ap.add_argument("--out",required=True)
    args = ap.parse_args()
    root,out = Path.cwd().resolve(),Path(args.out).resolve()
    path = Path(args.policy).resolve()
    raw = path.read_bytes()
    policy = json.loads(raw)
    common = control(root,policy)
    try:
        prepare(root,out,path,policy,raw)
    except BaseException as error:
        if out.is_dir() and not out.is_symlink() and out.is_relative_to(
                Path(os.environ["RUNNER_TEMP"]).resolve()) and not out.is_relative_to(root):
            common.atomic(out/"intake_failure.json",{"status":"REJECTED","error":repr(error),
                "Lean_invocations":0,"new_proof_acceptance_claimed":False})
        raise

if __name__ == "__main__":
    main()
