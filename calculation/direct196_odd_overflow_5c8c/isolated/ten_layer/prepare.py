#!/usr/bin/env python3
"""Stage the exact303 accepted inputs for seven new modules; never rebuild an input."""
import argparse, hashlib, importlib.util, json, os, re, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
HISTORY = "original_history_native_ledger"
PRIOR = "original_Gate12_official_report"
GLOBAL = "original_Global2_official_report"
CORE = "original_Core4_isolated_contract"
FOLLOWER = "original_Follower11_isolated_contract"
COUNTS = {HISTORY:218, PRIOR:69, GLOBAL:4, CORE:4, FOLLOWER:8}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def atomic(path, value):
    temp = path.with_name(path.name+".tmp")
    temp.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n")
    temp.replace(path)

def load_module(path, wanted, label):
    require(path.is_file() and not path.is_symlink() and digest(path) == wanted,
            "pinned program: "+str(path))
    spec = importlib.util.spec_from_file_location(label,path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def validate_scope(policy):
    groups = [policy[k] for k in ("required_history_modules","required_global_modules",
              "required_core_modules","required_follower_modules")]
    require([len(x) for x in groups] == [287,4,4,8] and
            len(set(n for g in groups for n in g)) == 303 and
            set(n for g in groups for n in g) == set(policy["required_original_modules"]) and
            len(policy["required_original_modules"]) == 303, "exact disjoint303 input scope")
    order, targets = policy["target_order"], policy["targets"]
    require(len(order) == len(set(order)) == len(targets) == 7 and set(order) == set(targets) and
            not set(order).intersection(policy["required_original_modules"]) and
            policy["new_mathematical_modules"] == order and
            policy["context_revalidation_modules"] == [], "exact seven fresh modules")
    endpoints = [e for n in order for e in targets[n]["endpoints"]]
    require(len(endpoints) == len(set(endpoints)) == 12 and
            [n for n in order if not targets[n]["endpoints"]] ==
                ["P196.Direct196Overflow.AZeroTenLayerData"], "twelve assertions plus one data module")
    require(set(policy["isolated_packages"]) == {"Core4","Follower11"} and
            policy["isolated_packages"]["Core4"]["modules"] == policy["required_core_modules"] and
            policy["isolated_packages"]["Follower11"]["modules"] == policy["required_follower_modules"],
            "exact original isolated packages")
    require(policy["limits"] == {"threads":1,"cpu_affinity_count":1,
            "address_space_bytes":8589934592,"proof_action_cpu_seconds":1200,
            "proof_action_wall_seconds":1200,"workflow_timeout_minutes":40}, "unchanged limits")

def helpers(root, policy):
    archpath = policy["original_archive_helper_path"]
    arch = load_module(root/archpath,policy["program_sha256"][archpath],"unchanged_follower_original_reader")
    oldpath = policy["provenance_helper_path"]
    helper = load_module(root/oldpath,policy["program_sha256"][oldpath],"unchanged_88a7_provenance")
    reader = load_module(root/policy["original"]["reader_path"],policy["original"]["reader_sha256"],
                         "unchanged_b273_validator")
    ppath = policy["package_helper_path"]
    packages = load_module(root/ppath,policy["program_sha256"][ppath],"fixed_original_packages")
    return arch,helper,reader,packages

def global_compatibility(history, glob, policy):
    changes = {}
    for name in policy["required_history_modules"]:
        if name in glob and glob[name]["source_sha256"] != history[name]["source_sha256"]:
            changes[name] = {"global":glob[name]["source_sha256"],"history":history[name]["source_sha256"]}
    require(changes == policy["intentional_dependency_source_changes"], "declared original source contexts")
    roots, seen, checked = set(policy["required_global_modules"]),set(),[]
    def visit(name):
        if name in seen:
            return
        require(name in glob, "original Global dependency")
        seen.add(name)
        g = glob[name]
        if name not in roots:
            require(name in policy["required_history_modules"], "accepted independent Global dependency")
            h = history[name]
            require(g["source_sha256"] == h["source_sha256"] and
                    g["olean_sha256"] == h["olean_sha256"] and
                    g["computed_kernel_key"] == h["computed_kernel_key"],
                    "unchanged complete independent Global context")
            checked.append(name)
        for dep in g["imports"]:
            if dep.startswith("P196."):
                visit(dep)
    for name in sorted(roots):
        visit(name)
    require(sorted(seen) == policy["global_independent_closure"] and len(seen) == 5 and
            checked == ["P196.Foundations.LychrelDigitSums"],
            "four independent Global inputs and one unchanged Foundation")
    return {"independent_closure":sorted(seen),"identical_history_dependencies":checked,
            "intentional_source_changes":changes,"context_revalidation_modules":[],
            "new_context_verification_required":False}

def canonical_packages(root, out, policy, arch, helper, reader, create):
    base = "https://api.github.com/repos/"+policy["repository"]
    packs = {}
    for label,cfg,folder,is_global in (
            ("History",policy["original"],out/"original",False),
            ("Global2",policy["global_original"],out/"original/Global2",True)):
        if create:
            pack = arch.fetch_original(root,folder,cfg,reader,helper,base,is_global)
        else:
            archive = folder/"dependencies.zip"
            require(archive.is_file() and not archive.is_symlink() and
                    archive.stat().st_size == cfg["artifact_bytes"] and digest(archive) == cfg["zip_sha256"],
                    "unchanged original canonical ZIP")
            pins = {k:cfg[k] for k in ("repository","artifact_id","artifact_name","source_commit",
                    "run_id","run_attempt","zip_sha256","report_sha256","selected_modules",
                    "protected_sha256","manifest_sha256","binding_sha256","ledger_sha256")}
            with zipfile.ZipFile(archive) as z:
                for filename in ("manifest.json","verification.json",
                                 "native_replay_ledger_binding.json","kernel-replay-ok.json"):
                    require((folder/filename).read_bytes() == z.read(filename), "original canonical metadata")
            view = folder/"original_source_validation_view" if is_global else root
            _unused,ledger_bytes,validation = reader.validate(archive,pins,view)
            manifest = json.loads((folder/"manifest.json").read_bytes())
            pack = {"archive":archive,"pins":pins,"validation":validation,"manifest":manifest,
                    "report":json.loads((folder/"verification.json").read_bytes()),
                    "ledger":json.loads(ledger_bytes),"rows":{r["module"]:r for r in manifest["modules"]}}
        packs[label] = pack
    require(packs["History"]["validation"]["dependency_modules"] == 289 and
            packs["History"]["validation"]["checked_files"] == 867 and
            packs["Global2"]["validation"]["dependency_modules"] == 167 and
            packs["Global2"]["validation"]["checked_files"] == 501, "both complete original canonical archives")
    prior = helper.fetch_prior_report(out/"original",policy,reader,base) if create else helper.read_prior_report(out/"original",policy)
    require(set(policy["prior_acceptance"]["module_bindings"]) ==
            {n for n in policy["required_history_modules"] if n not in packs["History"]["ledger"]} and
            len(policy["prior_acceptance"]["module_bindings"]) == 69, "exact original69 prior records")
    return packs,prior

def build_bindings(policy, canon, prior, isolated, arch, helper):
    bindings, origins, counts = {},{},dict.fromkeys(COUNTS,0)
    for label,names in (("History",policy["required_history_modules"]),
                        ("Global2",policy["required_global_modules"])):
        pack = canon[label]
        with zipfile.ZipFile(pack["archive"]) as z:
            for name in names:
                row = pack["rows"][name]
                origin = (arch.global_acceptance_source(name,row,pack["ledger"],pack["report"],policy)
                          if label=="Global2" else
                          helper.acceptance_source(name,row,pack["ledger"],prior,policy))
                helper.replay_key_from_archive(z,row,policy["runtime"]["toolchain"])
                counts[origin] += 1
                stem = name.replace(".","/")
                report_hash = (policy["global_original"]["report_sha256"] if label=="Global2" else
                    policy["prior_acceptance"]["report_sha256"] if origin==PRIOR else policy["original"]["report_sha256"])
                bindings[name] = {"source":"sources/"+stem+".lean","object":"lib/"+stem+".olean",
                    "source_sha256":row["source_sha256"],"object_sha256":row["olean_sha256"],
                    "imports":row["imports"],"original_stored_kernel_key":row["computed_kernel_key"],
                    "acceptance_source":origin,"original_proof_report_sha256":report_hash,
                    "new_compilation":False,"new_replay":False}
                origins[name] = ("canonical",label,row)
    for label,pack in isolated.items():
        origin = CORE if label=="Core4" else FOLLOWER
        for name in policy["isolated_packages"][label]["modules"]:
            old, leaf = pack["policy"]["targets"][name],pack["execution"]["targets"][name]
            require(name not in bindings, "disjoint original input")
            bindings[name] = {"source":old["source"],"object":old["object"],
                "source_sha256":leaf["source_sha256"],"object_sha256":leaf["object_sha256"],
                "imports":old["imports"],"acceptance_source":origin,
                "original_proof_report_sha256":policy["isolated_packages"][label]["original_execution_sha256"],
                "original_target_receipt_sha256":leaf["receipt_sha256"],
                "original_full_type_audit_sha256":leaf["full_type_audit_sha256"],
                "new_compilation":False,"new_replay":False}
            origins[name] = ("isolated",label,old)
            counts[origin] += 1
    require(counts == COUNTS and set(bindings) == set(policy["required_original_modules"]),
            "exact218+69+4+4+8 original input accounting")
    for label,pack in isolated.items():
        for name,old in pack["inputs"].items():
            require(name in bindings and old["source_sha256"] == bindings[name]["source_sha256"] and
                    old["object_sha256"] == bindings[name]["object_sha256"] and
                    [d for d in old["imports"] if d.startswith("P196.")] ==
                    [d for d in bindings[name]["imports"] if d.startswith("P196.")],
                    "original isolated input context matches current exact accepted objects")
    return bindings,origins,counts

def parse_closure(root, policy, bindings, helper, parser):
    visited, imports = set(),{}
    allowed = set(bindings).union(policy["targets"])
    def visit(name):
        if name in visited:
            return
        require(name in allowed and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name) is not None,
                "declared source-matched proof dependency")
        visited.add(name)
        b = policy["targets"].get(name,bindings.get(name))
        raw = helper.current_bytes(root,"lean/"+name.replace(".","/")+".lean",b["source_sha256"])
        deps = parser.imports(raw.decode("utf-8"))
        if name in bindings:
            require([d for d in deps if d.startswith("P196.")] ==
                    [d for d in b["imports"] if d.startswith("P196.")],
                    "original accepted import binding")
            b["imports"] = deps
        else:
            require(deps == b["imports"], "exact new target imports")
        imports[name] = deps
        for dep in deps:
            if dep.startswith("P196."):
                visit(dep)
    for name in policy["target_order"]:
        visit(name)
    require(visited == allowed and len(visited) == 310, "protected parser exact310 closure")
    ready = set(bindings)
    for name in policy["target_order"]:
        require(all(d in ready for d in imports[name] if d.startswith("P196.")),
                "verified new target dependency order")
        ready.add(name)
    return imports

def inspect_inputs(root, out, policy, create):
    validate_scope(policy)
    arch,helper,reader,packages = helpers(root,policy)
    for path,wanted in policy["program_sha256"].items():
        helper.current_bytes(root,path,wanted)
    for path,wanted in policy["original"]["protected_sha256"].items():
        helper.current_bytes(root,path,wanted)
    canonical,prior = canonical_packages(root,out,policy,arch,helper,reader,create)
    compatible = global_compatibility(canonical["History"]["rows"],canonical["Global2"]["rows"],policy)
    isolated = packages.prepare_packages(root,out,policy,arch,reader,create)
    bindings,origins,counts = build_bindings(policy,canonical,prior,isolated,arch,helper)
    parser = load_module(root/"tools/lean_source.py",
                         policy["original"]["protected_sha256"]["tools/lean_source.py"],
                         "unchanged_95d3_import_parser")
    imports = parse_closure(root,policy,bindings,helper,parser)
    return bindings,origins,counts,canonical,isolated,compatible,imports,helper

def validate_prepared_inputs(root, out, policy):
    bindings,origins,counts,canonical,isolated,compatible,imports,helper = inspect_inputs(root,out,policy,False)
    accepted = json.loads((out/"accepted_inputs.json").read_bytes())
    require(accepted == bindings and json.loads((out/"parsed_imports.json").read_bytes()) == imports,
            "complete original303 input map unchanged")
    for name,b in bindings.items():
        source,obj = out/"payload"/b["source"],out/"payload"/b["object"]
        require(source.is_file() and obj.is_file() and not source.is_symlink() and not obj.is_symlink() and
                digest(source) == b["source_sha256"] and digest(obj) == b["object_sha256"],
                "same staged accepted source/object")
    receipt = json.loads((out/"intake.json").read_bytes())
    require(receipt["status"] == "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN" and
            receipt["source_commit"] == os.environ["GITHUB_SHA"] and
            receipt["policy_sha256"] == os.environ["PINS_SHA256"] and
            receipt["accepted_provenance_counts"] == counts and
            receipt["context_compatibility"] == compatible and
            receipt["accepted_inputs"] == 303 and receipt["parsed_closure_count"] == 310 and
            receipt["new_mathematical_targets"] == 7 and receipt["new_mathematical_endpoints"] == 12,
            "same successful exact preparation")
    return accepted,counts

def copy_original(path, dest, wanted):
    require(path.is_file() and not path.is_symlink() and digest(path) == wanted and not dest.exists(),
            "exact original input before copy")
    dest.parent.mkdir(parents=True,exist_ok=True)
    with path.open("rb") as source,dest.open("xb") as target:
        for block in iter(lambda:source.read(1048576),b""):
            target.write(block)
    require(digest(dest) == wanted and digest(path) == wanted, "same original bytes after copy")
    dest.chmod(0o444)

def prepare(root, out, policy, policy_raw):
    require(os.environ["GITHUB_REPOSITORY"] == policy["repository"] and
            os.environ["GITHUB_REF_NAME"] == policy["branch"] and
            os.environ["GITHUB_RUN_ATTEMPT"] == "1" and
            sha(policy_raw) == os.environ["PINS_SHA256"], "exact frozen workflow")
    bindings,origins,counts,canonical,isolated,compatible,imports,helper = inspect_inputs(root,out,policy,True)
    payload = out/"payload"
    (payload/"sources").mkdir(parents=True)
    (payload/"lib").mkdir()
    for label,pack in canonical.items():
        with zipfile.ZipFile(pack["archive"]) as z:
            for name,(kind,owner,row) in origins.items():
                if kind != "canonical" or owner != label:
                    continue
                b,stem = bindings[name],"lean/"+name.replace(".","/")
                files = {x["path"]:x for x in row["files"]}
                require(set(files) == {stem+ext for ext in (".lean",".olean",".trace")},
                        "complete original canonical triple")
                helper.copy_member(z,stem+".lean",files[stem+".lean"],payload/b["source"])
                helper.copy_member(z,stem+".olean",files[stem+".olean"],payload/b["object"])
    for name,(kind,label,old) in origins.items():
        if kind != "isolated":
            continue
        b,source_root = bindings[name],isolated[label]["directory"]/"payload"
        copy_original(source_root/old["source"],payload/b["source"],b["source_sha256"])
        copy_original(source_root/old["object"],payload/b["object"],b["object_sha256"])
    audits = out/"audits"
    audits.mkdir()
    for name in policy["target_order"]:
        t = policy["targets"][name]
        raw = helper.current_bytes(root,t["source_file"],t["source_sha256"])
        dest = payload/t["source"]
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(raw)
        dest.chmod(0o444)
        require(not (payload/t["object"]).exists(), "new target has no reused object")
        audit = helper.current_bytes(root,t["audit_file"],t["audit_sha256"])
        (audits/(name.rsplit(".",1)[1]+".lean")).write_bytes(audit)
    (out/"policy.json").write_bytes(policy_raw)
    atomic(out/"accepted_inputs.json",bindings)
    atomic(out/"original_pins.json",canonical["History"]["pins"])
    atomic(out/"global_original_pins.json",canonical["Global2"]["pins"])
    atomic(out/"parsed_imports.json",imports)
    atomic(out/"prior_acceptance_receipt.json",{
        "status":"EXACT_ORIGINAL_GATE12_PROOF_RECORDS_REUSED",
        "source_commit":policy["prior_acceptance"]["source_commit"],
        "run_id":policy["prior_acceptance"]["run_id"],
        "report_sha256":policy["prior_acceptance"]["report_sha256"],
        "module_count":69,"new_replay":False,"ledger_writes":False,
        "replay_keys_checked_from_original_bytes":291})
    receipt = {"schema":"p196.ten-layer.original-isolated-intake.v1",
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"policy_sha256":sha(policy_raw),
        "original_validations":{k:p["validation"] for k,p in canonical.items()},
        "original_pins":canonical["History"]["pins"],"global_original_pins":canonical["Global2"]["pins"],
        "context_compatibility":compatible,"accepted_provenance_counts":counts,
        "accepted_inputs":303,"parsed_closure_count":310,"new_mathematical_targets":7,
        "new_mathematical_endpoints":12,"context_revalidation_targets":0,
        "original_isolated_contracts":{k:{"modules":policy["isolated_packages"][k]["modules"],
             "original_run":policy["isolated_packages"][k]["original"]["run_id"],
             "original_execution_sha256":policy["isolated_packages"][k]["original_execution_sha256"],
             "repeated_native_actions":0} for k in isolated},
        "protected_parser_executed":True,"all_original_canonical_files_validated":1368,
        "original_ledger_entries_created":False,"traces_created":False,
        "auxiliaries_required":False,"cache_writes":False,"Lean_invocations":0,
        "new_proof_acceptance_claimed":False}
    atomic(out/"intake.json",receipt)
    validate_prepared_inputs(root,out,policy)
    print(json.dumps(receipt,sort_keys=True),flush=True)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--policy",required=True)
    ap.add_argument("--out",required=True)
    args = ap.parse_args()
    root,out = Path.cwd().resolve(),Path(args.out).resolve()
    require(out.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()) and
            not out.is_relative_to(root) and not out.exists(), "fresh isolated destination")
    out.mkdir()
    raw = Path(args.policy).read_bytes()
    try:
        prepare(root,out,json.loads(raw),raw)
    except BaseException as error:
        atomic(out/"intake_failure.json",{"status":"REJECTED","error":repr(error),
                "Lean_invocations":0,"new_proof_acceptance_claimed":False})
        raise

if __name__ == "__main__":
    main()
