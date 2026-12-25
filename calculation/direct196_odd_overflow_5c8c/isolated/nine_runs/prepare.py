#!/usr/bin/env python3
"""Stage seventeen exact accepted inputs for seventeen new modules; never rebuild an input."""
import argparse, hashlib, importlib.util, json, os, re, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
HISTORY = "original_history_native_ledger"
FOLLOWER = "original_Follower11_isolated_contract"
LOCAL = "original_Local18_isolated_contract"
CENTRE = "original_CentreLoop_isolated_contract"
SUFFIX = "original_Suffix19_isolated_contract"
COUNTS = {HISTORY:4, FOLLOWER:2, LOCAL:5, CENTRE:1, SUFFIX:5}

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
    groups = [policy[k] for k in ("required_history_modules","required_follower_modules",
                                  "required_local_modules","required_centre_modules",
                                  "required_suffix_modules")]
    require([len(x) for x in groups] == [4,2,5,1,5] and
            len(set(n for g in groups for n in g)) == 17 and
            set(n for g in groups for n in g) == set(policy["required_original_modules"]) and
            len(policy["required_original_modules"]) == 17, "exact disjoint seventeen-input scope")
    order, targets = policy["target_order"], policy["targets"]
    require(len(order) == len(set(order)) == len(targets) == 17 and set(order) == set(targets) and
            not set(order).intersection(policy["required_original_modules"]) and
            policy["new_mathematical_modules"] == order and
            policy["context_revalidation_modules"] == [], "exact seventeen fresh modules")
    endpoints = [e for n in order for e in targets[n]["endpoints"]]
    require(len(endpoints) == len(set(endpoints)) == 28 and
            all(targets[n]["endpoints"] for n in order), "twenty-eight full-type assertions across seventeen nonempty modules")
    require(set(policy["isolated_packages"]) == {"Follower11"} and
            len(policy["isolated_packages"]["Follower11"]["modules"]) ==
                len(set(policy["isolated_packages"]["Follower11"]["modules"])) == 8 and
            policy["required_follower_modules"] == [
                "P196.Direct196Overflow.AZeroFullColumns",
                "P196.Direct196Overflow.AZeroAbsorbingPair"] and
            set(policy["required_follower_modules"]).issubset(
                policy["isolated_packages"]["Follower11"]["modules"]),
            "two selected inputs from the complete original eight-contract package")
    require(policy["required_local_modules"] == [
                "P196.Direct196Overflow.AZeroBinaryTailForcing",
                "P196.Direct196Overflow.AZeroLowCarryPropagation",
                "P196.Direct196Overflow.AZeroAbsorbingHigh",
                "P196.Direct196Overflow.AZeroAbsorbingLow",
                "P196.Direct196Overflow.AZeroActualDualTrap"] and
            policy["local_carry_package"]["selected_inputs"] == policy["required_local_modules"] and
            len(policy["local_carry_package"]["modules"]) ==
                len(set(policy["local_carry_package"]["modules"])) == 18 and
            set(policy["required_local_modules"]).issubset(policy["local_carry_package"]["modules"]),
            "five selected inputs from the complete original eighteen-contract package")
    require(policy["required_centre_modules"] == [
                "P196.Direct196Overflow.AZeroLowGSmallDelay"] and
            policy["centre_loop_package"]["selected_inputs"] == policy["required_centre_modules"] and
            len(policy["centre_loop_package"]["modules"]) ==
                len(set(policy["centre_loop_package"]["modules"])) == 5 and
            set(policy["required_centre_modules"]).issubset(policy["centre_loop_package"]["modules"]),
            "one selected input from five original completed centre-loop contracts")
    require(policy["required_suffix_modules"] == [
                "P196.Direct196Overflow.AZeroHighGBinaryTail",
                "P196.Direct196Overflow.AZeroHighGTrapEntry",
                "P196.Direct196Overflow.AZeroLowGSuccessorControl",
                "P196.Direct196Overflow.AZeroLowGControlContinuation",
                "P196.Direct196Overflow.AZeroHighGTrapBoundary"] and
            policy["suffix_package"]["selected_inputs"] == policy["required_suffix_modules"] and
            len(policy["suffix_package"]["modules"]) ==
                len(set(policy["suffix_package"]["modules"])) == 19 and
            set(policy["required_suffix_modules"]).issubset(policy["suffix_package"]["modules"]),
            "five selected inputs from nineteen original completed suffix contracts")
    require(not set(policy["required_history_modules"]).intersection(
                policy["prior_acceptance"]["module_bindings"]),
            "selected History inputs have original ledger acceptance, no prior-only fallback")
    require(policy["scope"] == {
            "accepted_inputs":17,"history_inputs":4,"isolated_follower_inputs":2,
            "isolated_local_carry_inputs":5,"isolated_centre_loop_inputs":1,
            "isolated_suffix_inputs":5,
            "original_follower_package_contracts_authenticated":8,
            "original_local_carry_contracts_authenticated":18,
            "original_centre_contracts_authenticated":5,
            "original_suffix_contracts_authenticated":19,"closure_modules":34,
            "target_modules":17,"new_mathematical_modules":17,"new_mathematical_endpoints":28,
            "context_revalidation_modules":0,"context_revalidation_endpoints":0,
            "expected_full_type_audits":17,"expected_nonempty_full_type_audits":17,
            "zero_endpoint_support_import_audits":0}, "exact source and proof accounting")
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

def selected_context_compatibility(history, isolated, policy):
    roots = {"Follower11":set(policy["required_follower_modules"]),
             "Local18":set(policy["required_local_modules"]),
             "Centre5":set(policy["required_centre_modules"]),
             "Suffix19":set(policy["required_suffix_modules"])}
    allowed = set(policy["required_original_modules"])
    history_names = set(policy["required_history_modules"])
    seen, checked, owner_closures = set(),set(),{}
    def reference(name):
        require(name in allowed, "selected original dependency is declared")
        if name in history_names:
            require(name in history, "required original History row")
            row = history[name]
            return row["source_sha256"],row["olean_sha256"],row["imports"]
        owners = [label for label,names in roots.items() if name in names]
        require(len(owners) == 1, "one explicit selected isolated owner")
        pack = isolated[owners[0]]
        require(name in pack["policy"]["targets"] and name in pack["execution"]["targets"],
                "selected original native contract")
        old, leaf = pack["policy"]["targets"][name],pack["execution"]["targets"][name]
        require(old["source_sha256"] == leaf["source_sha256"], "selected original source identity")
        return old["source_sha256"],leaf["object_sha256"],old["imports"]
    for label, selected in roots.items():
        pack, visited = isolated[label],set()
        def visit(name):
            if name in visited:
                return
            expected_source,expected_object,expected_imports = reference(name)
            visited.add(name); seen.add(name)
            if name in pack["policy"]["targets"]:
                old, leaf = pack["policy"]["targets"][name],pack["execution"]["targets"][name]
                require(old["source_sha256"] == leaf["source_sha256"],
                        "original package target source identity")
                source,obj,deps = old["source_sha256"],leaf["object_sha256"],old["imports"]
            else:
                require(name in pack["inputs"], "original package dependency binding")
                old = pack["inputs"][name]
                source,obj,deps = old["source_sha256"],old["object_sha256"],old["imports"]
            require(source == expected_source and obj == expected_object and
                    [d for d in deps if d.startswith("P196.")] ==
                    [d for d in expected_imports if d.startswith("P196.")],
                    "selected original source object and recursive import context")
            if name in history_names:
                checked.add(name)
            for dep in deps:
                if dep.startswith("P196."):
                    visit(dep)
        for name in sorted(selected):
            visit(name)
        owner_closures[label] = sorted(visited)
    require(seen == allowed and len(seen) == 17 and checked == history_names,
            "exact seventeen-module accepted context")
    return {"selected_follower_inputs":sorted(roots["Follower11"]),
            "selected_local_carry_inputs":sorted(roots["Local18"]),
            "selected_centre_loop_inputs":sorted(roots["Centre5"]),
            "selected_suffix_inputs":sorted(roots["Suffix19"]),
            "original_follower_contracts_authenticated":8,
            "original_local_carry_contracts_authenticated":18,
            "original_centre_contracts_authenticated":5,
            "original_suffix_contracts_authenticated":19,
            "selected_closure":sorted(seen),"original_context_closures":owner_closures,
            "identical_history_dependencies":sorted(checked),
            "context_revalidation_modules":[],"new_context_verification_required":False}

def canonical_packages(root, out, policy, arch, helper, reader, create):
    cfg, folder = policy["original"], out/"original"
    base = "https://api.github.com/repos/"+policy["repository"]
    if create:
        pack = arch.fetch_original(root,folder,cfg,reader,helper,base,False)
    else:
        archive = folder/"dependencies.zip"
        require(archive.is_file() and not archive.is_symlink() and
                archive.stat().st_size == cfg["artifact_bytes"] and digest(archive) == cfg["zip_sha256"],
                "unchanged complete original History ZIP")
        pins = {k:cfg[k] for k in ("repository","artifact_id","artifact_name","source_commit",
                "run_id","run_attempt","zip_sha256","report_sha256","selected_modules",
                "protected_sha256","manifest_sha256","binding_sha256","ledger_sha256")}
        with zipfile.ZipFile(archive) as z:
            for filename in ("manifest.json","verification.json",
                             "native_replay_ledger_binding.json","kernel-replay-ok.json"):
                require((folder/filename).read_bytes() == z.read(filename), "original History metadata")
        _unused,ledger_bytes,validation = reader.validate(archive,pins,root)
        manifest = json.loads((folder/"manifest.json").read_bytes())
        pack = {"archive":archive,"pins":pins,"validation":validation,"manifest":manifest,
                "report":json.loads((folder/"verification.json").read_bytes()),
                "ledger":json.loads(ledger_bytes),"rows":{r["module"]:r for r in manifest["modules"]}}
    require(pack["validation"]["dependency_modules"] == 289 and
            pack["validation"]["checked_files"] == 867, "complete original History archive")
    require(all(n in pack["ledger"] and n not in policy["prior_acceptance"]["module_bindings"]
                for n in policy["required_history_modules"]), "four genuine original ledger bindings")
    return {"History":pack}, None

def build_bindings(policy, canon, prior, isolated, arch, helper):
    bindings, origins, counts = {},{},dict.fromkeys(COUNTS,0)
    pack = canon["History"]
    with zipfile.ZipFile(pack["archive"]) as z:
        for name in policy["required_history_modules"]:
            row = pack["rows"][name]
            require(name in pack["ledger"] and name not in policy["prior_acceptance"]["module_bindings"],
                    "selected original ledger-only input")
            origin = helper.acceptance_source(name,row,pack["ledger"],prior,policy)
            require(origin == HISTORY, "original History acceptance only")
            helper.replay_key_from_archive(z,row,policy["runtime"]["toolchain"])
            counts[origin] += 1
            stem = name.replace(".","/")
            bindings[name] = {"source":"sources/"+stem+".lean","object":"lib/"+stem+".olean",
                "source_sha256":row["source_sha256"],"object_sha256":row["olean_sha256"],
                "imports":row["imports"],"original_stored_kernel_key":row["computed_kernel_key"],
                "acceptance_source":origin,"original_proof_report_sha256":policy["original"]["report_sha256"],
                "new_compilation":False,"new_replay":False}
            origins[name] = ("canonical","History",row)
    original_packages = {"Follower11":policy["isolated_packages"]["Follower11"],
                         "Local18":policy["local_carry_package"],
                         "Centre5":policy["centre_loop_package"],
                         "Suffix19":policy["suffix_package"]}
    for label,key,origin in (("Follower11","required_follower_modules",FOLLOWER),
                             ("Local18","required_local_modules",LOCAL),
                             ("Centre5","required_centre_modules",CENTRE),
                             ("Suffix19","required_suffix_modules",SUFFIX)):
        pack = isolated[label]
        cfg = original_packages[label]
        for name in policy[key]:
            old, leaf = pack["policy"]["targets"][name],pack["execution"]["targets"][name]
            require(name not in bindings, "disjoint original input")
            bindings[name] = {"source":old["source"],"object":old["object"],
                "source_sha256":leaf["source_sha256"],"object_sha256":leaf["object_sha256"],
                "imports":old["imports"],"acceptance_source":origin,
                "original_proof_report_sha256":cfg["original_execution_sha256"],
                "original_target_receipt_sha256":leaf["receipt_sha256"],
                "original_full_type_audit_sha256":leaf["full_type_audit_sha256"],
                "new_compilation":False,"new_replay":False}
            origins[name] = ("isolated",label,old)
            counts[origin] += 1
    require(counts == COUNTS and set(bindings) == set(policy["required_original_modules"]),
            "exact four-plus-two-plus-five-plus-one-plus-five original input accounting")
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
    require(visited == allowed and len(visited) == 34, "protected parser exact34 closure")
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
    isolated = packages.prepare_packages(root,out,policy,arch,reader,create)
    localpath = policy["local_carry_helper_path"]
    local = load_module(root/localpath,policy["program_sha256"][localpath],"original_local18_contracts")
    isolated["Local18"] = local.prepare(root,out,policy,arch,reader,packages,create)
    centrepath = policy["centre_loop_helper_path"]
    centre = load_module(root/centrepath,policy["program_sha256"][centrepath],
                         "original_centre5_contracts")
    isolated["Centre5"] = centre.prepare(root,out,policy,arch,reader,packages,create)
    suffixpath = policy["suffix_helper_path"]
    suffix = load_module(root/suffixpath,policy["program_sha256"][suffixpath],
                         "original_suffix19_contracts")
    isolated["Suffix19"] = suffix.prepare(root,out,policy,arch,reader,packages,create)
    compatible = selected_context_compatibility(canonical["History"]["rows"],isolated,policy)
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
            "complete original seventeen-input map unchanged")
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
            receipt["accepted_inputs"] == 17 and receipt["parsed_closure_count"] == 34 and
            receipt["new_mathematical_targets"] == 17 and receipt["new_mathematical_endpoints"] == 28,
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
        pack = isolated[label]
        b,source_root = bindings[name],pack.get("directories",{}).get(name,pack["directory"])/"payload"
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
    atomic(out/"parsed_imports.json",imports)
    atomic(out/"accepted_input_origin_receipt.json",{
        "status":"EXACT_ORIGINAL_HISTORY_FOLLOWER_LOCAL18_CENTRE_AND_SUFFIX_RECORDS_REUSED",
        "history_source_commit":policy["original"]["source_commit"],
        "history_run_id":policy["original"]["run_id"],
        "history_report_sha256":policy["original"]["report_sha256"],
        "history_module_count":4,"follower_module_count":2,"local_carry_module_count":5,
        "centre_loop_module_count":1,"suffix_module_count":5,
        "authenticated_original_follower_contracts":8,"authenticated_original_local_carry_contracts":18,
        "authenticated_original_centre_contracts":5,"authenticated_original_suffix_contracts":19,
        "new_replay":False,"ledger_writes":False,
        "replay_keys_checked_from_original_bytes":4})
    receipt = {"schema":"p196.nine-runs.original-isolated-intake.v1",
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"policy_sha256":sha(policy_raw),
        "original_validations":{k:p["validation"] for k,p in canonical.items()},
        "original_pins":canonical["History"]["pins"],
        "context_compatibility":compatible,"accepted_provenance_counts":counts,
        "accepted_inputs":17,"parsed_closure_count":34,"new_mathematical_targets":17,
        "new_mathematical_endpoints":28,"context_revalidation_targets":0,
        "original_isolated_contracts":{k:{"modules":cfg["modules"],
             "selected_inputs":policy[{"Follower11":"required_follower_modules",
                                       "Local18":"required_local_modules",
                                       "Centre5":"required_centre_modules",
                                       "Suffix19":"required_suffix_modules"}[k]],
             "original_run":cfg["original"]["run_id"],
             "original_execution_sha256":cfg["original_execution_sha256"],
             "repeated_native_actions":0} for k,cfg in
             dict(policy["isolated_packages"],Local18=policy["local_carry_package"],
                  Centre5=policy["centre_loop_package"],Suffix19=policy["suffix_package"]).items()},
        "protected_parser_executed":True,"all_original_canonical_files_validated":867,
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
