#!/usr/bin/env python3
"""Authenticate History and Global originals; stage only the exact169-module proof closure."""
import argparse, hashlib, importlib.util, json, os, re, sys, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
CHUNK = 1024 * 1024
HISTORY_ORIGIN = "original_history_native_ledger"
PRIOR_ORIGIN = "original_Gate12_official_report"
GLOBAL_ORIGIN = "original_Global2_official_report"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            h.update(block)
    return h.hexdigest()

def atomic(path, value):
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temp.replace(path)

def load_module(path, wanted, name):
    require(path.is_file() and not path.is_symlink() and digest(path) == wanted,
            "pinned Python input: " + str(path))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def provenance_helper(root, policy):
    relative = policy["provenance_helper_path"]
    return load_module(root / relative, policy["program_sha256"][relative],
                       "unchanged_88a7_original_provenance")

def validate_scope(policy):
    targets, order = policy["targets"], policy["target_order"]
    new, context = policy["new_mathematical_modules"], policy["context_revalidation_modules"]
    history, glob = policy["required_history_modules"], policy["required_global_modules"]
    require(len(new) == len(set(new)) == 6 and len(context) == len(set(context)) == 2
            and not set(new).intersection(context), "exact6 new plus2 context targets")
    require(len(order) == len(set(order)) == len(targets) == 8
            and set(order) == set(targets) == set(new).union(context)
            and order[:2] == context, "exact ordered8 targets")
    require(sum(len(targets[n]["endpoints"]) for n in new) == 12
            and sum(len(targets[n]["endpoints"]) for n in context) == 5,
            "exact12 new plus5 context endpoints")
    endpoints = [e for t in targets.values() for e in t["endpoints"]]
    require(len(endpoints) == len(set(endpoints)) == 17, "unique exact17 endpoints")
    require(len(history) == len(set(history)) == 159 and len(glob) == len(set(glob)) == 2
            and not set(history).intersection(glob)
            and set(policy["required_original_modules"]) == set(history).union(glob)
            and len(policy["required_original_modules"]) == 161
            and not set(targets).intersection(policy["required_original_modules"]),
            "exact161 original inputs")
    for n in new:
        require(targets[n]["verification_role"] == "NEW_MATHEMATICAL_SOURCE",
                "new mathematical role")
    for n in context:
        require(targets[n]["verification_role"] ==
                "SOURCE_CONTEXT_REVALIDATION_NO_NEW_MATHEMATICAL_CREDIT", "context role")

def global_acceptance_source(name, row, ledger, report, policy):
    require(name in policy["required_global_modules"], "undeclared Global reuse")
    pin = policy["global_reuse_bindings"][name]
    trace = next(item for item in row["files"] if item["path"].endswith(".trace"))
    require(row["source_matches_report"] is True
            and row["selected_by_report"] is True
            and row["current_gate_kernel_acceptance"] is True,
            "original selected Global acceptance: " + name)
    require(pin["source_sha256"] == row["source_sha256"]
            and pin["object_sha256"] == row["olean_sha256"]
            and pin["trace_sha256"] == trace["sha256"]
            and pin["kernel_key"] == row["computed_kernel_key"]
            and pin["imports"] == row["imports"], "pinned original Global binding: " + name)
    require(report["source_modules_sha256"].get(name) == row["source_sha256"]
            and report["phases"]["kernel_replay"]["accepted_module_keys"].get(name)
                == row["computed_kernel_key"]
            and ledger.get(name) == row["computed_kernel_key"],
            "original Global report/ledger disagreement: " + name)
    return GLOBAL_ORIGIN

def global_context_compatibility(history_rows, global_rows, policy):
    actual_changes = {}
    for name in policy["required_history_modules"]:
        if name in global_rows and global_rows[name]["source_sha256"] != history_rows[name]["source_sha256"]:
            actual_changes[name] = {
                "global": global_rows[name]["source_sha256"],
                "history": history_rows[name]["source_sha256"]}
    require(actual_changes == policy["intentional_dependency_source_changes"],
            "undeclared original dependency source change")
    roots = set(policy["required_global_modules"])
    history = set(policy["required_history_modules"])
    seen, checked = set(), []
    def visit(name):
        if name in seen:
            return
        require(name in global_rows, "missing original Global dependency")
        seen.add(name)
        g = global_rows[name]
        if name not in roots:
            require(name in history, "unaccepted dependency of reusable Global input")
            h = history_rows[name]
            require(g["source_sha256"] == h["source_sha256"]
                    and g["olean_sha256"] == h["olean_sha256"]
                    and g["computed_kernel_key"] == h["computed_kernel_key"],
                    "Global reusable input has a changed dependency context: " + name)
            checked.append(name)
        for dep in g["imports"]:
            if dep.startswith("P196."):
                visit(dep)
    for name in sorted(roots):
        visit(name)
    require(sorted(seen) == policy["global_independent_closure"]
            and len(seen) == 3 and len(checked) == 1,
            "exact two Global helpers and one identical Foundation")
    for name in policy["context_revalidation_modules"]:
        require(policy["targets"][name]["source_sha256"] == global_rows[name]["source_sha256"],
                "context revalidation must retain original mathematical source")
    return {"independent_closure": sorted(seen), "identical_history_dependencies": sorted(checked),
            "intentional_source_changes": actual_changes,
            "context_revalidation_modules": policy["context_revalidation_modules"],
            "context_revalidation_new_mathematical_credit": False}

def fetch_original(root, folder, cfg, reader, helper, base, archive_view):
    folder.mkdir()
    for name, suffix in (("artifact.json", "/actions/artifacts/" + str(cfg["artifact_id"])),
                         ("run.json", "/actions/runs/" + str(cfg["run_id"])),
                         ("job.json", "/actions/jobs/" + str(cfg["job_id"]))):
        (folder / name).write_bytes(reader.get(base + suffix))
    a = json.loads((folder / "artifact.json").read_bytes())
    r = json.loads((folder / "run.json").read_bytes())
    j = json.loads((folder / "job.json").read_bytes())
    require(a["id"] == cfg["artifact_id"] and a["name"] == cfg["artifact_name"]
            and not a["expired"] and a["size_in_bytes"] == cfg["artifact_bytes"]
            and a["digest"] == "sha256:" + cfg["zip_sha256"]
            and a["workflow_run"]["id"] == cfg["run_id"]
            and a["workflow_run"]["head_sha"] == cfg["source_commit"], "original artifact identity")
    require(r["id"] == cfg["run_id"] and r["head_sha"] == cfg["source_commit"]
            and r["status"] == "completed" and r["conclusion"] == "success"
            and r["run_attempt"] == 1, "original accepted run")
    require(j["id"] == cfg["job_id"] and j["run_id"] == cfg["run_id"]
            and j["status"] == "completed" and j["conclusion"] == "success",
            "original accepted job")
    raw = reader.get(base + "/actions/artifacts/" + str(cfg["artifact_id"]) + "/zip")
    require(len(raw) == cfg["artifact_bytes"] and sha(raw) == cfg["zip_sha256"],
            "complete original ZIP")
    archive = folder / "dependencies.zip"
    archive.write_bytes(raw)
    del raw
    pins = {k: cfg[k] for k in ("repository", "artifact_id", "artifact_name",
            "source_commit", "run_id", "run_attempt", "zip_sha256", "report_sha256",
            "selected_modules", "protected_sha256", "manifest_sha256",
            "binding_sha256", "ledger_sha256")}
    with zipfile.ZipFile(archive) as z:
        infos = z.infolist()
        require(len(infos) <= 10000 and len(infos) == len(set(z.namelist()))
                and sum(i.file_size for i in infos) <= 1073741824
                and all(i.file_size <= 268435456 for i in infos), "bounded original archive")
        for name, field in (("manifest.json", "manifest_sha256"),
                            ("verification.json", "report_sha256"),
                            ("native_replay_ledger_binding.json", "binding_sha256"),
                            ("kernel-replay-ok.json", "ledger_sha256")):
            require(z.getinfo(name).file_size <= 2097152, "bounded original metadata")
            raw = z.read(name)
            require(sha(raw) == pins[field], "pinned original metadata: " + name)
            (folder / name).write_bytes(raw)
        manifest = json.loads((folder / "manifest.json").read_bytes())
        view = root
        if archive_view:
            view = folder / "original_source_validation_view"
            view.mkdir()
            for relative, wanted in cfg["protected_sha256"].items():
                raw = helper.current_bytes(root, relative, wanted)
                dest = view / relative
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(raw)
                dest.chmod(0o444)
            for row in manifest["modules"]:
                name = row["module"]
                require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", name) is not None,
                        "original Global module name")
                stem = "lean/" + name.replace(".", "/")
                files = {item["path"]: item for item in row["files"]}
                require(set(files) == {stem+ext for ext in (".lean", ".olean", ".trace")},
                        "original Global complete triple")
                helper.copy_member(z, stem+".lean", files[stem+".lean"], view/(stem+".lean"))
    _unused, ledger_bytes, validation = reader.validate(archive, pins, view)
    report = json.loads((folder / "verification.json").read_bytes())
    require(validation["dependency_modules"] == cfg["dependency_modules"]
            and validation["checked_files"] == 3*cfg["dependency_modules"]
            and sum(len(a["requested"]) for a in report["endpoint_audits"].values())
                == cfg["endpoint_count"], "exact original closure and endpoint scope")
    require(report["toolchain"] == cfg["toolchain"]
            and report["verification_script_sha256"] == cfg["protected_sha256"]["tools/verify.py"]
            and report["verification_support_sha256"]["lean_source.py"]
                == cfg["protected_sha256"]["tools/lean_source.py"], "original protected proof context")
    require((folder/"kernel-replay-ok.json").read_bytes() == ledger_bytes,
            "original native ledger remains byte-identical")
    return {"archive": archive, "pins": pins, "validation": validation,
            "manifest": manifest, "report": report, "ledger": json.loads(ledger_bytes),
            "rows": {row["module"]: row for row in manifest["modules"]}}

def validate_prepared_inputs(root, out, policy):
    validate_scope(policy)
    helper = provenance_helper(root, policy)
    reader = load_module(root/policy["original"]["reader_path"],
                         policy["original"]["reader_sha256"], "unchanged_b273_reader")
    packs = {}
    for label, cfg, folder, view in (
            ("History", policy["original"], out/"original", root),
            ("Global2", policy["global_original"], out/"original/Global2",
             out/"original/Global2/original_source_validation_view")):
        archive = folder/"dependencies.zip"
        require(archive.stat().st_size == cfg["artifact_bytes"]
                and digest(archive) == cfg["zip_sha256"], "unchanged original archive: "+label)
        pins = {k: cfg[k] for k in ("repository", "artifact_id", "artifact_name",
                "source_commit", "run_id", "run_attempt", "zip_sha256", "report_sha256",
                "selected_modules", "protected_sha256", "manifest_sha256",
                "binding_sha256", "ledger_sha256")}
        with zipfile.ZipFile(archive) as z:
            for name in ("manifest.json", "verification.json",
                         "native_replay_ledger_binding.json", "kernel-replay-ok.json"):
                require((folder/name).read_bytes() == z.read(name),
                        "original metadata changed: "+label+"/"+name)
        _unused, ledger_bytes, validated = reader.validate(archive, pins, view)
        manifest = json.loads((folder/"manifest.json").read_bytes())
        packs[label] = {"archive":archive, "pins":pins, "validation":validated,
            "rows":{r["module"]:r for r in manifest["modules"]},
            "report":json.loads((folder/"verification.json").read_bytes()),
            "ledger":json.loads(ledger_bytes)}
    history, glob = packs["History"], packs["Global2"]
    require(history["validation"]["dependency_modules"] == 289
            and history["validation"]["checked_files"] == 867
            and glob["validation"]["dependency_modules"] == 167
            and glob["validation"]["checked_files"] == 501, "both exact original archives")
    compatibility = global_context_compatibility(history["rows"], glob["rows"], policy)
    prior = helper.read_prior_report(out/"original", policy)
    declared = policy["prior_acceptance"]["module_bindings"]
    require(len(declared) == 69
            and set(declared) == {n for n in policy["required_history_modules"]
                                  if n not in history["ledger"]}, "exact69 original Gate12 inputs")
    accepted = json.loads((out/"accepted_inputs.json").read_bytes())
    require(set(accepted) == set(policy["required_original_modules"]) and len(accepted) == 161,
            "exact161 accepted input map")
    counts = {HISTORY_ORIGIN:0, PRIOR_ORIGIN:0, GLOBAL_ORIGIN:0}
    for name, b in accepted.items():
        if name in policy["required_history_modules"]:
            row = history["rows"][name]
            origin = helper.acceptance_source(name, row, history["ledger"], prior, policy)
            report_hash = policy["prior_acceptance"]["report_sha256"] if origin == PRIOR_ORIGIN else policy["original"]["report_sha256"]
        else:
            row = glob["rows"][name]
            origin = global_acceptance_source(name, row, glob["ledger"], glob["report"], policy)
            report_hash = policy["global_original"]["report_sha256"]
        counts[origin] += 1
        stem = name.replace(".","/")
        require(b["source"] == "sources/"+stem+".lean"
                and b["object"] == "lib/"+stem+".olean"
                and b["source_sha256"] == row["source_sha256"]
                and b["object_sha256"] == row["olean_sha256"]
                and b["original_stored_kernel_key"] == row["computed_kernel_key"]
                and [d for d in b["imports"] if d.startswith("P196.")] == row["imports"]
                and b["acceptance_source"] == origin
                and b["original_proof_report_sha256"] == report_hash
                and b["new_compilation"] is False and b["new_replay"] is False,
                "unchanged genuine input binding: "+name)
    require(counts == {HISTORY_ORIGIN:90, PRIOR_ORIGIN:69, GLOBAL_ORIGIN:2},
            "exact90+69+2 provenance")
    intake = json.loads((out/"intake.json").read_bytes())
    require(intake["status"] == "EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN"
            and intake["source_commit"] == os.environ["GITHUB_SHA"]
            and intake["policy_sha256"] == os.environ["PINS_SHA256"]
            and intake["accepted_provenance_counts"] == counts
            and intake["context_compatibility"] == compatibility
            and intake["accepted_inputs"] == 161 and intake["parsed_closure_count"] == 169,
            "same exact successful preparation")
    return accepted, counts

def prepare(root, out, policy, policy_raw):
    require(os.environ["GITHUB_REPOSITORY"] == policy["repository"]
            and os.environ["GITHUB_REF_NAME"] == policy["branch"]
            and os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact isolated workflow")
    require(sha(policy_raw) == os.environ["PINS_SHA256"], "frozen policy")
    validate_scope(policy)
    helper = provenance_helper(root, policy)
    for path, wanted in policy["program_sha256"].items():
        helper.current_bytes(root, path, wanted)
    for path, wanted in policy["original"]["protected_sha256"].items():
        helper.current_bytes(root, path, wanted)
    reader = load_module(root/policy["original"]["reader_path"],
                         policy["original"]["reader_sha256"], "unchanged_b273_reader")
    parser = load_module(root/"tools/lean_source.py",
                         policy["original"]["protected_sha256"]["tools/lean_source.py"],
                         "unchanged_95d3_import_parser")
    base = "https://api.github.com/repos/"+policy["repository"]
    history = fetch_original(root, out/"original", policy["original"], reader, helper, base, False)
    glob = fetch_original(root, out/"original/Global2", policy["global_original"], reader, helper, base, True)
    require(history["validation"]["dependency_modules"] == 289
            and history["validation"]["checked_files"] == 867
            and glob["validation"]["dependency_modules"] == 167
            and glob["validation"]["checked_files"] == 501, "both exact original closure scopes")
    compatibility = global_context_compatibility(history["rows"], glob["rows"], policy)
    targets = policy["targets"]
    history_names, global_names = set(policy["required_history_modules"]), set(policy["required_global_modules"])
    require(not set(targets).intersection(history["rows"]), "targets already in History archive")
    for name in policy["new_mathematical_modules"]:
        require(name not in glob["rows"], "new target already in Global archive")
    visited, imports = set(), {}
    def visit(name):
        if name in visited:
            return
        require(re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name) is not None, "module name")
        require(name in targets or name in history_names or name in global_names,
                "undeclared proof dependency: "+name)
        visited.add(name)
        wanted = targets[name]["source_sha256"] if name in targets else (
            history["rows"][name]["source_sha256"] if name in history_names else glob["rows"][name]["source_sha256"])
        raw = helper.current_bytes(root, "lean/"+name.replace(".","/")+".lean", wanted)
        deps = parser.imports(raw.decode("utf-8"))
        imports[name] = deps
        for dep in deps:
            if dep.startswith("P196."):
                visit(dep)
    for name in policy["target_order"]:
        visit(name)
    require(visited == set(targets).union(policy["required_original_modules"])
            and len(visited) == 169, "protected parser exact169 closure")
    ready = set(policy["required_original_modules"])
    for name in policy["target_order"]:
        require(imports[name] == targets[name]["imports"]
                and all(d in ready for d in imports[name] if d.startswith("P196.")),
                "verified dependency order: "+name)
        ready.add(name)
    declared = policy["prior_acceptance"]["module_bindings"]
    require(len(declared) == 69
            and set(declared) == {n for n in history_names if n not in history["ledger"]},
            "exact original69 Gate12-only inputs")
    prior = helper.fetch_prior_report(out/"original", policy, reader, base)
    counts = {HISTORY_ORIGIN:0, PRIOR_ORIGIN:0, GLOBAL_ORIGIN:0}
    payload = out/"payload"
    (payload/"sources").mkdir(parents=True)
    (payload/"lib").mkdir()
    bindings = {}
    for names, pack, is_global in ((history_names,history,False),(global_names,glob,True)):
        with zipfile.ZipFile(pack["archive"]) as z:
            for name in sorted(names):
                row = pack["rows"][name]
                origin = global_acceptance_source(name,row,pack["ledger"],pack["report"],policy) if is_global else helper.acceptance_source(name,row,pack["ledger"],prior,policy)
                helper.replay_key_from_archive(z,row,policy["runtime"]["toolchain"])
                counts[origin] += 1
                require(row["imports"] == [d for d in imports[name] if d.startswith("P196.")],
                        "original source import binding: "+name)
                stem = name.replace(".","/")
                files = {item["path"]:item for item in row["files"]}
                require(set(files) == {"lean/"+stem+ext for ext in (".lean",".olean",".trace")},
                        "complete original source/object/trace triple")
                source, obj = "sources/"+stem+".lean", "lib/"+stem+".olean"
                helper.copy_member(z,"lean/"+stem+".lean",files["lean/"+stem+".lean"],payload/source)
                helper.copy_member(z,"lean/"+stem+".olean",files["lean/"+stem+".olean"],payload/obj)
                report_hash = policy["global_original"]["report_sha256"] if is_global else (
                    policy["prior_acceptance"]["report_sha256"] if origin == PRIOR_ORIGIN else policy["original"]["report_sha256"])
                bindings[name] = {"source":source,"object":obj,"imports":imports[name],
                    "source_sha256":row["source_sha256"],"object_sha256":row["olean_sha256"],
                    "original_stored_kernel_key":row["computed_kernel_key"],
                    "acceptance_source":origin,"original_proof_report_sha256":report_hash,
                    "new_compilation":False,"new_replay":False}
    require(counts == {HISTORY_ORIGIN:90,PRIOR_ORIGIN:69,GLOBAL_ORIGIN:2},
            "exact original90+69+2 accounting")
    audits = out/"audits"
    audits.mkdir()
    for name in policy["target_order"]:
        t = targets[name]
        raw = helper.current_bytes(root,t["source_file"],t["source_sha256"])
        dest = payload/t["source"]
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(raw)
        dest.chmod(0o444)
        require(not (payload/t["object"]).exists(),"no reused target object: "+name)
        audit = helper.current_bytes(root,t["audit_file"],t["audit_sha256"])
        (audits/(name.rsplit(".",1)[1]+".lean")).write_bytes(audit)
    (out/"policy.json").write_bytes(policy_raw)
    atomic(out/"accepted_inputs.json",bindings)
    atomic(out/"original_pins.json",history["pins"])
    atomic(out/"global_original_pins.json",glob["pins"])
    atomic(out/"parsed_imports.json",imports)
    atomic(out/"prior_acceptance_receipt.json",{
        "status":"EXACT_ORIGINAL_GATE12_PROOF_RECORDS_REUSED",
        "source_commit":policy["prior_acceptance"]["source_commit"],
        "run_id":policy["prior_acceptance"]["run_id"],
        "report_sha256":policy["prior_acceptance"]["report_sha256"],
        "module_count":69,"new_replay":False,"ledger_writes":False,
        "replay_keys_checked_from_original_bytes":161})
    receipt = {"schema":"p196.follower11.original-isolated-intake.v1",
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"policy_sha256":sha(policy_raw),
        "original_validations":{"History":history["validation"],"Global2":glob["validation"]},
        "original_pins":history["pins"],"global_original_pins":glob["pins"],
        "context_compatibility":compatibility,"accepted_provenance_counts":counts,
        "accepted_inputs":161,"parsed_closure_count":169,"new_mathematical_targets":6,
        "context_revalidation_targets":2,"new_mathematical_endpoints":12,"context_endpoints":5,
        "protected_parser_executed":True,"all_original_files_validated":1368,
        "Global_validation_view_is_original_source_only":True,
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
    require(out.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve())
            and not out.is_relative_to(root) and not out.exists(),"fresh isolated destination")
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
