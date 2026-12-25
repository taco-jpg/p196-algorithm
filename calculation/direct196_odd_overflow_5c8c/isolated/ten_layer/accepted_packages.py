#!/usr/bin/env python3
"""Validate original isolated proof packages without invoking Lean or altering their records."""
import hashlib, json, re, zipfile
from pathlib import Path

CHUNK = 1048576
META = ("artifact.original.json", "run.original.json", "job.original.json", "receipt.json")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PHASE_LOGS = {"build":"strict-build-0.log", "replay":"official-same-object-replay-0.log",
              "endpoint_audit":"audit-imported-endpoints-0.log"}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            h.update(block)
    return h.hexdigest()

def jread(path):
    return json.loads(path.read_bytes())

def checked_name(name):
    p = Path(name)
    need(not p.is_absolute() and p.as_posix() == name and
         all(part not in ("", ".", "..") for part in p.parts) and
         re.fullmatch(r"[A-Za-z0-9_./-]+", name) is not None, "confined fixed member")
    return name

def unpack_fixed(archive, dest, files, create):
    expected = set(files) | set(META)
    with zipfile.ZipFile(archive) as z:
        infos = z.infolist()
        names = [i.filename for i in infos]
        need(len(names) <= 250 and len(names) == len(set(names)) and
             {i.filename for i in infos if not i.is_dir()} == expected and
             sum(i.file_size for i in infos) <= 128*CHUNK, "complete bounded unique package")
        for name in sorted(expected):
            checked_name(name)
            info = z.getinfo(name)
            limit = 16*CHUNK if name.endswith((".olean", ".zip")) else CHUNK
            need(info.file_size <= limit and not info.is_dir(), "bounded original member")
            path = dest / name
            if create:
                path.parent.mkdir(parents=True, exist_ok=True)
                with z.open(name) as source, path.open("xb") as output:
                    total, h = 0, hashlib.sha256()
                    for block in iter(lambda: source.read(CHUNK), b""):
                        total += len(block)
                        need(total <= info.file_size, "declared original member size")
                        h.update(block)
                        output.write(block)
                need(total == info.file_size, "complete original member")
                path.chmod(0o444)
            else:
                need(path.is_file() and not path.is_symlink(), "saved original member")
                h = hashlib.sha256()
                with z.open(name) as source:
                    for block in iter(lambda: source.read(CHUNK), b""):
                        h.update(block)
                need(path.stat().st_size == info.file_size and digest(path) == h.hexdigest(),
                     "saved original bytes unchanged")
            if name in files:
                need(path.stat().st_size == files[name]["bytes"] and
                     digest(path) == files[name]["sha256"], "exact original file pin: "+name)
    return {name:jread(dest/name) for name in files if name.endswith(".json")}

def validate_export(dest, cfg, check_api):
    origin = cfg["original"]
    check_api(jread(dest/"artifact.original.json"), jread(dest/"run.original.json"),
              jread(dest/"job.original.json"), origin)
    r = jread(dest/"receipt.json")
    need(r["status"] == cfg["export_status"] and
         all(r[key] == origin[key] for key in ("source_commit","run_id","job_id",
             "artifact_id","artifact_bytes","artifact_sha256")) and
         r["Lean_invocations"] == 0 and r["ledger_writes"] == 0 and r["ref_updates"] == 0 and
         r["new_acceptance_claimed"] is False, "exact read-only export origin")
    rows = r["members"]
    need(len(rows) == len(cfg["files"]) and
         all(x["member"].startswith(cfg["prefix"]) for x in rows), "exact exported member scope")
    actual = {x["member"][len(cfg["prefix"]):]:{"bytes":x["bytes"],"sha256":x["sha256"]}
              for x in rows}
    need(len(actual) == len(rows) and actual == cfg["files"], "original complete file map")

def check_environment(runtime, old_policy, policy):
    need(runtime["status"] == "passed" and
         runtime["compiler_sha256"] == policy["runtime"]["compiler_sha256"] and
         runtime["checker_sha256"] == policy["runtime"]["checker_sha256"] and
         old_policy["runtime"] == policy["runtime"] and old_policy["limits"] == policy["limits"] and
         old_policy["utility_sha256"] == policy["utility_sha256"] and
         set(old_policy["original"]) in (set(policy["original"]), set(policy["original"])-
             {"manifest_sha256","binding_sha256","ledger_sha256","toolchain"}) and
         all(policy["original"].get(k) == v for k,v in old_policy["original"].items()) and
         old_policy["prior_acceptance"] == policy["prior_acceptance"], "same original runtime and provenance")

def native_actions(name, native, local, old_policy, runtime, dest, utility):
    b = old_policy["targets"][name]
    need(native["module"] == name and native["status"] == "passed" and
         native["stage"] == "complete" and native["source_sha256"] == b["source_sha256"] and
         native["endpoints"] == b["endpoints"] and native["completed_predecessors"] == [] and
         native["predecessor_objects"] == {}, "one original passed native target")
    for flag in ("source_unchanged","object_unchanged","object_unchanged_after_replay",
                 "strict_object_and_replayed_object_identical"):
        need(native[flag] is True, "original same-object flag")
    need(native["axioms"] == native["build_axioms"] and
         set(native["axioms"]) == set(b["endpoints"]) and
         all(set(v) <= ALLOWED for v in native["axioms"].values()), "standard exact axiom map")
    original_out = Path(native["source"]).parents[4]
    need(native["source"] == str(original_out/"payload"/b["source"]) and
         native["object"] == str(original_out/"payload"/b["object"]), "one original payload")
    def verify_action(a, relative, command):
        need(a["status"] == "passed" and a["exit_code"] == 0 and a["wall_timeout"] is False and
             a["LEAN_NUM_THREADS"] == "1" and a["cpu_limit_seconds"] == 1200 and
             a["wall_limit_seconds"] == 1200 and a["address_space_limit_bytes"] == 8589934592 and
             len(a["cpu_affinity"]) == 1 and a["name"] == Path(relative).stem and
             a["cwd"] == str(original_out/"payload/sources") and
             a["LEAN_PATH"] == str(original_out/"payload/lib") and
             a["log"] == str(original_out/relative) and a["command"] == command and
             digest(dest/relative) == a["log_sha256"], "exact bounded original action")
    index = old_policy["target_order"].index(name)
    prefix = "targets/"+str(index).zfill(2)+"_"+name.rsplit(".",1)[1]+"/"
    commands = {
        "build":[runtime["compiler"],"-j1","-DwarningAsError=true","-o",
                 native["object"],native["source"]],
        "replay":[runtime["checker"],name],
        "endpoint_audit":[runtime["compiler"],"-j1","-DwarningAsError=true",
                          str(original_out/prefix/"AuditTarget0.lean")]}
    for key, filename in PHASE_LOGS.items():
        verify_action(native[key], prefix+filename, commands[key])
    generated = dest/prefix/"AuditTarget0.lean"
    need(digest(generated) == native["audit_source_sha256"] and
         generated.read_text() == "import "+name+"\n"+
             "".join("#print axioms "+e+"\n" for e in b["endpoints"]), "original imported audit")
    for key in ("build","endpoint_audit"):
        need(utility.audit_axioms((dest/prefix/PHASE_LOGS[key]).read_text(),b["endpoints"]) ==
             native["axioms"], "original native axiom log")
    if local is not None:
        need(local["status"] == "ISOLATED_ACCEPTANCE" and local["completed_targets"] == [name] and
             local["targets"] == {name:native} and local["actions"] ==
             [native["build"],native["replay"],native["endpoint_audit"]], "original ordered actions")
        audit = "audits/"+name.rsplit(".",1)[1]+".lean"
        log = prefix+"explicit-full-type-and-axiom-audit.log"
        verify_action(local["full_type_audit"], log,
                      [runtime["compiler"],"-j1","-DwarningAsError=true",str(original_out/audit)])
        need(digest(dest/audit) == b["audit_sha256"] and
             utility.audit_axioms((dest/log).read_text(),b["endpoints"]) == native["axioms"],
             "original full expected-type audit")
    return native["axioms"]

def package_contract(root, dest, cfg, policy, archive_helper, utility, create_nested):
    records = {name:jread(dest/name) for name in cfg["files"] if name.endswith(".json")}
    old, full, runtime = records["policy.json"], records["execution.json"], records["runtime.json"]
    check_environment(runtime, old, policy)
    need(digest(dest/"policy.json") == cfg["original_policy_sha256"] and
         digest(dest/"execution.json") == cfg["original_execution_sha256"] and
         digest(dest/"runtime.json") == cfg["original_runtime_sha256"], "exact original contract bytes")
    need(full["status"] == "ISOLATED_ACCEPTANCE" and
         full["source_commit"] == cfg["original"]["source_commit"] and
         str(full["run_id"]) == str(cfg["original"]["run_id"]) and full["run_attempt"] == 1 and
         full["policy_sha256"] == cfg["original_policy_sha256"] and
         full["utility_sha256"] == policy["utility_sha256"] and
         full["target_order"] == old["target_order"] == cfg["modules"] and
         full["completed_targets"] == cfg["modules"] and
         full["completed_full_type_audits"] == cfg["modules"] and
         full["targets"] == cfg["expected_original_targets"] and
         full["accepted_inputs"] == cfg["expected_original_inputs"] and
         full["endpoint_count"] == cfg["expected_original_endpoints"] and
         full["canonical_full_gate_pass"] is False and
         full["native_ledger_entries_created"] is False and full["p196_status"] == "UNDECIDED",
         "complete original isolated acceptance")
    for key in cfg["no_dependency_action_keys"]:
        need(full[key] is False, "no original accepted-dependency work")
    need(set(records["accepted_inputs.json"]) == set(old["required_original_modules"]),
         "complete original dependency binding")
    need(all(records["original_pins.json"][key] == policy["original"][key]
             for key in ("zip_sha256","report_sha256","manifest_sha256","binding_sha256",
                         "ledger_sha256","source_commit","run_id")),
         "all original History metadata pins match the same authenticated archive")
    if cfg["label"] == "Follower11":
        need(old["global_original"] == policy["global_original"], "same original Global archive")
    loader = archive_helper.load_module
    base = "calculation/direct196_odd_overflow_5c8c/isolated/"
    follower = loader(root/(base+"follower11/resume_completed.py"),
                      policy["program_sha256"][base+"follower11/resume_completed.py"],
                      "unchanged_follower_contract_validator")
    check_api = follower.check_api
    for name in cfg["fresh_original_modules"]:
        leaf = full["targets"][name]
        need(leaf["receipt"] in cfg["files"] and
             digest(dest/leaf["receipt"]) == leaf["receipt_sha256"], "original target receipt")
        node = Path(leaf["receipt"]).parent
        native = records[(node/"target-0.json").as_posix()]
        axioms = native_actions(name,native,records[leaf["receipt"]],old,runtime,dest,utility)
        need(leaf["source_sha256"] == native["source_sha256"] and
             leaf["object_sha256"] == native["object_sha256"] and
             leaf["axioms"] == axioms and leaf["endpoints"] == old["targets"][name]["endpoints"] and
             leaf["full_type_audit_sha256"] == old["targets"][name]["audit_sha256"],
             "original complete fresh target binding")
    if cfg["label"] == "Core4":
        n, c = old["resume_native"], old["resume_complete"]
        nested = []
        for key, spec in (("native",n),("complete",c)):
            archive = dest/("native_resume/original-diagnostics.zip" if key=="native"
                           else "complete_resume/original-diagnostics.zip")
            need(archive.stat().st_size == spec["transport"]["artifact_bytes"] and
                 digest(archive) == spec["transport"]["artifact_sha256"], "original prior contract ZIP")
            out = dest.parent/("nested_"+key)
            if create_nested:
                out.mkdir()
            rr = unpack_fixed(archive,out,spec["files"],create_nested)
            validate_export(out,dict(original=spec["original"],files=spec["files"],
                prefix="bounded-isolated/",export_status="EXACT_FAILED_DIAGNOSTICS_EXTRACTED"),check_api)
            need(rr["accepted_inputs.json"] == records["accepted_inputs.json"],
                 "same original287 dependencies across prior native and audit")
            nested.append((out,rr))
        nd,nr = nested[0]; cd,cr = nested[1]
        native_helper = loader(root/(base+"bounded/resume_native.py"),
            policy["program_sha256"][base+"bounded/resume_native.py"], "unchanged_core_native_validator")
        audit_helper = loader(root/(base+"bounded/resume_complete.py"),
            policy["program_sha256"][base+"bounded/resume_complete.py"], "unchanged_core_audit_validator")
        target = nr[n["target_receipt"]]
        native_helper.validate_native(target,nr["runtime.json"],nr["policy.json"],old)
        native_actions(n["module"],target,None,nr["policy.json"],nr["runtime.json"],nd,utility)
        prior_leaf = audit_helper.validate_audit(cr[c["local_receipt"]],cr[c["global_receipt"]],
            cr["runtime.json"],cr["policy.json"],old,target)
        need(utility.audit_axioms((cd/c["audit_log"]).read_text(),old["targets"][n["module"]]["endpoints"])
             == target["axioms"] == prior_leaf["axioms"], "original completed full-type axiom map")
        leaf = full["targets"][n["module"]]
        local = records[leaf["receipt"]]
        need(local["status"] == "ISOLATED_ACCEPTANCE" and local["actions"] == [] and
             local["targets"] == {} and local["completed_targets"] == [n["module"]] and
             local["reused_native"] == full["resumed_native"] and
             local["reused_full_type"] == full["resumed_full_type"] and
             leaf["native_verification"] == "original_three_phases_reused" and
             leaf["full_type_verification"] == "original_completed_audit_reused" and
             leaf["object_sha256"] == target["object_sha256"] and
             leaf["full_type_audit_sha256"] == c["audit_sha256"] and
             digest(dest/"audits/AZeroSecondHold.lean") == digest(cd/c["audit_source"]) ==
                 c["audit_sha256"], "unchanged original completed SecondHold contract")
    else:
        spec = old["resume_completed"]
        archive = dest/"complete_resume/original-outputs.zip"
        need(archive.stat().st_size == spec["transport"]["artifact_bytes"] and
             digest(archive) == spec["transport"]["artifact_sha256"], "original three-contract ZIP")
        out = dest.parent/"nested_completed"
        if create_nested:
            out.mkdir()
        rr = unpack_fixed(archive,out,spec["files"],create_nested)
        validate_export(out,dict(original=spec["original"],files=spec["files"],
            prefix="follower11-isolated/",export_status="EXACT_FAILED_RUN_OUTPUTS_EXTRACTED"),check_api)
        need(rr["accepted_inputs.json"] == records["accepted_inputs.json"],
             "same original161 dependencies across completed contracts")
        leaves = follower.validate_contracts(rr,rr["policy.json"],rr["runtime.json"],old)
        for name, original_leaf in leaves.items():
            pin = spec["targets"][name]
            native_actions(name,rr[pin["target_receipt"]],rr[pin["local_receipt"]],
                           rr["policy.json"],rr["runtime.json"],out,utility)
            leaf = full["targets"][name]
            need(leaf["native_verification"] == "original_four_actions_reused" and
                 leaf["original_run"] == spec["original"]["run_id"] and
                 leaf["source_sha256"] == original_leaf["source_sha256"] and
                 leaf["object_sha256"] == original_leaf["object_sha256"] and
                 leaf["axioms"] == original_leaf["axioms"] and
                 leaf["receipt_sha256"] == original_leaf["receipt_sha256"] and
                 digest(dest/pin["audit_source"]) == digest(out/pin["audit_source"]) ==
                     pin["audit_sha256"], "original completed follower contract retained")
    for name in cfg["modules"]:
        b, leaf = old["targets"][name], full["targets"][name]
        need(digest(dest/"payload"/b["source"]) == leaf["source_sha256"] == b["source_sha256"] and
             digest(dest/"payload"/b["object"]) == leaf["object_sha256"] and
             digest(dest/("audits/"+name.rsplit(".",1)[1]+".lean")) ==
                 leaf["full_type_audit_sha256"] == b["audit_sha256"], "accepted source/object/type bytes")
    return {"policy":old,"execution":full,"runtime":runtime,
            "inputs":records["accepted_inputs.json"],"directory":dest}

def prepare_packages(root, out, policy, archive_helper, reader, create):
    base = "https://api.github.com/repos/"+policy["repository"]
    utility = archive_helper.load_module(root/policy["utility_path"],policy["utility_sha256"],
                                         "unchanged_3207_audit_reader")
    rel = "calculation/direct196_odd_overflow_5c8c/isolated/follower11/resume_completed.py"
    checker = archive_helper.load_module(root/rel,policy["program_sha256"][rel],
                                         "unchanged_package_origin_checker")
    result = {}
    for label,cfg in policy["isolated_packages"].items():
        folder = out/"accepted_packages"/label
        dest, archive = folder/"original", folder/"original-outputs.zip"
        if create:
            folder.mkdir(parents=True)
            dest.mkdir()
        for kind in ("original","transport"):
            e = cfg[kind]
            api_records = []
            for what,suffix in (("artifact","/actions/artifacts/"+str(e["artifact_id"])),
                                ("run","/actions/runs/"+str(e["run_id"])),
                                ("job","/actions/jobs/"+str(e["job_id"]))):
                path = folder/("api-"+kind+"-"+what+".json")
                if create:
                    path.write_bytes(reader.get(base+suffix))
                    path.chmod(0o444)
                api_records.append(jread(path))
            checker.check_api(*api_records,e)
        if create:
            raw = reader.get(base+"/actions/artifacts/"+str(cfg["transport"]["artifact_id"])+"/zip")
            need(len(raw) == cfg["transport"]["artifact_bytes"] and
                 hashlib.sha256(raw).hexdigest() == cfg["transport"]["artifact_sha256"],
                 "exact complete accepted-output ZIP")
            archive.write_bytes(raw)
            archive.chmod(0o444)
            del raw
        need(archive.is_file() and not archive.is_symlink() and
             archive.stat().st_size == cfg["transport"]["artifact_bytes"] and
             digest(archive) == cfg["transport"]["artifact_sha256"], "unchanged accepted-output ZIP")
        unpack_fixed(archive,dest,cfg["files"],create)
        validate_export(dest,cfg,checker.check_api)
        result[label] = package_contract(root,dest,cfg,policy,archive_helper,utility,create)
    return result
