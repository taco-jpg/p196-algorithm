"""Fixed data and dependency guards for the Serotine72 accepted-thirty publication.
No function in this module invokes a compiler, checker, or remote write.
"""
from __future__ import annotations
import copy, hashlib, importlib.util, io, json, os, re, tarfile
from pathlib import Path, PurePosixPath
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AX = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
def need(ok, message):
    if not ok: raise ValueError(message)
def digest(raw): return hashlib.sha256(raw).hexdigest()
def git_blob(raw): return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp=path.with_name(path.name+".pending")
    tmp.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    os.replace(tmp,path)
def safe(repo, name):
    p=PurePosixPath(name)
    need(p.parts and not p.is_absolute() and ".." not in p.parts and "." not in p.parts, "Unsafe path: "+name)
    q=repo/p
    need(not any(x.is_symlink() for x in (q,*q.parents)), "Symlinked path: "+name)
    return q
def json_edit(path, modify):
    old=path.read_text()
    value=json.loads(old)
    formatting=None
    for ascii_only in (True,False):
        for sort in (True,False):
            f={"indent":2,"ensure_ascii":ascii_only,"sort_keys":sort}
            if json.dumps(value,**f)+"\n"==old: formatting=f
    need(formatting is not None,"Unreviewed JSON formatting: "+str(path))
    result=modify(copy.deepcopy(value))
    path.write_text(json.dumps(result,**formatting)+"\n")
    return {"before_sha256":digest(old.encode()),"after_sha256":digest(path.read_bytes())}
def validate_controls(controls, plan):
    base=safe(controls,plan["checkpoint_root"])
    need(plan["schema"]=="p196-serotine72-canonical-original-deps30-v1","Wrong fixed gate schema")
    need(plan["scope"]=="accepted30-original-canonical-dependencies","Wrong fixed scope")
    need(plan["active_modules"]==["P196.PaperQuadraticParity.CarryRuns","P196.PaperQuadraticParity.Identities"]
         and plan["repaired_original_modules"]==[]
         and plan["registry_fragments"]==["lean/registry.d/PaperQuadraticParity.json"]
         and len(plan["endpoints"])==len(set(plan["endpoints"]))==30,"The reviewed thirty-endpoint scope changed")
    need(set(plan["allowed_axioms"])==ALLOWED,"Axiom policy changed")
    need(set(plan["source_payload"])=={
        "lean/P196/PaperQuadraticParity/CarryRuns.lean",
        "lean/P196/PaperQuadraticParity/Identities.lean",
        "lean/registry.d/PaperQuadraticParity.json",
        "docs/audit/serotine72_universal_nine_acceptance.json",
        "results/Agent3QuadraticParityUniversalIdentities.md"},"Unexpected source payload path")
    for name,pin in plan["helpers"].items():
        need(digest(safe(base,name).read_bytes())==pin,"Frozen publication helper changed: "+name)
    need(digest((base/"closure_inventory.json").read_bytes())==plan["closure_inventory_sha256"],"Closure inventory changed")
    need(digest((base/"CANONICAL_DEPENDENCY_BOUNDARY.json").read_bytes())==plan["boundary_evidence_sha256"],"Dependency boundary changed")
    return base
def overlay(repo, plan, git):
    allowed=set()
    for path,record in plan["source_payload"].items():
        raw=record["text"].encode()
        need(len(raw)==record["bytes"] and digest(raw)==record["sha256"],"Payload pin mismatch: "+path)
        destination=safe(repo,path)
        if destination.exists():
            old=destination.read_bytes()
            need(old==raw or record["expected_old_git_blob"] is not None
                 and git_blob(old)==record["expected_old_git_blob"],"Conflicting fresh-main payload: "+path)
        else:
            need(record["expected_old_git_blob"] is None,"Required original file disappeared: "+path)
            destination.parent.mkdir(parents=True,exist_ok=True)
        destination.write_bytes(raw)
        allowed.add(path)
    packet=plan["packet"]
    entry=git(repo,"ls-tree",packet["source_commit"],"--",packet["source_path"]).decode().split("\t")[0].split()
    need(entry==["100644","blob",packet["git_blob"]],"Accepted archive Git identity differs")
    raw=git(repo,"show",packet["source_commit"]+":"+packet["source_path"])
    need(len(raw)==packet["bytes"] and digest(raw)==packet["sha256"],"Accepted archive bytes differ")
    destination=safe(repo,packet["destination"])
    need(not destination.exists() or destination.read_bytes()==raw,"Existing accepted carrier conflicts")
    destination.parent.mkdir(parents=True,exist_ok=True); destination.write_bytes(raw); allowed.add(packet["destination"])
    row=plan["report_row"]; path=safe(repo,row["path"]); before=path.read_text()
    if row["after"] not in before:
        need(before.count(row["before"])==1,"Exact source-map row needs reconciliation")
        after=before.replace(row["before"],row["after"],1)
    else:
        need(before.count(row["after"])==1 and row["before"] not in before,"Duplicate source-map rows")
        after=before
    path.write_text(after); allowed.add(row["path"])
    for name,record in plan["annotations"].items():
        need(digest(safe(repo,name).read_bytes())==record["source_sha256"],"Reviewed mathematical source changed: "+name)
    def annotations(value):
        untouched=copy.deepcopy(value)
        for name,record in plan["annotations"].items():
            need(name not in value["reviewed_sources"] or value["reviewed_sources"][name]==record,
                 "Concurrent source mapping needs reconciliation: "+name)
            value["reviewed_sources"][name]=record
            untouched["reviewed_sources"][name]=record
        need(value==untouched,"Unrelated source mapping changed")
        return value
    json_edit(safe(repo,plan["annotation_path"]),annotations); allowed.add(plan["annotation_path"])
    def preservation(value):
        rows=value["changes"]; record=plan["preservation_change"]
        exact=[r for r in rows if r==record]
        need(len(exact)<=1,"Duplicate preservation receipt")
        if not exact: rows.append(record)
        return value
    need(plan["preservation_path"] is None and plan["preservation_change"] is None, "Original dependency preservation policy changed")
    return allowed
def extract_packet(raw, out, plan):
    need(digest(raw)==plan["packet"]["sha256"] and len(raw)==plan["packet"]["bytes"],"Wrong compact archive")
    out.mkdir(parents=True,exist_ok=False)
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:gz") as archive:
        members=archive.getmembers()
        need(len(members)==plan["packet"]["member_count"] and len({m.name for m in members})==len(members),
             "Compact member inventory differs")
        for item in members:
            need(item.isfile() and item.size<16*1024*1024,"Unexpected compact member type or size")
            path=safe(out,item.name); path.parent.mkdir(parents=True,exist_ok=True)
            body=archive.extractfile(item).read(); need(len(body)==item.size,"Truncated compact member")
            path.write_bytes(body)
    inventory_raw=(out/"CONTENTS.json").read_bytes()
    need(digest(inventory_raw)==plan["accepted_contents_sha256"],"Compact inventory pin differs")
    inventory=json.loads(inventory_raw)["files"]
    need({x["path"] for x in inventory}|{"CONTENTS.json"}=={m.name for m in members},"Incomplete compact inventory")
    for item in inventory:
        body=safe(out,item["path"]).read_bytes()
        need(len(body)==item["bytes"] and digest(body)==item["sha256"],"Compact member differs: "+item["path"])
def acceptance(repo, output, plan):
    raw=safe(repo,plan["packet"]["destination"]).read_bytes()
    output.mkdir(parents=True,exist_ok=False)
    (output/"original_acceptance.tar.gz").write_bytes(raw)
    packet=output/"packet"; extract_packet(raw,packet,plan)
    summary_raw=(packet/"ACCEPTANCE.json").read_bytes()
    need(digest(summary_raw)==plan["accepted_manifest_sha256"],"Accepted manifest pin differs")
    summary=json.loads(summary_raw)
    gate_raw=(packet/"accepted_execution/gate/receipt.json").read_bytes()
    need(digest(gate_raw)==plan["accepted_receipt_sha256"],"Actual accepted gate pin differs")
    gate=json.loads(gate_raw)
    need(gate["status"]=="PASS" and gate["phase"]=="complete"
         and gate["source_commit"]==plan["accepted_source_commit"]
         and gate["workflow_run_id"]==plan["accepted_run_id"],"Original gate was not the reviewed completed pass")
    need(summary["status"]=="ACTUAL_ACCEPTED_TWO_TARGET_GATE"
         and summary["new_endpoint_count"]==30 and summary["dependency_endpoint_count"]==36,"Wrong original scope")
    by_name={r["module"]:r for r in summary["modules"]}
    need(len(by_name)==9 and set(by_name)==set(gate["accepted_object_sha256"]),"Wrong exact original import closure")
    receipt_history={}
    for path in packet.rglob("*receipt.json"):
        body=path.read_bytes(); record=json.loads(body)
        if "module" in record and "stages" in record: receipt_history[digest(body)]=record
    def original_stage(receipt,stage):
        seen=set()
        while stage.get("mode")=="REUSED":
            pin=stage["source_receipt_sha256"]
            need(pin not in seen and pin in receipt_history,"Broken retained stage provenance")
            seen.add(pin); previous=receipt_history[pin]
            need(previous["status"]=="PASS","Reused stage does not reference an accepted module")
            for key in ("module","source_sha256","endpoints","audit_sha256","dependencies","limits",
                        "compiled_object_sha256","checker_binary_sha256"):
                need(previous[key]==receipt[key],"Retained reused-stage identity differs: "+key)
            candidates=[s for s in previous["stages"] if s["stage"]==stage["stage"]]
            need(len(candidates)==1,"Missing original reused stage")
            old=candidates[0]
            need(old["status"]=="PASS" and old["exit_code"]==0 and not old["timeout"]
                 and old["log_sha256"]==stage["log_sha256"] and old["object_after"]==stage["object_after"],
                 "Reused stage differs from the retained original execution")
            receipt,stage=previous,old
        need(stage.get("mode")=="EXECUTED" and "command" in stage,"No original native execution receipt")
        return stage
    traces=0; new_axioms={}; all_direct={}
    for name,rec in by_name.items():
        source=safe(packet,rec["source_path"]).read_bytes()
        obj=safe(packet,rec["object_path"]).read_bytes()
        need(digest(source)==rec["source_sha256"],"Historical accepted source differs: "+name)
        canonical=safe(repo,"lean/"+name.replace(".","/")+".lean").read_bytes()
        boundary=plan["canonical_source_boundaries"].get(name)
        if boundary is None:
            need(canonical==source,"Accepted source differs: "+name)
        else:
            need(name=="P196.PaperBulkLinearCharges.Congruence"
                 and digest(canonical)==boundary["canonical_source_sha256"]
                 and digest(source)==boundary["isolated_source_sha256"]
                 and canonical.count(b"  simpa using Int.dvd_zero M\n")==1
                 and canonical.replace(b"  simpa using Int.dvd_zero M\n",b"  simp\n",1)==source,
                 "Explicit historical/canonical dependency boundary differs")
        need(digest(obj)==rec["object_sha256"]==gate["accepted_object_sha256"][name],"Accepted object differs: "+name)
        trace=rec["trace"]
        if trace is not None:
            traces+=1; body=safe(packet,trace["path"]).read_bytes()
            need(len(body)==trace["bytes"] and digest(body)==trace["sha256"],"Original trace differs")
            need(digest(b"leanprover/lean4:v4.19.0"+obj+body)==rec["original_accepted_replay_key"],
                 "Original accepted object/trace key differs")
        else:
            need(name in gate["modules"],"Missing direct-compile receipt")
            entry=gate["modules"][name]
            receipt_path=packet/"accepted_execution/gate"/entry["receipt"]
            receipt_raw=receipt_path.read_bytes(); receipt=json.loads(receipt_raw)
            need(entry["status"]==receipt["status"]=="PASS" and digest(receipt_raw)==entry["receipt_sha256"]
                 and receipt["module"]==name and receipt["source_sha256"]==rec["source_sha256"]
                 and receipt["compiled_object_sha256"]==rec["object_sha256"],"Actual module receipt differs")
            need(receipt["endpoints"]==rec["endpoints"]
                 and receipt["checker_binary_sha256"]==plan["tools"]["checker_sha256"]
                 and receipt["limits"]==gate["limits"],"Original module profile differs")
            stages=receipt["stages"]; need([s["stage"] for s in stages]==["compile","replay","audit"],"Wrong actual stage order")
            for stage in stages:
                need(stage["status"] in ("PASS","REUSED") and stage["exit_code"]==0 and not stage["timeout"],
                     "Original native stage did not pass")
                need(stage["object_after"]==rec["object_sha256"]
                     and (stage["stage"]=="compile" or stage["object_before"]==rec["object_sha256"])
                     and stage["compiled_object_match"] and stage["source_unchanged"]
                     and stage["dependencies_unchanged"],"Original same-object boundary differs")
                if stage["stage"] in ("compile","audit"):
                    execution=original_stage(receipt,stage)
                    need(all(flag in execution["command"] for flag in ("-j1","-s65536","-DwarningAsError=true")),
                         "Original strict compiler profile differs")
                log=receipt_path.parent/(stage["stage"]+".log")
                need(digest(log.read_bytes())==stage["log_sha256"],"Original stage log differs")
            need(receipt["total_elapsed_seconds"]<=1200,"Original cumulative file limit exceeded")
            audit=receipt_path.parent/"ImportedAudit.lean.txt"
            need(digest(audit.read_bytes())==receipt["audit_sha256"],"Original imported-audit source differs")
            log=(receipt_path.parent/"audit.log").read_text().replace("\n "," ")
            matches=list(AX.finditer(log))
            axioms={m.group(1):[x.strip() for x in (m.group(2) or "").split(",") if x.strip()] for m in matches}
            need(len(matches)==len(rec["endpoints"]) and set(axioms)==set(rec["endpoints"])
                 and all(set(x)<=ALLOWED for x in axioms.values()),"Original endpoint axiom audit differs")
            for dep,identity in receipt["dependencies"].items():
                want=by_name[dep]
                need(identity["source_sha256"]==want["source_sha256"]
                     and identity["object_sha256"]==want["object_sha256"]
                     and identity["trace_sha256"]==(want["trace"]["sha256"] if want["trace"] else None),
                     "Original dependency object identity differs")
            all_direct[name]=axioms
            if name in plan["active_modules"]: new_axioms.update(axioms)
    need(traces==4 and set(new_axioms)==set(plan["endpoints"]),"Original trace count or thirty endpoints differ")
    result={"status":"ACTUAL_ACCEPTED_BYTES_RETAINED","new_endpoint_count":30,"dependency_endpoint_count":36,
            "original_gate_sha256":digest(gate_raw),"accepted_object_sha256":gate["accepted_object_sha256"],
            "real_trace_count":4,"manufactured_traces":0,"manual_replay_ledger_updates":0,
            "native_proof_commands_in_intake":0,"new_endpoint_axioms":new_axioms,
            "canonical_changed_closure_required":True,"isolated_objects_injected_into_canonical_cache":False,"canonical_source_boundaries":plan["canonical_source_boundaries"]}
    save(output/"intake_receipt.json",result)
    return result
def project_signature(p):
    return {"modules":sorted(p["modules"]),"roots":sorted(p["roots"]),"endpoints":sorted(p["endpoints"]),
            "endpoint_modules":p.get("endpoint_modules") or {}}
def load_registry(repo):
    registry=json.loads((repo/"lean/registry.json").read_bytes())
    projects=copy.deepcopy(registry["projects"])
    for path in sorted((repo/"lean/registry.d").glob("*.json")):
        fragment=json.loads(path.read_bytes()); need(list(fragment)==[path.stem],"Invalid registry fragment")
        need(path.stem not in projects,"Duplicate project registration")
        projects.update(fragment)
    return registry,projects
def closure_guard(repo, controls, plan, output):
    controls_root=validate_controls(controls,plan)
    for name,pin in plan["policy_pins"].items():
        need(digest(safe(repo,name).read_bytes())==pin,"Canonical verification input changed: "+name)
    for name in plan["absent_policy_paths"]:
        need(not safe(repo,name).exists(),"Unexpected canonical verification input: "+name)
    inv=json.loads((controls_root/"closure_inventory.json").read_bytes())
    spec=importlib.util.spec_from_file_location("serotine72_current_lean_source",repo/"tools/lean_source.py")
    lexer=importlib.util.module_from_spec(spec); spec.loader.exec_module(lexer)
    rows={}
    for path in sorted((repo/"lean/P196").rglob("*.lean")):
        need(not path.is_symlink(),"Symlinked Lean source")
        name=path.relative_to(repo/"lean").as_posix()[:-5].replace("/",".")
        raw=path.read_bytes()
        rows[name]={"path":path.relative_to(repo).as_posix(),"sha256":digest(raw),"bytes":len(raw),
                    "imports":lexer.imports(raw.decode())}
    parents={}
    for name,row in rows.items():
        for dep in row["imports"]: parents.setdefault(dep,set()).add(name)
    todo=list(plan["repaired_original_modules"]+plan["active_modules"]); affected=set()
    while todo:
        name=todo.pop()
        if name in affected: continue
        affected.add(name); todo.extend(parents.get(name,()))
    expected={r["module"] for r in inv["affected"]}|set(plan["active_modules"])
    need(affected==expected,"Fresh-main reverse import closure differs; explicit review required")
    baseline={r["module"]:r for r in inv["build_import_closure"]}
    for name,record in baseline.items():
        expected_hash=record["sha256"]
        if name in plan["repaired_original_modules"]:
            expected_hash=plan["source_payload"]["lean/"+name.replace(".","/")+".lean"]["sha256"]
        need(rows[name]["sha256"]==expected_hash and rows[name]["imports"]==record["imports"],
             "Reviewed original closure source changed: "+name)
    registry,projects=load_registry(repo)
    need(set(registry["allowed_axioms"])==ALLOWED,"Canonical allowed axioms changed")
    audited={name for name,p in projects.items() if set(p["modules"])&affected}
    expected_projects={p["name"] for p in inv["audit_projects"]}|{"PaperQuadraticParity"}
    need(audited==expected_projects,"Fresh-main affected registry-project set differs")
    for old in inv["audit_projects"]:
        need(project_signature(projects[old["name"]])==project_signature(old),
             "Original affected project interface changed: "+old["name"])
    need(project_signature(projects["PaperQuadraticParity"])==project_signature(plan["project"]),
         "New endpoint registry differs")
    targets=set(affected)
    for name in audited:
        p=projects[name]
        targets.update((p.get("endpoint_modules") or {}).values() if p.get("endpoint_modules") else p["roots"])
    todo=list(targets); closure=set()
    while todo:
        name=todo.pop()
        if name in closure: continue
        need(name in rows,"Missing closure source: "+name)
        closure.add(name)
        todo.extend(dep for dep in rows[name]["imports"] if dep.startswith("P196."))
    need(closure==set(baseline)|set(plan["active_modules"]),"Fresh-main forward import closure differs")
    endpoint_count=sum(len(projects[n]["endpoints"]) for n in audited)
    need(len(targets)==plan["expected_build_target_count"] and endpoint_count==plan["expected_endpoint_entries"],
         "Changed-only verification scope differs")
    result={"status":"EXACT_REVIEWED_CLOSURE","affected_modules":sorted(affected),"build_targets":sorted(targets),
            "audit_projects":sorted(audited),"endpoint_entries":endpoint_count,
            "import_closure":{name:rows[name] for name in sorted(closure)},
            "all_active_source_sha256":{name:rows[name]["sha256"] for name in sorted(rows)}}
    if output is not None:
        output.mkdir(parents=True,exist_ok=True)
        for name in sorted(closure):
            row=rows[name]; destination=output/"sources"/(name.replace(".","/")+".lean.txt")
            destination.parent.mkdir(parents=True,exist_ok=True); destination.write_bytes((repo/row["path"]).read_bytes())
        save(output/"closure.json",result)
    return result
def validate_canonical_report(repo, report_path, state, plan, expected):
    raw=report_path.read_bytes(); report=json.loads(raw)
    need(report["status"]=="passed" and not report["errors"] and report["mode"]=="changed"
         and report["base"]==state["expected_main"] and report["source_commit"]==state["source_candidate"],
         "No complete unchanged canonical changed-only pass for this candidate")
    need(report["source_modules_sha256"]==expected["all_active_source_sha256"]
         and report["verification_script_sha256"]==plan["policy_pins"]["tools/verify.py"]
         and report["verification_support_sha256"]=={"lean_source.py":plan["policy_pins"]["tools/lean_source.py"]}
         and report["toolchain"]=="leanprover/lean4:v4.19.0"
         and set(report["allowed_axioms"])==ALLOWED,"Canonical source/policy evidence differs")
    need(report["requested_build_modules"]==expected["build_targets"]
         and report["requested_audit_projects"]==expected["audit_projects"],"Canonical verifier selected another closure")
    for phase in ("rules","build","kernel_replay","axioms"):
        need(report["phases"][phase]["status"]=="passed" and not report["phases"][phase].get("errors"),
             "Original canonical phase did not pass: "+phase)
    replay=report["phases"]["kernel_replay"]
    need(replay["incomplete_count"]==0 and replay["module_count"]==len(expected["build_targets"])
         and set(replay["accepted_module_keys"])==set(expected["build_targets"]),"Canonical replay is incomplete")
    current_objects={}
    for name in expected["build_targets"]:
        stem=repo/"lean/.lake/build/lib/lean"/name.replace(".","/")
        obj=Path(str(stem)+".olean");trace=Path(str(stem)+".trace")
        need(obj.is_file() and trace.is_file() and not obj.is_symlink() and not trace.is_symlink(),
             "The canonical target needs its actual Lake object and trace")
        body=obj.read_bytes();lake_trace=trace.read_bytes()
        key=digest(b"leanprover/lean4:v4.19.0"+body+lake_trace)
        need(key==replay["accepted_module_keys"][name],
             "Current target object/trace differs from actual official replay acceptance")
        current_objects[name]={"object_sha256":digest(body),"trace_sha256":digest(lake_trace),
                               "actual_canonical_replay_key":key}
    need(report["phases"]["axioms"]["endpoint_entries_checked"]==expected["endpoint_entries"],
         "Canonical registered endpoint count differs")
    _,projects=load_registry(repo)
    for name in expected["audit_projects"]:
        actual=report["endpoint_audits"][name]
        need(actual["requested"]==projects[name]["endpoints"]
             and set(actual["observed_axioms"])==set(actual["requested"])
             and all(set(x)<=ALLOWED for x in actual["observed_axioms"].values()),"Canonical axiom audit differs")
    return {"status":"PASSED_CANONICAL_CHANGED_ONLY","report_sha256":digest(raw),
            "base":state["expected_main"],"source_commit":state["source_candidate"],
            "build_targets":expected["build_targets"],"endpoint_entries":expected["endpoint_entries"],
            "accepted_module_keys":replay["accepted_module_keys"],"current_target_objects":current_objects,
            "full_repository_pass_claimed":False}
