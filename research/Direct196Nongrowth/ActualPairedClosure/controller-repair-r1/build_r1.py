#!/usr/bin/env python3
"""Data-only Actual20 R1 construction; no network, native tools or old binary reads."""
import argparse,ast,copy,hashlib,importlib.util,json,sys
from pathlib import Path
sys.dont_write_bytecode=True
CANONICAL="18e7ac7ac067ee7d5e0c0cac89e3eab33ae0742e"
OWNER="0d5e74d84be5544925449600a3e64e340caf99e3"
REPAIR_DIR="research/Direct196Nongrowth/ActualPairedClosure/source-repair-r1"
BRANCH="research/serotine91-actual-paired-ancestry-r1-verify-20261224"
DIRECTORY="research/checkpoints/serotine91-actual-paired-ancestry-r1-verification-20261224"
WORKFLOW=".github/workflows/serotine91-actual-paired-ancestry-r1.yml"
CHECKS=[];RECIPES=[]
def check(ok,name,**evidence):
    if not ok:raise AssertionError(name)
    CHECKS.append(dict(name=name,passed=True,**({"evidence":evidence} if evidence else {})))
def dumps(v):return (json.dumps(v,ensure_ascii=False,indent=2)+"\n").encode()
def pin(raw):
    if isinstance(raw,str):raw=raw.encode()
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest())
def core(v):return {k:v[k] for k in ("bytes","sha256","git_blob")}
def entry(raw):
    if isinstance(raw,bytes):raw=raw.decode()
    return dict(content=raw,**pin(raw))
def write(p,raw):
    if isinstance(raw,str):raw=raw.encode()
    p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw)
    check(p.read_bytes()==raw,"Whole local text readback",file=p.name)
def rewrite(path,text,old,new,count=1):
    check(text.count(old)==count,"Forward recipe multiplicity",path=path,count=count)
    after=text.replace(old,new)
    check(after.count(new)==count and after.replace(new,old)==text,"Exact inverse recipe",path=path)
    RECIPES.append(dict(path=path,old=old,new=new,count=count,before=pin(text),after=pin(after)))
    return after
def spans(text):
    lines=text.splitlines(keepends=True)
    return {n.name:"".join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
def load_binding(path,label):
    spec=importlib.util.spec_from_file_location(label,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
def git_tree(leaves):
    root={};trees=[]
    for name,p in leaves.items():
        parts=name.split("/");check(all(x not in {"",".",".."} for x in parts),"Safe payload path",path=name)
        node=root
        for part in parts[:-1]:node=node.setdefault(part,{})
        check(parts[-1] not in node,"Distinct payload path",path=name);node[parts[-1]]=p["git_blob"]
    def go(node,path):
        entries=[]
        for name,v in node.items():
            directory=isinstance(v,dict);sha=go(v,path+name+"/") if directory else v
            entries.append((name+("/" if directory else ""),("40000" if directory else "100644").encode()+b" "+name.encode()+b"\0"+bytes.fromhex(sha)))
        raw=b"".join(v for _,v in sorted(entries,key=lambda x:x[0].encode()))
        sha=hashlib.sha1(b"tree "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
        trees.append(dict(path=path.rstrip("/"),sha=sha,entries=len(entries)));return sha
    return go(root,""),trees
def descriptor_model(m,root,files,manifest,current=False):
    """Expected bytes only. No actual_copy_receipt or proof process is executed."""
    ctx=m.read_context(root);plan=ctx["NEW20_FULL22_PLAN.json"];old=ctx["ACCEPTED_OLD57_INPUTS.json"]
    selected=m.selected_files(old);rows=[];endpoints=[]
    for r in plan["modules"]:
        prefix="targets/"+r["module"].split(".")[-1]+"/";meta=json.loads(files[prefix+"ENDPOINTS.json"]["content"])
        rows.append(dict(index=r["index"],module=r["module"],imports=r["literal_imports"],
            source_sha256=r["source"]["sha256"],source_bytes=r["source"]["bytes"],source_git_blob=r["source"]["git_blob"],
            source_origin=r["selected_source_authority"] if current else r["original_source_authority"],canonical_source=r["source"],
            source_path="work/"+r["module"].replace(".","/")+".lean",audit_path=prefix+"ImportedAudit.lean.txt",
            audit_sha256=r["audit"]["sha256"],audit_bytes=r["audit"]["bytes"],audit_git_blob=r["audit"]["git_blob"],
            metadata_path=prefix+"ENDPOINTS.json",metadata_pin=core(r["endpoints_file"]),endpoints=meta["endpoints"],
            type_examples=meta["type_examples"],audit_header=meta["audit_header"],audit_query_order="examples_then_queries",
            original_audit_layout=r["original_audit_layout"],full_endpoint_count=r["full_endpoint_count"]))
        endpoints.extend(meta["endpoints"])
    validation=dict(schema="p196-actual20-frozen-input-validation-v1",status="PASS_SOURCE_AND_DESCRIPTOR_DATA_ONLY",
        canonical_commit=m.CANONICAL,plan=m.PLAN_PIN,accepted_inventory=m.OLD_PIN,root_input_checks=m.CHECKS_PIN,current_accepted_api_bindings=m.API_PIN,
        scope=m.SCOPE,new_order=plan["new_order"],old_order=old["old_order"],full_endpoints=endpoints,
        source_policy_checked_new_modules=20,full_audits_exact=20,old_source_bodies_checked=57,selected_trace_policy=old["trace_policy"],
        native_processes=0,old_binary_body_validation="Performed separately by actual_copy_receipt; descriptors alone do not validate objects")
    control,generated=m.prepare_model(root,json.loads(manifest["content"]),manifest["content"].encode(),ctx,rows,selected,validation)
    return control,generated,rows,selected,validation
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--inputs",type=Path,required=True);ap.add_argument("--output",type=Path,required=True);args=ap.parse_args()
    inp,out=args.inputs,args.output;check(not out.exists(),"Fresh output directory");out.mkdir(parents=True)
    baseline_raw=(inp/"BASELINE_PROPOSAL.json").read_bytes();b=json.loads(baseline_raw);ctx=json.loads((inp/"AUTHOR_CONTEXT.json").read_bytes())
    check(pin(baseline_raw)==core(ctx["baseline_transfer"]["proposal"]),"Exact original proposal")
    source_raw=(inp/"SOURCE_PACKET.json").read_bytes();review_raw=(inp/"SOURCE_REVIEW.json").read_bytes();sp=json.loads(source_raw);review=json.loads(review_raw)
    check(pin(source_raw)==ctx["source_packet_pin"],"Exact Root source packet")
    check(pin(review_raw)==ctx["source_review_pin"],"Exact independent source review")
    original_review_raw=(inp/"ORIGINAL_CONTROLLER_REVIEW.json").read_bytes()
    check(pin(original_review_raw)["git_blob"]=="3c6a54480c2fc6ab0e5f61ae25915beaeac240c2","Genuine original controller review")
    check(review["status"]=="PASS_SOURCE_DELTA_API_NATIVE_PENDING" and not review["correction_requested"],"Actual independent source verdict")
    repair=json.loads(sp["files"]["REPAIR.json"]["content"])
    op_raw=b["files"]["provenance/NEW20_FULL22_PLAN.json"]["content"];op=json.loads(op_raw)
    oo_raw=b["files"]["provenance/BUNDLE_ORIGIN.json"]["content"];oo=json.loads(oo_raw)
    om=json.loads(b["manifest"]["content"])
    for p,r in b["files"].items():
        check(pin(r["content"])==core(r) and om["files"][p]==core(r),"Original inline pin and manifest",path=p)
    for p,r in b["immutable_references"].items():check(om["files"][p]==r["pin"],"Original119 selected reference",path=p)
    oldleaves={**{p:core(r) for p,r in b["files"].items()},**{p:r["pin"] for p,r in b["immutable_references"].items()},"payload_manifest.json":core(b["manifest"])}
    actual=ctx["baseline_actual_tree"];leaves={r["path"]:r for r in actual["tree"] if r["type"]=="blob"}
    check(not actual["truncated"] and set(leaves)==set(oldleaves) and len(leaves)==197,"Complete actual original197 tree")
    for p,r in oldleaves.items():check(leaves[p]["sha"]==r["git_blob"] and leaves[p]["size"]==r["bytes"],"Actual original leaf",path=p)
    check(ctx["baseline_actual_candidate"]["sha"]=="db7b9622445ad439e6a206e1f700a370bdae95c7","Actual original failed candidate")
    check(ctx["repair_owner"]["sha"]==OWNER,"Actual repair-owner commit")
    owner={r["path"]:r for r in ctx["repair_owner_directory"]};check(len(owner)==15,"Published15 source-owner entries")
    files=copy.deepcopy(b["files"]);plan=copy.deepcopy(op);origin=copy.deepcopy(oo);bindings={}
    for i,(row,delta) in enumerate(zip(plan["modules"],repair["modules"])):
        module=row["module"];stem=module.split(".")[-1];prefix="targets/"+stem+"/"
        check(delta["module"]==module and delta["index"]==i,"Ordered repair target",module=module)
        original=sp["files"]["original/"+stem+".lean.txt"]
        check(pin(original["content"])==core(row["source"]) and original["content"]==files[prefix+"source.lean.txt"]["content"],"Complete original source exact",module=module)
        changed=delta["source_changed"];current=sp["files"][("repaired/" if changed else "original/")+stem+".lean.txt"]
        check(pin(current["content"])==core(delta["repaired_source"]),"Current reviewed body exact",module=module)
        text=original["content"]
        for edit in reversed(delta["changes"]):
            offset=edit["old_offset"];check(text[offset:offset+len(edit["old"])]==edit["old"],"Exact reviewed edit position",module=module)
            text=text[:offset]+edit["new"]+text[offset+len(edit["old"]):]
        check(text==current["content"],"Reviewed source delta reproduced",module=module)
        ref=OWNER if changed else CANONICAL
        path=REPAIR_DIR+"/repaired/"+stem+".lean.txt" if changed else row["source"]["path"]
        if changed:check(owner[path]["sha"]==current["git_blob"] and owner[path]["size"]==current["bytes"],"Actual source owner/path exact",module=module)
        binding=dict(original={**core(row["source"]),"path":row["source"]["path"],"ref":CANONICAL},
                     current={**core(current),"path":path,"ref":ref},original_source_authority=copy.deepcopy(row["original_source_authority"]),repaired=changed)
        bindings[module]=binding;row["source"]=binding["current"];row["selected_source_authority"]=dict(ref=ref,path=path);row["native_status"]="R1_NATIVE_PENDING"
        files[prefix+"source.lean.txt"]=entry(current["content"]);origin["files"][prefix+"source.lean.txt"]=core(current)
        for field,name in [("audit","ImportedAudit.lean.txt"),("endpoints_file","ENDPOINTS.json")]:
            check(core(row[field])==core(delta[field]) and files[prefix+name]==b["files"][prefix+name],"Literal original audit and metadata exact",module=module,field=field)
        meta=json.loads(files[prefix+"ENDPOINTS.json"]["content"])
        if "source" in meta:check(core(meta["source"])==core(binding["original"]),"Literal metadata retains authenticated original source pin",module=module)
        check(row["endpoints"]==delta["endpoints"] and row["full_endpoint_count"]==delta["full_endpoint_count"],"Full endpoint inventory exact",module=module)
    check(len(bindings)==20 and sum(r["repaired"] for r in bindings.values())==15,"Exactly15 repaired/five unchanged")
    custody={"ROOT_FAILURE_REPORT.json":ctx["failure_report"],**ctx["failure_custody"],**{"selected-originals/"+p:r for p,r in ctx["selected_originals"].items()}}
    first="targets/"+plan["modules"][0]["module"].split(".")[-1]+"/"
    custody["source-original.lean.txt"]=b["files"][first+"source.lean.txt"]["content"];custody["full-audit.lean.txt"]=b["files"][first+"ImportedAudit.lean.txt"]["content"]
    check(len(ctx["selected_originals"])==7,"Only seven already preserved original diagnostic texts")
    plan["status"]="ROOT_REPAIRED_CURRENT_SOURCES_NATIVE_PENDING"
    plan["source_revision"]=dict(schema="P196_ACTUAL20_AUTHENTICATED_SOURCE_REVISION_R1",owner=OWNER,directory=REPAIR_DIR,
        original_candidate=ctx["baseline_actual_candidate"]["sha"],original_payload_tree=b["payload_tree"],original_proposal=pin(baseline_raw),
        original_proposal_transfer=ctx["baseline_transfer"],source_packet=entry(source_raw),independent_source_review=entry(review_raw),
        source_bindings=bindings,original_plan=entry(op_raw),original_bundle_origin=entry(oo_raw),original_controller_independent_review=pin(original_review_raw),
        original_failure_custody=dict(commit=OWNER,prefix="reports/research/Direct196Nongrowth/ActualPairedAncestryTwenty/51985020796_1",
            files={p:entry(r) for p,r in custody.items()},selected_original_tree=ctx["selected_original_tree"],
            archive_status="Root ZIP1 spent and saved in Library; full600-member semantic extraction not claimed here; no new acquisition",native_prefix_accepted=0),
        metadata_policy="Literal ENDPOINTS and all22 full types remain unchanged. Their embedded old source pins bind original mappings; current source bytes and owner paths are separately authenticated.",
        original_inventory_context="canonical_commit and authority_commit retain original18e/685 accepted-input snapshots; current source locations are explicit twenty source bindings.",native_or_provider_work_by_author=0)
    plan_raw=dumps(plan);files["provenance/NEW20_FULL22_PLAN.json"]=entry(plan_raw)
    origin["new_plan"]=pin(plan_raw);origin["files"]["NEW20_FULL22_PLAN.json"]=pin(plan_raw)
    origin["status"]="CURRENT_SOURCE_REVISION_R1_WITH_ORIGINAL_INVENTORY_RETAINED"
    origin["source_revision"]=dict(owner=OWNER,source_packet=pin(source_raw),source_review=pin(review_raw),source_bindings=bindings,original_origin=pin(oo_raw))
    files["provenance/BUNDLE_ORIGIN.json"]=entry(dumps(origin))
    adapter=b["files"]["frozen_input_binding.py"]["content"]
    old_line=next(s for s in adapter.splitlines(keepends=True) if s.startswith("PLAN_PIN = "))
    new_line="PLAN_PIN = "+json.dumps(pin(plan_raw))+"\n"
    adapter=rewrite("frozen_input_binding.py",adapter,old_line,new_line)
    adapter=rewrite("frozen_input_binding.py",adapter,'BRANCH = "'+b["branch"]+'"\n','BRANCH = "'+BRANCH+'"\n')
    adapter=rewrite("frozen_input_binding.py",adapter,new_line,new_line+"CURRENT_SOURCE_BINDINGS = "+repr(bindings)+"\n")
    old_block='''        for field, name in [("source", "source.lean.txt"), ("audit", "ImportedAudit.lean.txt"), ("endpoints_file", "ENDPOINTS.json")]:
            require(row[field]["path"] == CANONICAL_DIRECTORY + "/" + prefix + name, "Canonical target path differs")
            require(context["BUNDLE_ORIGIN.json"]["files"][prefix + name] == core_pin(row[field]), "Root body inventory differs")
'''
    new_block='''        current = CURRENT_SOURCE_BINDINGS[module]
        require(plan["source_revision"]["source_bindings"] == CURRENT_SOURCE_BINDINGS,
                "Authenticated source-revision map differs")
        require(row["source"] == current["current"]
                and row["selected_source_authority"] == {"ref": current["current"]["ref"], "path": current["current"]["path"]}
                and row["original_source_authority"] == current["original_source_authority"],
                "Actual current source owner, path, or original authority differs")
        require(context["BUNDLE_ORIGIN.json"]["source_revision"]["source_bindings"] == CURRENT_SOURCE_BINDINGS,
                "Bundle source-revision map differs")
        require(context["BUNDLE_ORIGIN.json"]["files"][prefix + "source.lean.txt"] == core_pin(current["current"]),
                "Current source body inventory differs")
        for field, name in [("audit", "ImportedAudit.lean.txt"), ("endpoints_file", "ENDPOINTS.json")]:
            require(row[field]["path"] == CANONICAL_DIRECTORY + "/" + prefix + name, "Canonical target path differs")
            require(context["BUNDLE_ORIGIN.json"]["files"][prefix + name] == core_pin(row[field]), "Root body inventory differs")
'''
    adapter=rewrite("frozen_input_binding.py",adapter,old_block,new_block)
    old_meta='''        require(meta["module"] == module and meta["endpoints"] == row["endpoints"], "Current endpoint metadata differs")
'''
    adapter=rewrite("frozen_input_binding.py",adapter,old_meta,old_meta+'''        if "source" in meta:
            require(core_pin(meta["source"]) == core_pin(current["original"]),
                    "Preserved endpoint metadata must bind the original source pin")
''')
    adapter=rewrite("frozen_input_binding.py",adapter,'"source_origin": row["original_source_authority"], "canonical_source": row["source"],',
                    '"source_origin": row["selected_source_authority"], "canonical_source": row["source"],')
    files["frozen_input_binding.py"]=entry(adapter)
    template=b["files"]["workflow.template.yml"]["content"]
    for before,after in [(b["branch"],BRANCH),(b["directory"],DIRECTORY),(b["workflow_path"],WORKFLOW),
            ("name: Serotine91 Actual Paired Ancestry Twenty Full22","name: Serotine91 Actual Paired Ancestry Twenty R1 Full22"),
            ("group: serotine91-actual-paired-ancestry\n","group: serotine91-actual-paired-ancestry-r1\n")]:
        template=rewrite("workflow.template.yml",template,before,after,template.count(before))
    files["workflow.template.yml"]=entry(template)
    check(set(files)==set(b["files"]) and len(files)==77,"Same77 inline current paths")
    preserved_functions=0
    for name,row in files.items():
        if not name.endswith(".py"):continue
        old_functions=spans(b["files"][name]["content"]);new_functions=spans(row["content"])
        check(set(old_functions)==set(new_functions),"Exact Python function inventory",path=name)
        for name2,body in old_functions.items():
            if name=="frozen_input_binding.py" and name2=="validate_texts":continue
            check(body==new_functions[name2],"Executable function body byte-exact",path=name,function=name2);preserved_functions+=1
    check(all(row==b["files"][name] for name,row in files.items() if name.endswith(".py") and name!="frozen_input_binding.py"),"Other eight Python files byte-exact")
    manifest=copy.deepcopy(om)
    manifest["files"]={name:core(files[name]) if name in files else r for name,r in om["files"].items()}
    manifest_raw=dumps(manifest);manifest_entry=entry(manifest_raw)
    current_leaves={**{p:core(r) for p,r in files.items()},**{p:r["pin"] for p,r in b["immutable_references"].items()},"payload_manifest.json":core(manifest_entry)}
    tree,trees=git_tree(current_leaves)
    for prefix,bodyfiles in [("baseline-text-payload",b["files"]),("payload",files)]:
        for name,row in bodyfiles.items():write(out/prefix/name,row["content"])
    write(out/"payload/payload_manifest.json",manifest_raw);write(out/"baseline-text-payload/payload_manifest.json",b["manifest"]["content"])
    bm=load_binding(out/"baseline-text-payload/frozen_input_binding.py","actual20_original_binding")
    bc,_,_,_,_=descriptor_model(bm,out/"baseline-text-payload",b["files"],b["manifest"])
    check(dumps(bc).decode()==b["expected_prepared_control"]["content"],"Entire actual-original1600181 control reconstructed before R1",control=pin(dumps(bc)))
    m=load_binding(out/"payload/frozen_input_binding.py","actual20_r1_binding")
    control,generated,rows,selected,validation=descriptor_model(m,out/"payload",files,manifest_entry,True)
    control_raw=dumps(control)
    check(len(control["files"])==219 and control["scope"]==b["scope"],"Same219 prepared paths and exact20/full22/57 scope")
    check(control["dependencies"]==bc["dependencies"],"Entire old57 control context byte-equivalent")
    check(all(control["files"][name]==bc["files"][name] for name in selected),"All119 selected old file pins exact")
    workflow=template.replace("__PAYLOAD_MANIFEST_SHA256__",pin(manifest_raw)["sha256"]).replace("__PREPARED_CONTROL_SHA256__",pin(control_raw)["sha256"])
    check("__PAYLOAD_" not in workflow and "__PREPARED_" not in workflow,"Current rendered workflow pins complete")
    changed=[p for p in current_leaves if current_leaves[p]!=oldleaves[p]]
    retention={p:dict(pin=r,retention="current-byte-exact" if current_leaves[p]==r else "original-failed-candidate-and-complete-baseline-proposal",
            actual_original_candidate="db7b9622445ad439e6a206e1f700a370bdae95c7",actual_original_payload_path=b["directory"]+"/"+p) for p,r in oldleaves.items()}
    proposal=dict(schema="P196_ACTUAL20_R1_CONTROLLER_PROPOSAL_V1",status="FROZEN_AUTHOR_DATA_CHECKED_INDEPENDENT_REVIEW_PENDING",
        repository="taco-jpg/p196-algorithm",required_primary_parent=OWNER,original_failed_candidate="db7b9622445ad439e6a206e1f700a370bdae95c7",
        branch=BRANCH,directory=DIRECTORY,workflow_path=WORKFLOW,scope=b["scope"],files=files,immutable_references=copy.deepcopy(b["immutable_references"]),
        manifest=manifest_entry,expected_prepared_control=entry(control_raw),workflow=entry(workflow),payload_tree=tree,payload_trees=trees,
        original197_retention=retention,baseline_proposal=pin(baseline_raw),baseline_transfer=ctx["baseline_transfer"],
        original_controller_review=pin(original_review_raw),source_packet=pin(source_raw),independent_source_review=pin(review_raw),
        code_delta=RECIPES,changed_payload_paths=changed,
        data_validation_delta="Only frozen_input_binding.validate_texts changes: exact current owner/path mapping plus retained original metadata source pins. Three module-level data changes: branch, plan pin, authenticated20-source map. Every other Python function and all native logic remain exact.",
        execution_qualification=dict(python_ast_all_current_scripts=True,original_whole_control_reconstructed=True,current_control_descriptor_model_only=True,
            source_policy_and_negative_suite="Separate author_check.py result",old_object_or_trace_bodies_read=0,native_processes=0,provider_original_acquisitions=0,candidate_ref_actions=0,
            model_receipts="Generated expected copy/validation receipt bytes are models until production validation hashes actual selected bytes."),
        required_independent_review=True,activation_owner="Root only",review_and_publication_metadata_outside_strict_payload=True,original_intake=copy.deepcopy(b["original_intake"]))
    write(out/"READY_PROPOSAL.json",dumps(proposal));write(out/"PREPARED_CONTROL.json",control_raw);write(out/"WORKFLOW.yml",workflow)
    write(out/"CONTROLLER_DELTA.json",dumps(dict(recipes=RECIPES,changed_payload_paths=changed,original197_retention=retention,
        only_changed_python_function="frozen_input_binding.validate_texts",public_types_and_all20_audit_bodies_unchanged=True,current_source_locations=bindings)))
    write(out/"MODEL_VALIDATION_EXPECTED.json",dumps(validation))
    for name,body in generated.items():write(out/"model-generated"/name,body)
    report=dict(schema="P196_ACTUAL20_R1_AUTHOR_CONSTRUCTION_V1",status="PASS_DATA_CONSTRUCTION",check_count=len(CHECKS),checks=CHECKS,
        scope=b["scope"],current_inline=77,old_references=119,strict_leaves=197,tree=tree,preserved_python_function_bodies=preserved_functions,
        changed_paths=changed,control=pin(control_raw),manifest=pin(manifest_raw),workflow=pin(workflow),native=0,provider_original=0,old_binary_body_reads=0,
        qualification="Real Python AST and exact descriptor model; separate source validation and rejection suite required.")
    (out/"AUTHOR_CONSTRUCTION.json").write_bytes(dumps(report))
    print(json.dumps({k:report[k] for k in ["status","check_count","strict_leaves","tree","control","manifest","native"]},sort_keys=True))
if __name__=="__main__":main()
