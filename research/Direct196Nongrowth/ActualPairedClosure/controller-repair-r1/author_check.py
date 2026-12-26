#!/usr/bin/env python3
"""Actual data-only validation/rejection suite; no native tools or old binary fixtures."""
import argparse,copy,hashlib,importlib.util,json,sys
from pathlib import Path
sys.dont_write_bytecode=True
def pin(raw):
    if isinstance(raw,str):raw=raw.encode()
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest())
def dumps(v):return (json.dumps(v,ensure_ascii=False,indent=2)+"\n").encode()
def core(v):return {k:v[k] for k in ("bytes","sha256","git_blob")}
def load(path,label):
    s=importlib.util.spec_from_file_location(label,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--root",type=Path,required=True);ap.add_argument("--old-sources",type=Path,required=True);args=ap.parse_args()
    root=args.root;payload=root/"payload";baseline=root/"baseline-text-payload"
    proposal=json.loads((root/"READY_PROPOSAL.json").read_bytes())
    construction=json.loads((root/"AUTHOR_CONSTRUCTION.json").read_bytes())
    checks=[];negatives=[]
    def check(ok,name,**e):
        if not ok:raise AssertionError(name)
        checks.append(dict(name=name,passed=True,**({"evidence":e} if e else {})))
    raw=args.old_sources.read_bytes();old_sources=json.loads(raw)
    check(len(old_sources)==57 and pin(raw)["sha256"]=="b5392171d00740452d14d59bd3b7519bcf9d0bf2bdc4071e8fa3471c2ae088b2","Exact Root restored old-source-only map")
    old=json.loads((payload/"provenance/ACCEPTED_OLD57_INPUTS.json").read_bytes())
    check(set(old_sources)==set(old["old_order"]),"Whole old57 source selection")
    for module,text in old_sources.items():
        expected=core(old["modules"][module]["source"]);body=text.encode()
        check(pin(body)==expected,"Whole actual accepted source bytes match frozen pin",module=module)
        for directory in [baseline,payload]:
            p=directory/"work"/(module.replace(".","/")+".lean");p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(body)
            check(p.read_bytes()==body,"Exact restored source-only readback",module=module,context=directory.name)
    check(sum(len(v.encode()) for v in old_sources.values())==965614,"Exact965614 source bytes")
    check(not any(payload.rglob("*.olean")) and not any(payload.rglob("*.trace")),"No old binary or trace body materialized")
    bm=load(baseline/"frozen_input_binding.py","original_data_binding")
    bc=bm.read_context(baseline);br,bs,bv=bm.validate_texts(baseline,bc)
    mb=json.loads((baseline/"payload_manifest.json").read_bytes());mbr=(baseline/"payload_manifest.json").read_bytes()
    reconstructed,unused=bm.prepare_model(baseline,mb,mbr,bc,br,bs,bv)
    check(pin(dumps(reconstructed))=={"bytes":1600181,"sha256":"3cb6ee3a3cdd29c1665c6974f863f0d59671d05604539e88b402ace95ecbd852","git_blob":"81cd0bb3f26ebe21f06e34fdce52d1961d0dc358"},
          "Actual old original source-policy and exact whole prepared-control reconstruction")
    m=load(payload/"frozen_input_binding.py","r1_data_binding")
    c=m.read_context(payload);rows,selected,validation=m.validate_texts(payload,c)
    expected_validation=json.loads((root/"MODEL_VALIDATION_EXPECTED.json").read_bytes())
    check(validation==expected_validation,"Actual source validation equals recorded expected model")
    manifest_raw=(payload/"payload_manifest.json").read_bytes();manifest=json.loads(manifest_raw)
    control,generated=m.prepare_model(payload,manifest,manifest_raw,c,rows,selected,validation)
    check(dumps(control)==(root/"PREPARED_CONTROL.json").read_bytes(),"Actual Python source-backed full current-control reconstruction")
    check(len(rows)==20 and sum(r["full_endpoint_count"] for r in rows)==22,"All20/new22 original endpoints")
    check(len(selected)==119 and sum(p.endswith(".trace") for p in selected)==5,"Old57/119 exact selection and five selected traces")
    check(control["dependencies"]==reconstructed["dependencies"],"Whole original57 dependency descriptors exact")
    check(m.required_payload_files(c)==set(manifest["files"]),"Strict196 plus manifest membership fixed")
    check(set(m.members(payload))==set(proposal["files"])|{p for p in selected if p.endswith(".lean")}|{"payload_manifest.json"},
          "Local fixture has only current text and57 actual source bodies")
    for row in rows:
        module=row["module"];bound=m.CURRENT_SOURCE_BINDINGS[module]
        check(row["canonical_source"]==bound["current"] and row["source_origin"]=={"ref":bound["current"]["ref"],"path":bound["current"]["path"]},
              "Current installed control row names actual source owner and path",module=module)
        check(row["metadata_pin"]==core(next(r for r in c["NEW20_FULL22_PLAN.json"]["modules"] if r["module"]==module)["endpoints_file"]),
              "Original metadata pin retained",module=module)
    check(sum(v["repaired"] for v in m.CURRENT_SOURCE_BINDINGS.values())==15,"Fifteen repaired/five original locations")
    for p,raw2 in generated.items():
        check(raw2==(root/"model-generated"/p).read_bytes(),"Actual generated model text exact",path=p)
    def reject(name,fn):
        try:fn()
        except (ValueError,KeyError,AssertionError,FileNotFoundError) as err:
            negatives.append(dict(name=name,rejected=True,error_type=type(err).__name__,message=str(err)))
        else:raise AssertionError("Negative case accepted: "+name)
    def mutate_context(name,fn):
        changed=copy.deepcopy(c);fn(changed);reject(name,lambda:m.validate_texts(payload,changed))
    def mutate_file(name,rel,newbody,fn=None):
        p=payload/rel;original=p.read_bytes();p.write_bytes(newbody)
        try:reject(name,fn or (lambda:m.read_context(payload)))
        finally:p.write_bytes(original)
    first=c["NEW20_FULL22_PLAN.json"]["modules"][0];module=first["module"]
    mutate_context("Old source path cannot masquerade as current repaired path",lambda d:d["NEW20_FULL22_PLAN.json"]["modules"][0]["source"].update(path=m.CURRENT_SOURCE_BINDINGS[module]["original"]["path"],ref=m.CANONICAL))
    mutate_context("Current source owner cannot be relabeled18e",lambda d:d["NEW20_FULL22_PLAN.json"]["modules"][0]["source"].update(ref=m.CANONICAL))
    mutate_context("Selected source authority mismatch rejected",lambda d:d["NEW20_FULL22_PLAN.json"]["modules"][0]["selected_source_authority"].update(ref=m.CANONICAL))
    mutate_context("Original source authority cannot be overwritten by current owner",lambda d:d["NEW20_FULL22_PLAN.json"]["modules"][0]["original_source_authority"].update(ref=m.CANONICAL))
    mutate_context("Authenticated current mapping rejects pin substitution",lambda d:d["NEW20_FULL22_PLAN.json"]["source_revision"]["source_bindings"][module]["current"].update(sha256="0"*64))
    mutate_context("Bundle source map rejects alternative owner",lambda d:d["BUNDLE_ORIGIN.json"]["source_revision"]["source_bindings"][module]["current"].update(ref=m.CANONICAL))
    mutate_context("Source file inventory rejects old bytes",lambda d:d["BUNDLE_ORIGIN.json"]["files"]["targets/"+module.split(".")[-1]+"/source.lean.txt"].update(sha256="0"*64))
    mutate_context("Original audit canonical path remains enforced",lambda d:d["NEW20_FULL22_PLAN.json"]["modules"][0]["audit"].update(path="wrong/audit"))
    mutate_context("Original metadata canonical path remains enforced",lambda d:d["NEW20_FULL22_PLAN.json"]["modules"][0]["endpoints_file"].update(path="wrong/metadata"))
    mutate_context("Full endpoint count cannot be reduced",lambda d:d["NEW20_FULL22_PLAN.json"]["modules"][0].update(full_endpoint_count=0))
    mutate_context("New20 target order cannot change",lambda d:d["NEW20_FULL22_PLAN.json"]["new_order"].reverse())
    mutate_context("Old native execution is rejected",lambda d:d["ACCEPTED_OLD57_INPUTS.json"].update(old_native_processes=1))
    mutate_context("New scope cannot grow",lambda d:d["NEW20_FULL22_PLAN.json"].update(new_modules=21))
    mutate_context("Old selected trace policy cannot change",lambda d:d["ACCEPTED_OLD57_INPUTS.json"].update(trace_policy="INVALID_UNSELECTED_TRACE_ABSENCE_CLAIM"))
    mutate_context("Missing old source admission context is rejected",lambda d:d["ACCEPTED_OLD57_INPUTS.json"]["modules"][d["ACCEPTED_OLD57_INPUTS.json"]["old_order"][0]].update(acceptance=None,status="PENDING",accepted_key=None,report=None,carrier=None,copy_receipt=None))
    # This test changes the model metadata pin as well, isolating the original-source mapping guard.
    meta_row=next(r for r in c["NEW20_FULL22_PLAN.json"]["modules"] if m.CURRENT_SOURCE_BINDINGS[r["module"]]["repaired"] and "source" in json.loads((payload/("targets/"+r["module"].split(".")[-1]+"/ENDPOINTS.json")).read_bytes()))
    meta_rel="targets/"+meta_row["module"].split(".")[-1]+"/ENDPOINTS.json";meta_path=payload/meta_rel
    meta_original=meta_path.read_bytes();meta=json.loads(meta_original);meta["source"]=core(m.CURRENT_SOURCE_BINDINGS[meta_row["module"]]["current"]);changed_meta=dumps(meta)
    altered=copy.deepcopy(c);altered["NEW20_FULL22_PLAN.json"]["modules"][meta_row["index"]]["endpoints_file"].update(pin(changed_meta));altered["BUNDLE_ORIGIN.json"]["files"][meta_rel]=pin(changed_meta)
    mutate_file("Old ENDPOINTS cannot be silently relabeled with current source pin",meta_rel,changed_meta,lambda:m.validate_texts(payload,altered))
    planraw=(payload/"provenance/NEW20_FULL22_PLAN.json").read_bytes();mutate_file("Current plan pin blocks altered source-review authority","provenance/NEW20_FULL22_PLAN.json",planraw+b" ")
    source_rel="targets/"+module.split(".")[-1]+"/source.lean.txt"
    mutate_file("Current source whole-file hash enforced",source_rel,(payload/source_rel).read_bytes()+b"\n",lambda:m.validate_texts(payload,c))
    audit_rel="targets/"+module.split(".")[-1]+"/ImportedAudit.lean.txt"
    mutate_file("Full original audit byte guard",audit_rel,(payload/audit_rel).read_bytes()+b"\n",lambda:m.validate_texts(payload,c))
    oldmodule=old["old_order"][0];oldrel="work/"+oldmodule.replace(".","/")+".lean"
    mutate_file("Accepted old source whole-file hash guard",oldrel,(payload/oldrel).read_bytes()+b"\n",lambda:m.validate_texts(payload,c))
    new_object=payload/"work"/(module.replace(".","/")+".olean");new_object.parent.mkdir(parents=True,exist_ok=True);new_object.write_bytes(b"deliberate rejection sentinel; not an object")
    try:reject("Preexisting new-object sentinel rejected",lambda:m.validate_texts(payload,c))
    finally:new_object.unlink()
    reject("Actual old copy cannot pass without real binary bodies",lambda:m.actual_copy_receipt(payload,c,selected))
    reject("Production strict payload cannot pass descriptor-only fixture",lambda:m.validate_payload(payload,pin(manifest_raw)["sha256"]))
    reject("Incorrect manifest digest rejected",lambda:m.validate_payload(payload,"0"*64))
    reject("Unsafe traversal path rejected",lambda:m.relative("../escape"))
    reject("Malformed binary descriptor rejected",lambda:m.valid_pin(dict(bytes=-1,sha256="0"*64,git_blob="0"*40)))
    # Run the exact imported immutable source policy on one forbidden new declaration.
    policy=m.load_module("r1_negative_policy",payload/"lean_source.py");helper=m.load_module("r1_negative_helper",payload/"successor_gate.py")
    sourcebody=(payload/source_rel).read_bytes()
    reject("Axiom insertion rejected by original source policy",lambda:helper.validate_source(sourcebody+b"\naxiom unsound : False\n",policy,first["literal_imports"]))
    check(helper.NATIVE_PROCESSES==0,"No proof process during all source/policy rejection tests")
    # Full inverse recipes restore every changed control text.
    texts={p:r["content"] for p,r in proposal["files"].items()}
    for r in reversed(proposal["code_delta"]):
        check(pin(texts[r["path"]])==r["after"] and texts[r["path"]].count(r["new"])==r["count"],"Inverse recipe current identity",path=r["path"])
        texts[r["path"]]=texts[r["path"]].replace(r["new"],r["old"])
        check(pin(texts[r["path"]])==r["before"],"Inverse recipe prior identity",path=r["path"])
    for p in set(r["path"] for r in proposal["code_delta"]):check(texts[p]==(baseline/p).read_text(),"All recipes restore entire original control text",path=p)
    final=m.validate_texts(payload,m.read_context(payload))
    check(final==(rows,selected,validation),"All rejection fixtures restored; complete source validation passes again")
    report=dict(schema="P196_ACTUAL20_R1_AUTHOR_DATA_VALIDATION_V1",status="PASS_REAL_PYTHON_SOURCE_DATA_AND_NEGATIVE_VALIDATION",
        python=sys.version,construction_checks=construction["check_count"],checks=checks,check_count=len(checks),
        rejection_cases=negatives,rejection_count=len(negatives),scope=proposal["scope"],proposal=pin((root/"READY_PROPOSAL.json").read_bytes()),
        control=pin((root/"PREPARED_CONTROL.json").read_bytes()),source_policy_new20=True,actual_old_source_bodies=57,
        all20_original_audits_exact=True,current_source_mapping20=True,old_source_bytes=965614,
        binary_fixture_policy="No old object or trace bodies read or fabricated. Production actual_copy_receipt and strict payload correctly reject this text-only fixture; no positive binary-copy or native claim.",
        native=0,provider_original=0,candidate_ref=0,original_LOG_ZIP_counters_unchanged=True)
    output=root/"AUTHOR_DATA_VALIDATION.json";output.write_bytes(dumps(report));check(output.read_bytes()==dumps(report),"Whole author report readback")
    print(json.dumps({k:report[k] for k in ["status","construction_checks","check_count","rejection_count","control","native"]},sort_keys=True))
if __name__=="__main__":main()
