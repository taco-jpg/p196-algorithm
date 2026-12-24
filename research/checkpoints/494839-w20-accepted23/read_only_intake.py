from pathlib import Path,PurePosixPath
import collections,hashlib,json,tarfile,zipfile,zstandard
root=Path("/tmp/p196_post50_accepted23_51667614269");out=root/"retention";out.mkdir(exist_ok=True)
sha=lambda d:hashlib.sha256(d).hexdigest()
def allowed(name):
    p=PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts and "\\" not in name
def archive(zipname,folder):
    dest=out/folder;dest.mkdir(exist_ok=True)
    with zipfile.ZipFile(root/zipname) as z:
        cache=json.loads(z.read("cache-files.json"));doc=json.loads(z.read("artifact-source.json"))
        raw=z.read("lake.tar.zst")
        assert len(raw)==doc["archive_bytes"] and sha(raw)==doc["archive_sha256"]
        for name in z.namelist():
            allowed(name)
            if name=="lake.tar.zst":continue
            p=dest/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(z.read(name))
        seen={};stored={}
        with z.open("lake.tar.zst") as compressed,zstandard.ZstdDecompressor().stream_reader(compressed) as stream,tarfile.open(fileobj=stream,mode="r|") as tar:
            for m in tar:
                allowed(m.name)
                assert m.isfile() and not m.issym() and not m.islnk() and m.name in cache["files"] and m.name not in seen
                data=tar.extractfile(m).read();pin=cache["files"][m.name]
                assert len(data)==pin["bytes"] and sha(data)==pin["sha256"]
                seen[m.name]=pin
                if m.name.endswith((".olean",".trace")) or m.name==".lake/kernel-replay-ok.json":stored[m.name]=data
        assert seen==cache["files"]
    return doc,cache,stored
full,fc,fs=archive("closure.zip","full-closure")
compact,cc,cs=archive("accepted.zip","compact")
rawdir=out/"compact";v=json.loads((rawdir/"verification.json").read_bytes());b=json.loads((rawdir/"cache-binding.json").read_bytes());r=json.loads((rawdir/"resource-monitor.json").read_bytes())
cfg=json.loads((out/"full-closure/evidence/INPUTS.json").read_bytes())
prior=json.loads((out/"full-closure/evidence/w20-foundation50-intake.json").read_bytes())
partial=json.loads((out/"full-closure/evidence/w20-partial23-intake.json").read_bytes())
selected=set(v["requested_build_modules"]);accepted=v["phases"]["kernel_replay"]["accepted_module_keys"]
assert len(selected)==23 and len(v["requested_audit_projects"])==13 and set(accepted)==selected
assert v["source_commit"]==full["source_commit"]==compact["source_commit"]=="b1388a5bee75b4e02b317659ccc5754b7f4ddf69"
assert v["status"]=="passed" and v["errors"]==[] and all(p["status"]=="passed" for p in v["phases"].values())
assert v["phases"]["kernel_replay"]["requested_replay_count"]==23 and v["phases"]["kernel_replay"]["accepted_unchanged_count"]==0
audits=v["endpoint_audits"];assert sum(len(x["requested"]) for x in audits.values())==70
assert all(set(a)<=set(cfg["allowed_axioms"]) for g in audits.values() for a in g["observed_axioms"].values())
toolchain=(out/"full-closure/evidence/lean-toolchain").read_text().strip()
assert toolchain==v["toolchain"]
assert full["current_import_closure_sha256"]==cfg["preservation_import_closure_sha256"]
for module,digest in full["current_import_closure_sha256"].items():
    assert sha((out/"full-closure/sources/lean"/(module.replace(".","/")+".lean")).read_bytes())==digest
assert len(full["current_import_closure_sha256"])==110
ledger_raw=fs[".lake/kernel-replay-ok.json"];ledger=json.loads(ledger_raw)
assert ledger_raw==cs[".lake/kernel-replay-ok.json"]
(out/"actual-ledger.json").write_bytes(ledger_raw)
old_raw=Path("/tmp/p196_post50_23_failure_51664253620/retention/actual-ledger.json").read_bytes()
assert sha(old_raw)==partial["ledger_before_sha256"]==partial["ledger_after_sha256"]
old=json.loads(old_raw);assert not selected.intersection(old)
assert ledger==dict(old,**accepted)
objects={}
for module,source_hash in full["current_import_closure_sha256"].items():
    stem=".lake/build/lib/lean/"+module.replace(".","/")
    o=stem+".olean";t=stem+".trace";assert o in fs and t in fs
    h=hashlib.sha256(toolchain.encode());h.update(fs[o]);h.update(fs[t]);key=h.hexdigest()
    objects[module]={"actual_object_key":key,"source_sha256":source_hash,
      "olean_sha256":sha(fs[o]),"trace_sha256":sha(fs[t]),"saved_ledger_value":ledger.get(module),
      "saved_ledger_matches":ledger.get(module)==key}
    if module in selected:
        assert key==ledger[module]==accepted[module]==compact["objects"][module]["accepted_key"]
        assert fs[o]==cs[o] and fs[t]==cs[t]
        assert objects[module]["olean_sha256"]==compact["objects"][module]["olean_sha256"]
        assert objects[module]["trace_sha256"]==compact["objects"][module]["trace_sha256"]
    else:
        assert key==prior["objects"][module]["actual_object_key"]
        assert r["module_totals_seconds"].get(module,0)==0
for path,pin in cc["files"].items():
    fp=fc["files"][path]
    assert set(fp)==set(pin)|{"resolved_source"} and all(fp[k]==value for k,value in pin.items())
    assert fp["resolved_source"]==r["repository_root"]+"/lean/"+path
assert len(objects)==110 and len(cc["files"])==162 and len(fc["files"])==771
assert r["status"]=="passed" and r["violations"]==[] and r["canonical_returncode"]==0
compiles=[x for x in r["invocations"] if x["kind"]=="compile" and x["module"] in objects]
assert {x["module"] for x in compiles}=={"P196.W20ScalarT240.Terminal53B13Fifths","P196.W20ScalarT240.Terminal53B13Reduced"}
replays=collections.Counter(x["module"] for x in r["invocations"] if x["kind"]=="replay" and x["module"] in selected)
assert dict(replays)=={m:1 for m in selected}
assert len(partial["objects"])==21 and set(partial["objects"])<=selected
for module,priorobj in partial["objects"].items():
    obj=objects[module];cost=b["current_object_resource_costs"][module]
    assert all(obj[k]==priorobj[k] for k in ["actual_object_key","olean_sha256","trace_sha256"])
    assert cost["recognized_prior_compile_seconds"]==priorobj["recognized_prior_compile_seconds"]
    assert cost["recognized_current_compile_replay_seconds"]==r["module_totals_seconds"][module]
    assert cost["known_same_object_compile_replay_seconds"]==cost["recognized_prior_compile_seconds"]+cost["recognized_current_compile_replay_seconds"]
    assert cost["known_same_object_compile_replay_seconds"]<=1200
for module,key in b["accepted50_module_keys"].items():assert key==objects[module]["actual_object_key"]==ledger[module]
assert len(b["accepted50_module_keys"])==50
holes=sorted(m for m,o in objects.items() if not o["saved_ledger_matches"])
record={"schema":"p196-accepted23-full110-object-intake-v1","status":"MATHEMATICAL_ACCEPTANCE_AUTHENTICATED_PUBLICATION_PENDING",
 "source_commit":v["source_commit"],"run_id":51667614269,"job_id":159711819874,
 "selected_modules":23,"projects":13,"endpoint_audits":70,"first_official_replays":23,"selected_replay_reuse":0,
 "prior_unreplayed_objects_reused":21,"new_compilations":2,"foundation_objects_unchanged":87,
 "accepted50_keys_preserved":50,"objects":objects,"unselected_ledger_mismatches":holes,
 "compact_members":162,"full_closure_members":771,"compact_full_selected_bytes_identical":True,
 "full_closure_original_label":full["status"],"actual_ledger_sha256":sha(ledger_raw),"actual_ledger_bytes":len(ledger_raw),
 "actual_ledger_transition":"Exact original serialized-map entries plus the23 real official accepted keys",
 "resource_status":r["status"],"resource_violations":r["violations"],
 "max_current_selected_module_seconds":max(r["module_totals_seconds"][m] for m in selected),
 "max_known_same_object_selected_seconds":max(x["known_same_object_compile_replay_seconds"] for x in b["current_object_resource_costs"].values()),
 "max_sampled_rss_bytes":r["max_tree_sampled_rss_bytes"],"max_sampled_virtual_bytes":r["max_tree_sampled_virtual_bytes"],
 "raw_verification_sha256":sha((rawdir/"verification.json").read_bytes()),
 "raw_resource_sha256":sha((rawdir/"resource-monitor.json").read_bytes()),
 "raw_binding_sha256":sha((rawdir/"cache-binding.json").read_bytes()),
 "cache_installed":False,"ledger_modified_by_intake":False,"compiler_or_checker_executed_by_intake":False}
(out/"OBJECT_INVENTORY.json").write_text(json.dumps(record,indent=2,sort_keys=True)+"\n")
print(json.dumps({k:v for k,v in record.items() if k!="objects"},sort_keys=True))
