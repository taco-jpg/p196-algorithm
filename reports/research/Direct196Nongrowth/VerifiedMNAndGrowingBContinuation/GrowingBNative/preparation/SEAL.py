import pathlib,json,hashlib
B=pathlib.Path("/workspace/scratch/p196-388-NOPQ-compatibility-native-v111")
G=B/"growing-B";D=G/"publication-index"
def pin(p):
 b=p.read_bytes();return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()}
def save(name,v):
 p=D/name
 with p.open("x") as f:json.dump(v,f,ensure_ascii=False,indent=2);f.write(chr(10))
 return pin(p)
idx=json.loads((D/"UPLOAD_INDEX.json").read_text());whole={}
for name in ["PRE_NATIVE_READBACK.json","TERMINAL_READBACK.json"]:
 for x in json.loads((G/"preparation"/name).read_text())["records"]:
  p=x.get("observed",x);whole[p["git_blob"]]=p
members=[];checks=[]
for x in idx["members"]:
 p=pin(pathlib.Path(x["path"]));assert all(p[k]==x[k] for k in ["bytes","sha256","git_blob"])
 a=json.loads((B/"publication-index/acks"/(p["git_blob"]+".json")).read_text())
 assert all(a["pin"][k]==p[k] for k in ["bytes","sha256","git_blob"])
 response=a.get("create_response",a.get("response",{}))
 if response:
  data=response.get("structuredContent",response)
  assert data.get("sha")==p["git_blob"],p
 status="WHOLE_READBACK" if p["git_blob"] in whole else "CREATE_ACK_GET_PENDING"
 members.append({**p,"relative":x["relative"],"status":status,"create_ack":a})
 checks.append({"path":x["relative"],"exact_local_and_ack":True,"remote_status":status})
summary=json.loads((G/"SUMMARY.json").read_text())
result=json.loads((G/"native-0001/RESULT.json").read_text())
assert result["status"]=="THREEPASS_EXACT_SELECTED_TARGET"
assert abs(sum(s["active_seconds"] for s in result["stages"])-70.44807980598125)<1e-9
assert result["selected_and_dependency_unchanged"]
assert all(s["status"]=="PASS" and s["post_exit_limit_reason"] is None for s in result["stages"])
assert result["stages"][2]["all_axiom_queries_present"] and not result["stages"][2]["sorryAx_present"]
checks.append({"native_result_identity_and_caps":True,"stages":3})
localmap=save("MEMBER_TO_LOCAL_FILE.json",{"schema":"growing-B-local-map-v1","root":str(G),"members":[{k:x[k] for k in ["relative","path","bytes","sha256","git_blob","status"]} for x in members]})
report=save("PACKAGING_CHECK.json",{"schema":"growing-B-packaging-check-v1","status":"PASS","checks":len(checks),"records":checks,"scope":"Custody only; no mathematical or native execution"})
manifest=save("COMPLETE_MANIFEST.json",{"schema":"growing-B-complete-manifest-v1","status":"SEALED_NATIVE_AUTHOR_CAPSULE","root":str(G),"members":members,"member_count":len(members),"unique_blobs":len({x["git_blob"] for x in members}),"local_map":localmap,"packaging_check":report,"packaging_code":pin(G/"preparation/SEAL.py"),"upload_index":pin(D/"UPLOAD_INDEX.json"),"summary":summary,"prior_family_complete":"5d8feddc1f4ea3c7281a720a7137bce18a2124e2","prior_family_later_custody":"c5aa3813244a678a5b8212689d84513d64d71285","accepted_dependency_reexecution":0,"copy_only_dependency_count":25,"original8_source_only":True,"independent_review":None})
binding=save("BINDING.json",{"schema":"growing-B-native-author-binding-v1","manifest":manifest,"local_map":localmap,"packaging_check":report,"source":result["selected"]["source"],"audit":result["selected"]["audit"],"native_result":pin(G/"native-0001/RESULT.json"),"native_status":result["status"],"native_active_seconds":result["active_seconds"],"family_active_seconds":118.64225107296079,"family_remaining_seconds":181.3577489270392,"original_cap":300,"reset":False,"author_report":pin(G/"author/REPORT.json"),"author_checks":83,"author_findings":12,"source_edits":0,"audit_edits":0,"public_arities":[12,24],"standard_axioms_only":["propext","Quot.sound"],"whole_growing_Q_case_closed":False,"beta_free":True,"physical_example_survives":True,"original8_native_calls":0,"registry_owner":365,"automatic_registry_mutation":False})
print(json.dumps({"status":"SEALED","manifest":manifest,"binding":binding,"local_map":localmap,"packaging_check":report,"members":len(members),"unique":len({x["git_blob"] for x in members}),"native_active":70.44807980598125,"family_remaining":181.3577489270392},ensure_ascii=False))
