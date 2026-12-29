import json,pathlib,hashlib,re,copy
B=pathlib.Path("/workspace/scratch/p196-388-NOPQ-compatibility-native-v111")
G=B/"growing-B";R=G/"native-0001"
def pin(p):
 p=pathlib.Path(p);b=p.read_bytes()
 return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()}
def save(p,v):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("x") as f:json.dump(v,f,ensure_ascii=False,indent=2);f.write(chr(10))
 return pin(p)
c=json.loads((G/"construction/INPUT.json").read_text())
d=json.loads((B/"table/INPUT.json").read_text())
scalar=pathlib.Path("/workspace/scratch/p196-direct386-original8-L-native-v105/modules/GrowingMatchedOneElevenScalar/attempt-0001")
qr=pathlib.Path("/workspace/scratch/p196-root370-actual-Q-native-v109")
sr=json.loads((scalar/"RESULT.json").read_text());tr=json.loads((B/"table/RESULT.json").read_text());qq=json.loads((qr/"RESULT.json").read_text())
for z in [sr,tr,qq]:assert z["status"]=="THREEPASS_EXACT_SELECTED_TARGET"
rows=[]
def row(module,base,authority):
 rel=pathlib.Path(*module.split("."));ss=base/"sources"/rel.with_suffix(".lean");oo=base/"objects"/rel.with_suffix(".olean")
 s=pin(ss);o=pin(oo)
 return {"module":module,"source":dict(s,path=str(R/"sources"/rel.with_suffix(".lean"))),"object":dict(o,path=str(R/"objects"/rel.with_suffix(".olean"))),"copy_source":str(ss),"copy_object":str(oo),"authority":authority}
for old in d["closure"]["rows"]:
 x=copy.deepcopy(old);x["copy_source"]=old["source"]["path"];x["copy_object"]=old["object"]["path"]
 for k in ["source","object"]:x[k]["path"]=old[k]["path"].replace(str(B/"table"),str(R),1)
 rows.append(x)
for module,base,authority in [
 ("P196.Direct196Nongrowth.NOPQRetainedBCompatibility",B/"table",pin(B/"table/RESULT.json")),
 ("P196.Direct196Nongrowth.GrowingMatchedOneElevenScalar",scalar,pin(scalar/"RESULT.json")),
 ("P196.Direct196Nongrowth.FirstJSixColumnImmediateQCuts",qr,pin(qr/"RESULT.json"))]:
 rows.append(row(module,base,authority))
assert len({x["module"] for x in rows})==len(rows)
available={x["module"] for x in rows}
for x in rows:
 for name in re.findall(r"^import\s+(P196\.[A-Za-z0-9_.]+)",pathlib.Path(x["copy_source"]).read_text(),re.M):
  assert name in available,(x["module"],name)
for name in re.findall(r"^import\s+(P196\.[A-Za-z0-9_.]+)",c["source"],re.M):assert name in available,name
d.update({"schema":"support388-NOPQ-growing-B-native-input-v1","root":str(R),"module":c["module"],"source":c["source"],"audit":c["audit"],"sourcePin":c["source_pin"],"auditPin":c["audit_pin"],"claim":c["authority"],"claim_record":"Root explicit new contraction scope retains the existing NOPQ family allowance; no reset.","endpoints":[c["module"]+".matched_zero_nine_high_output",c["module"]+".retained_B_growing_Q_sixth_profiles"],"bounds":{"cumulative_active_seconds":251.80582873302046,"replay_seconds":120},"prior_native_calls":4,"prior_native_authority":{"original_total_cap":300,"charged_active_seconds":48.19417126697954,"remaining_cap":251.80582873302046,"no_reset":True,"results":["7363c0d60bd8af3a3ea165ec5391707ed9bd19d5","f8d74f999b17ccd486dc72170eb6feb3eb7a6fcd","717e115051fa6f4be154236300d7e3c01e567d96","5fcb8c9923db773f99024034c4b68eaf0e33db36"]},"qualification":"Only new full12/full24 contraction. Original8 remains source-only. All accepted dependencies are copied without execution.","source_history":{"first_source":c["source_pin"]["git_blob"],"first_audit":c["audit_pin"]["git_blob"]},"closure":{"rows":rows}})
ain={"schema":"support388-NOPQ-growing-B-author-input-v1","source":c["source"],"audit":c["audit"],"pins":{"source":c["source_pin"],"audit":c["audit_pin"]},"scalar":(scalar/"sources/P196/Direct196Nongrowth/GrowingMatchedOneElevenScalar.lean").read_text(),"scalar_result":sr,"scalar_result_pin":pin(scalar/"RESULT.json"),"scalar_source_pin":pin(scalar/"sources/P196/Direct196Nongrowth/GrowingMatchedOneElevenScalar.lean"),"old_profiles":(B/"attempt2/sources/P196/Direct196Nongrowth/NOPQMixedSixthProfiles.lean").read_text(),"old_table":(B/"table/sources/P196/Direct196Nongrowth/NOPQRetainedBCompatibility.lean").read_text(),"Qcut":(qr/"sources/P196/Direct196Nongrowth/FirstJSixColumnImmediateQCuts.lean").read_text(),"Qcut_pin":pin(qr/"sources/P196/Direct196Nongrowth/FirstJSixColumnImmediateQCuts.lean"),"native_input":d,"physical_example":{"P6":10,"O6":0,"N6":5,"Q5":0,"Q6":9,"beta":0,"actual196":False},"scope":"One new source/data-interface author comparison; no old scalar, native, inverse, rank or census replay."}
out={"native_input":save(G/"preparation/NATIVE_INPUT.json",d),"author_input":save(G/"author/INPUT.json",ain),"closure_count":len(rows),"accepted_scalar_result":pin(scalar/"RESULT.json"),"accepted_Q_result":pin(qr/"RESULT.json"),"native_processes":0}
save(G/"preparation/PREPARATION.json",out)
print(json.dumps(out,ensure_ascii=False))
