import pathlib,json,hashlib,os,re,sys,stat
P=pathlib.Path
plan_path=P(sys.argv[1]);custody_path=P(sys.argv[2]);queue_path=P(sys.argv[3]);inputs_path=P(sys.argv[4])
p=json.loads(plan_path.read_text());q=json.loads(queue_path.read_text());texts=json.loads(inputs_path.read_text())
ROOT=P(p["root"]);dest=P(p["context_root"]);targetroot=ROOT/".native-route-local/merged20-selected"
def ident(data):return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def match(path,pin):
 data=P(path).read_bytes();actual=ident(data)
 for k in ("bytes","sha256","git_blob"):
  if k in pin and actual[k]!=pin[k]:raise RuntimeError("Identity mismatch "+str(path)+" "+k)
 return actual
def require(ok,msg):
 if not ok:raise RuntimeError(msg)
match(custody_path,p["base188_custody"]);custody=json.loads(custody_path.read_text())
match(p["main74_result"]["path"],p["main74_result"]["identity"]);result=json.loads(P(p["main74_result"]["path"]).read_text())
match(p["main74_stages"]["path"],p["main74_stages"]["identity"]);stages=json.loads(P(p["main74_stages"]["path"]).read_text())
match(p["existing_driver"]["path"],p["existing_driver"]["identity"])
require(result["status"]=="PASS_SEVEN_REMAINING_MODULES","Main74 not fully accepted")
require(len(result["modules"])==7 and len(result["native_stages"])==21,"Wrong accepted suffix")
require([x["module"] for x in result["modules"]]==p["expected_new_main_modules"],"Wrong module order")
require([s for s in stages if s["target_stage"]]==result["native_stages"],"Original stage list differs")
for i,m in enumerate(result["modules"]):
 require(all(m[k]=="PASS" for k in ("compile","official_replay","imported_full_audit")),"Missing accepted stage")
 require(m["stage_provenance"]=={"mode":"THREE_NEW_GATES","stages":result["native_stages"][3*i:3*i+3]},"Original module stages differ")
 for s in m["stage_provenance"]["stages"]:
  require(s["returncode"]==0 and not s["timeout"] and s["automatic_retries"]==0,"Invalid accepted gate")
  match(P(p["main74_result"]["path"]).parent/"logs"/(s["stage"]+".log"),s["log"])
require(len(custody["rows"])==441 and custody["provider_count"]==188,"Original188 custody count differs")
old_members={(r["module"],r["kind"]):r for r in custody["rows"]}
require(len(p["providers"])==195 and len({x["module"] for x in p["providers"]})==195,"Wrong195 union")
mods={x["module"] for x in p["providers"]};prepared=[];trace_keys=0
for i,row in enumerate(p["providers"]):
 require(set(row["imports"])<=mods|{"Std","Lean"},"Unbound accepted import")
 members={}
 for kind,m in row["members"].items():
  src=P(m["owned_path"]).resolve(strict=True)
  require(src.is_file() and not src.is_symlink() and src.is_relative_to(ROOT),"Provider outside owned workspace")
  require(src.stat().st_dev==ROOT.stat().st_dev,"Cross-device provider")
  identity=match(src,m["identity"])
  if i<188:
   old=old_members[(row["module"],kind)]
   require(identity==old["identity"],"Old188 identity drift")
   require(P(old["path"]).resolve(strict=True)==src,"Old188 custody path drift")
  else:
   original=result["modules"][i-188]
   require(identity==original[kind],"New accepted identity drift")
  if kind=="object":require(src.stat().st_mode&0o222==0,"Writable accepted object")
  suffix={"source":".lean","object":".olean","audit":".audit.lean","trace":".trace"}[kind]
  folder={"source":"sources","object":"lib","audit":"audits","trace":"traces"}[kind]
  path=dest/folder/P(*row["module"].split(".")).with_suffix(suffix)
  members[kind]={"context_path":str(path),"identity":identity,"original_owned_path":str(src),"original_mode":stat.S_IMODE(src.stat().st_mode)}
 source=P(row["members"]["source"]["owned_path"]).read_text()
 require(re.findall(r"^import ([^\n]+)$",source,re.M)==row["imports"],"Accepted source imports differ")
 keys={o.get("metadata",{}).get("object_trace_key") for o in row["original_provider_record"].get("origins",[])}-{None}
 if keys:
  require("trace" in members,"Missing accepted trace")
  h=hashlib.sha256(p["toolchain"].encode())
  for k in ("object","trace"):h.update(P(members[k]["original_owned_path"]).read_bytes())
  require(keys=={h.hexdigest()},"Object trace key drift");trace_keys+=1
 prepared.append({"module":row["module"],"imports":row["imports"],"members":members,"original_provider_record":row["original_provider_record"],"recompiled":False,"replayed":False})
require(len(prepared)==195 and sum(len(x["members"]) for x in prepared)==462,"Wrong member count")
targettexts={x["module"]:x for x in texts["targets"]};available=set(mods);targetrows=[]
require(len(q["targets"])==20 and q["counts"]=={"modules":20,"public_endpoints":25,"expected_new_native_gates":60},"Wrong frozen target scope")
for i,t in enumerate(q["targets"]):
 require(t["module"] not in mods,"Target already accepted")
 x=targettexts[t["module"]];paths={}
 for kind in ("source","audit"):
  b=x[kind+"_text"].encode();require(ident(b)==t[kind],"Frozen target body mismatch")
  require(not re.search(r"\b(sorry|admit|native_decide|axiom)\b",b.decode()),"Forbidden target token")
  paths[kind]={"path":str(targetroot/t[kind+"_path"]),"identity":t[kind]}
 require(re.findall(r"^import (\S+)",x["source_text"],re.M)==t["imports"],"Target imports differ")
 require(set(t["imports"])<=available|{"Std","Lean"},"Target has unavailable forward dependency")
 require(re.findall(r"^import (\S+)",x["audit_text"],re.M)==[t["module"]],"Audit imports differ")
 require(len(t["axiom_endpoints"])==t["audit_examples"],"Endpoint count drift")
 targetrows.append({"ordinal":i+1,**t,"selected_paths":paths})
 available.add(t["module"])
require(not dest.exists() and not targetroot.exists(),"Refusing to overwrite existing context or targets")
dest.mkdir(parents=True);targetroot.mkdir(parents=True)
report={"schema":"p196.merged195.authenticated-provider-context.v1","status":"MATERIALIZING","LEAN_PATH":str(dest/"lib"),"provider_count":195,"member_count":462,"providers":prepared,"plan":ident(plan_path.read_bytes()),"original188_custody":p["base188_custody"],"original188_index":p["base188_index"],"original_main74_result":p["main74_result"],"original_main74_stages":p["main74_stages"],"counts":p["counts"],"trace_keys_authenticated":trace_keys,"native_calls":0,"accepted_rebuilds":0,"accepted_replays":0,"raw_copy_bytes":0,"existing_driver_unchanged":p["existing_driver"]}
receipt=dest/"CONTEXT.json"
def save():receipt.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
save()
try:
 for row in prepared:
  for member in row["members"].values():
   src=P(member["original_owned_path"]);path=P(member["context_path"])
   path.parent.mkdir(parents=True,exist_ok=True);os.link(src,path,follow_symlinks=False)
   require(not path.is_symlink() and path.stat().st_ino==src.stat().st_ino,"Not an exact hardlink")
   match(path,member["identity"])
 for t in targetrows:
  body=targettexts[t["module"]]
  for kind in ("source","audit"):
   path=P(t["selected_paths"][kind]["path"]);path.parent.mkdir(parents=True,exist_ok=True)
   path.write_text(body[kind+"_text"]);match(path,t[kind])
 report["status"]="EXACT195_ACCEPTED_PROVIDERS_AVAILABLE_ZERO_REPLAY"
 save()
 selection={"schema":"p196.merged20.existing-driver-target-selection.v1","status":"SOURCE_ONLY_REVIEWED_PENDING_NATIVE","frozen_queue":ident(queue_path.read_bytes()),"source_inputs":ident(inputs_path.read_bytes()),"context_receipt":{"path":str(receipt),"identity":ident(receipt.read_bytes())},"driver":p["existing_driver"],"targets":targetrows,"counts":q["counts"],"native_calls":0}
 selection_path=targetroot/"SELECTION.json";selection_path.write_text(json.dumps(selection,indent=2,sort_keys=True)+"\n")
 print(json.dumps({"status":report["status"],"providers":195,"members":462,"trace_keys":trace_keys,"context_receipt":str(receipt),"context_identity":ident(receipt.read_bytes()),"target_selection":str(selection_path),"target_selection_identity":ident(selection_path.read_bytes()),"native_calls":0}))
except BaseException as exc:
 report["status"]="FAILED_WITH_PROGRESS_PRESERVED";report["error"]=str(exc);save();raise
