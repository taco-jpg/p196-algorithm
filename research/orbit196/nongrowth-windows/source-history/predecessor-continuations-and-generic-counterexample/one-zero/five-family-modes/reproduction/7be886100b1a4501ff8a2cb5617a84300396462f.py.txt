#!/usr/bin/env python3
"""Independent complete byte, source, native-record and closure review; no proof replay."""
from pathlib import Path
import hashlib,json,re,stat
ROOT=Path(__file__).parent
C=json.loads((ROOT/"configuration.json").read_text())
A=Path(C["author_root"]);N=Path(C["native_root"])
def dump(v):return (json.dumps(v,ensure_ascii=False,indent=2)+"\n").encode()
def pin(b):
 if isinstance(b,str):b=b.encode()
 return dict(blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
checks=[]
def check(name,value,detail=None):
 checks.append(dict(name=name,pass_=bool(value),detail=detail))
 if not value:raise AssertionError(name)
def read(name):return (A/name).read_bytes()
def js_slice(s,start,end):return s.encode("utf-16-le")[2*start:2*end].decode("utf-16-le")
source=read("current_source.lean").decode()
gate=json.loads(read("native_result.json"));plan=json.loads(read("native_plan.json"))
api=json.loads(read("api.json"));closure=json.loads(read("current_closure.json"))
index=json.loads(read("index.json"));transport=json.loads(read("input_transport.json"))
check("current whole source",pin(source)==C["source"])
for name,key in [("native_result.json","gate"),("native_plan.json","plan"),("api.json","api"),("current_closure.json","closure"),("index.json","author_index"),("intake.json","author_intake")]:
 check("whole selected "+name,pin(read(name))==C[key])
check("api contains current entire source",api["complete_source"]==source)
check("strict native source object",gate["source"]==C["source"] and gate["object"]==C["object"])
check("gate plan binding",gate["plan"]==C["plan"])
check("current parent gate",plan["parent_gate"]==C["expected_parent_gate"],{"expected":C["expected_parent_gate"],"observed":plan["parent_gate"]})
check("exact direct import",plan["imports"]==["P196.Actual196TwoFourteenOuterOneZeroTenThreeSixteenHistory"])
check("three successful stages",gate["status"]=="PASSED" and len(gate["stages"])==3 and all(x["exit_code"]==0 and x["status"]=="passed" and not x["wall_timeout"] for x in gate["stages"]))
check("same object and unchanged inputs",gate["same_object_unchanged"] and gate["input_objects_unchanged"])
check("no repeated accepted parent proofs",gate["parent_rebuilds"]==gate["prior_proof_replays"]==0)
check("two standard-only imported axiom maps",gate["build_axioms"]==gate["imported_axioms"] and len(gate["build_axioms"])==2 and all(set(v)<=set(["propext","Classical.choice","Quot.sound"]) for v in gate["build_axioms"].values()))
check("original unknown statuses retained",gate["original_gate014"]==gate["original_gate020"]=="UNKNOWN_UNRECOVERED")
stage_files={"strict-build":("strict_build.json","strict_build.log"),"official-replay":("official_replay.json","official_replay.log"),"imported-audit":("imported_audit.json","imported_audit.log")}
for s in gate["stages"]:
 meta,log=stage_files[s["name"]]
 check("whole native log "+s["name"],pin(read(log))==s["log_pin"])
 check("whole native stage "+s["name"],json.loads(read(meta))==s)
check("executed driver whole bytes",pin(read("native_driver.py"))==gate["driver"])
check("author reproduction exact original",pin(read("reproduction.json"))==C["author_reproduction"])
check("current declared source and original manual source match",C["dispositions"]["source"]==C["source"])
decls=api["complete_declarations"]
check("all three declarations",len(decls)==3 and {x["name"] for x in decls}=={x["name"] for x in C["dispositions"]["declarations"]})
for d in decls:
 check("entire declaration "+d["name"],js_slice(source,d["start"],d["end"])==d["body"])
 check("declaration digest "+d["name"],pin(d["body"])==d["span_pin"])
 check("declaration source "+d["name"],d["source"]==C["source"])
 check("header proof covers declaration "+d["name"],d["body"].startswith(d["header"]+":=") and d["body"].split(":=",1)[1].strip()==d["proof"])
names=re.findall(r"^(?:private )?theorem ([A-Za-z0-9_']+)",source,re.M)
check("no hidden additional declaration",names==[x["name"] for x in decls])
check("exact public endpoints",gate["endpoints"]==["Actual196TwoFourteenOuterOneZero."+x["name"] for x in decls if x["visibility"]=="public"])
check("no placeholders or custom axioms",not re.search(r"\b(?:sorry|admit|native_decide|axiom)\b",re.sub(r"/-.*?-/","",source,flags=re.S).replace("#print axioms","")))
docs=api["complete_invoked_defining_documents"]
for module,d in docs.items():
 check("complete defining source "+module,pin(d["complete_source"])==d["source"])
for d in api["complete_invoked_defining_interfaces"]:
 raw=docs[d["module"]]["complete_source"]
 check("full defining interface "+d["module"]+"."+d["name"],js_slice(raw,d["start"],d["end"])==d["body"] and pin(d["body"])==d["span_pin"] and d["source"]==docs[d["module"]]["source"])
prior={r["module"]:r for r in C["prior_rows"]}
current={r["module"]:r for r in closure["rows"]}
module=gate["module"]
check("only one additional module",set(current)==set(prior)|{module})
for name,r in prior.items():
 q=current[name]
 for key in ["source","object","imports"]:check("unchanged prior "+name+" "+key,q[key]==r[key])
check("current candidate pair",current[module]["source"]==C["source"] and current[module]["object"]==C["object"])
check("new one project import",current[module]["imports"]==plan["imports"])
actual_imports=re.findall(r"^import (\S+)",source,re.M)
check("source imports match graph",actual_imports==current[module]["imports"])
native_objects={Path(p).relative_to(N/"lib").as_posix().removesuffix(".olean").replace("/","."):v for p,v in plan["input_objects"].items()}
check("exact native parent module set",set(native_objects)==set(prior))
for name,p in native_objects.items():check("native parent object binding "+name,p==prior[name]["object"])
parts=[]
for p in transport["parts"]:
 b=read(p["filename"]);check("full literal input part "+str(p["index"]),pin(b)=={k:p[k] for k in ["blob","sha256","bytes"]});parts.append(b)
full=b"".join(parts);check("whole input dictionary",pin(full)==transport["logical"])
I=json.loads(full)
check("all31 exact inputs",len(I)==31)
for k,v in I.items():check("complete raw input "+k,pin(v)==transport["roles"][k])
physical=[]
for name,r in current.items():
 pair={"module":name}
 for kind,folder,suffix in [("source","sources",".lean"),("object","lib",".olean")]:
  p=N/folder/(name.replace(".","/")+suffix)
  a=p.stat();b=p.read_bytes();z=p.stat()
  ok=stat.S_ISREG(a.st_mode) and not p.is_symlink() and (a.st_size,a.st_mtime_ns,a.st_ino)==(z.st_size,z.st_mtime_ns,z.st_ino) and pin(b)==r[kind]
  check("fresh physical bytes "+name+" "+kind,ok)
  pair[kind]={"path":str(p),"pin":r[kind],"readonly":not bool(a.st_mode&0o222),"nlink":a.st_nlink,"stable":True}
 physical.append(pair)
for row in index["physical_files"]:
 b=Path(row["local_path"]).read_bytes();check("indexed complete file "+row["filename"],pin(b)=={k:row[k] for k in ["blob","sha256","bytes"]})
bindings={"schema":"p196.cp160.Modes.root-peer.complete-bindings.v1","source":C["source"],"object":C["object"],"whole_current_api":api,"current_closure":closure,"current_native_gate":gate,"original_author_reproduction":C["author_reproduction"],"manual_dispositions":C["dispositions"],"early_availability":C["early_driver_availability"]}
audit={"schema":"p196.cp160.Modes.root-peer.data-audit.v1","checks":checks,"total":len(checks),"failed":0,"native_invocations":0,"codec_operations":0}
review={"schema":"p196.cp160.Modes.root-peer.complete-review.v1","reviewer":"/root","status":"COMPLETE_CURRENT_SOURCE_NATIVE_AND_METADATA_PASS","module":module,"source":C["source"],"object":C["object"],"gate":C["gate"],"author_index":C["author_index"],"author_intake":C["author_intake"],"parent_current_review":C["parent_review"],"counts":{"data":len(checks),"failed":0,"mathematical_dispositions":3,"public_endpoints":2,"physical_pairs":len(physical),"defining_documents":len(docs),"defining_interfaces":len(api["complete_invoked_defining_interfaces"])},"mathematical_dispositions":C["dispositions"]["declarations"],"scope":"Both current growing-mode exclusions hold on the exact supplied OverflowTail. These local support lemmas do not independently exclude an actual196 row. The separate25-endpoint same-history successor remains outside this review. Historical failures, source pending labels, and unknown statuses remain preserved.","current_author_reproduction":C["author_reproduction"],"early_availability":C["early_driver_availability"],"reviewer_history":C["reviewer_history"],"candidate_findings":[],"candidate_changes":[],"native_invocations":0,"codec_operations":0,"actual196_resolved":False}
for name,value in [("audit.json",audit),("bindings.json",bindings),("physical.json",physical),("review.json",review)]:
 p=ROOT/name
 with p.open("xb") as f:f.write(dump(value))
 p.chmod(0o444)
print(json.dumps({"status":review["status"],"counts":review["counts"],"outputs":{n:pin((ROOT/n).read_bytes()) for n in ["audit.json","bindings.json","physical.json","review.json"]}}))


