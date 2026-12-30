#!/usr/bin/env python3
"""Independent complete source/native-record review. No compiler, replay or object codec."""
from pathlib import Path
import hashlib,json,re,stat
ROOT=Path(__file__).parent
C=json.loads((ROOT/"configuration.json").read_text())
A=Path(C["author_root"])
def dump(v):return (json.dumps(v,ensure_ascii=False,indent=2)+"\n").encode()
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
checks=[]
def check(name,value,detail=None):
 checks.append({"name":name,"pass":bool(value),"detail":detail})
 if not value:
  (ROOT/"failed-audit.json").write_bytes(dump({"checks":checks,"failed":1,"native_invocations":0,"codec_invocations":0}))
  raise AssertionError(name)
def j(path):return json.loads(Path(path).read_bytes())
def js_slice(s,start,end):return s.encode("utf-16-le")[2*start:2*end].decode("utf-16-le")
raw={}
for role,row in C["input_map"].items():
 b=(A/row["path"]).read_bytes()
 check("whole original input "+role,pin(b)==row["pin"])
 raw[role]=b.decode()
source=raw["source002"]
gate=json.loads(raw["current/native/gate002/result.json"])
plan=json.loads(raw["plan002"])
api=j(A/"outputs/current-api.json")
closure=j(A/"outputs/current-closure.json")
index=j(A/"final-index.json")
intake=j(A/"final-intake.json")
for value,key in [(source,"source"),(raw["current/native/gate002/result.json"],"gate"),((A/"outputs/current-api.json").read_bytes(),"api"),((A/"outputs/current-closure.json").read_bytes(),"closure"),((A/"final-index.json").read_bytes(),"author_index"),((A/"final-intake.json").read_bytes(),"author_intake")]:
 check("whole current "+key,pin(value)==C[key])
check("exact source/object gate",gate["source"]==C["source"] and gate["object"]==C["object"])
check("current parent independently pinned",gate["parent_native_gate"]==C["expected_parent_gate"] and plan["parent_native_gate"]==C["expected_parent_gate"])
check("actual current parent peer",pin(raw["parent_peer"])==C["parent_review"])
check("current full source",api["complete_source"]==source and api["source"]==C["source"])
check("native gate source unchanged",gate["all_source_texts_unchanged"] and gate["all_parent_objects_unchanged"])
check("native three successful stages",gate["status"]=="PASSED_STRICT_REPLAY_IMPORTED16" and len(gate["stages"])==3 and all(s["exit_code"]==0 and s["status"]=="passed" and not s["wall_timeout"] for s in gate["stages"]))
check("same exact object",gate["same_object_replay_and_audit"])
check("one execution each, zero parent proofs",gate["new_strict_invocations"]==gate["target_replay_invocations"]==gate["target_imported_audit_invocations"]==1 and gate["parent_proof_invocations"]==0)
check("standard-only complete axiom maps",gate["strict_axioms"]==gate["imported_axioms"] and len(gate["strict_axioms"])==16 and all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in gate["strict_axioms"].values()))
for s in gate["stages"]:
 check("complete native log "+s["name"],pin(raw["current/native/gate002/"+s["name"]+".log"])==s["log_pin"])
 check("complete native stage "+s["name"],json.loads(raw["current/native/gate002/"+s["name"]+".json"])==s)
check("executed current driver",pin(raw["driver002"])==gate["driver"])
check("executed current plan",pin(raw["plan002"])==gate["plan"])
check("compiler exact prescribed pin",gate["compiler"]["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023")
check("checker exact prescribed pin",gate["checker"]["sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9" and gate["checker"]["commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f")
decls=api["complete_declarations"]
check("all20 independently assessed declarations",len(decls)==20 and [d["name"] for d in decls]==[d["name"] for d in C["dispositions"]])
for d in decls:
 check("entire declaration "+d["name"],js_slice(source,d["start"],d["end"])==d["body"])
 check("declaration full identity "+d["name"],pin(d["body"])==d["span_pin"] and d["source"]==C["source"])
 check("complete header/proof "+d["name"],d["body"].startswith(d["header"]+":=") and d["body"].split(":=",1)[1].strip()==d["proof"])
names=re.findall(r"^(?:private )?(?:theorem|def) ([A-Za-z0-9_']+)",source,re.M)
check("whole declaration enumeration",names==[d["name"] for d in decls])
pubs=[d["name"] for d in decls if d["kind"]=="theorem" and d["visibility"]=="public"]
check("exact16 public axiom subjects",list(gate["strict_axioms"])==["Actual196TwoFourteenPZeroAOne."+n for n in pubs] and re.findall(r"^#print axioms (\S+)",source,re.M)==pubs)
clean=re.sub(r"/-.*?-/","",source,flags=re.S).replace("#print axioms","")
check("no proof holes/native_decide/custom axioms",not re.search(r"\b(?:sorry|admit|native_decide|axiom)\b",clean))
docs=api["complete_defining_documents"]
spans=0
for d in docs:
 check("whole defining document "+d["role"],pin(d["complete_source"])==d["source"])
 for s in d["selected"]:
  spans+=1
  check("complete inherited span "+d["role"]+"."+s["name"],js_slice(d["complete_source"],s["start"],s["end"])==s["body"] and pin(s["body"])==s["span_pin"] and s["source"]==d["source"])
check("full inherited interface counts",len(docs)==29 and len({d["source"]["blob"] for d in docs})==24 and spans==67)
prior={r["module"]:r for r in C["prior_rows"]}
current={r["module"]:r for r in closure["rows"]}
check("exact one-node closure extension",len(prior)==131 and len(current)==132 and set(current)==set(prior)|{C["module"]})
for name,r in prior.items():
 for k in ["source","object","imports"]:
  check("unchanged parent "+name+" "+k,current[name][k]==r[k])
new=current[C["module"]]
check("exact candidate closure pair",new["source"]==C["source"] and new["object"]==C["object"])
check("exact direct import",new["imports"]==["P196.Actual196TwoFourteenPZeroAOneSixteenNine"] and re.findall(r"^import (\S+)",source,re.M)==new["imports"])
order=closure["topological_order"]
check("complete topological order",len(order)==len(current) and set(order)==set(current))
pos={m:i for i,m in enumerate(order)}
for name,r in current.items():
 for imp in r["imports"]:
  if imp in current:check("ordered project dependency "+name+" "+imp,pos[imp]<pos[name])
objects={Path(p).relative_to(C["native_object_root"]).as_posix().removesuffix(".olean").replace("/","."):v for p,v in gate["parent_objects"].items()}
check("exact native parent module set",set(objects)==set(prior))
for name,p in objects.items():check("gate parent object "+name,p==prior[name]["object"])
physical=[]
for name,r in current.items():
 pair={"module":name}
 for kind,folder,suffix in [("source",C["native_source_root"],".lean"),("object",C["native_object_root"],".olean")]:
  p=Path(folder)/(name.replace(".","/")+suffix)
  a=p.stat();b=p.read_bytes();z=p.stat()
  check("fresh full physical identity "+name+" "+kind,stat.S_ISREG(a.st_mode) and not p.is_symlink() and (a.st_size,a.st_mtime_ns,a.st_ino)==(z.st_size,z.st_mtime_ns,z.st_ino) and pin(b)==r[kind])
  pair[kind]={"path":str(p),"pin":r[kind],"readonly":not bool(a.st_mode&0o222),"nlink":a.st_nlink,"stable":True}
 physical.append(pair)
for name,row in index["physical_dictionary"].items():
 check("whole indexed original file "+name,pin(Path(row["path"]).read_bytes())==row["pin"])
for name,p in C["expected_outputs"].items():
 entry=index["whole_outputs"][name]
 if entry["availability"]=="TRANSPORT_ONLY":
  value=b"".join((A/"transports"/(name+".part"+str(x["index"]+1).zfill(3)+".txt")).read_bytes() for x in entry["literal_parts"])
 else:value=(A/"outputs"/name).read_bytes()
 check("whole saved output agrees with independently reproduced identity "+name,pin(value)==p,{"availability":entry["availability"]})
check("successful root reproduction exact",pin((ROOT/"author-reproduction.json").read_bytes())==C["root_reproduction"])
for name,key in [("reviewer-failure001.json","failed001"),("reviewer-correction001.json","correction001")]:
 check("preserved reviewer history "+name,pin((ROOT/name).read_bytes())==C["reviewer_history"][key])
review={"schema":"p196.cp160.ten-nine-one.root-peer.review.v1","reviewer":"/root","status":"COMPLETE_CURRENT_SOURCE_NATIVE_AND_METADATA_PASS","module":C["module"],"source":C["source"],"object":C["object"],"gate":C["gate"],"author_index":C["author_index"],"author_intake":C["author_intake"],"parent_current_review":C["parent_review"],"counts":{"DATA":len(checks),"failed":0,"mathematical_dispositions":20,"public_endpoints":16,"physical_pairs":132,"defining_document_records":29,"unique_defining_documents":24,"inherited_spans":67},"mathematical_dispositions":C["dispositions"],"scope":C["scope"],"current_author_reproduction":C["root_reproduction"],"reproduction_counts":C["reproduction_counts"],"reviewer_history":C["reviewer_history"],"candidate_findings":[],"candidate_changes":[],"native_invocations":0,"codec_invocations":0}
bindings={"schema":"p196.cp160.ten-nine-one.root-peer.bindings.v1","whole_current_api":api,"whole_current_closure":closure,"whole_current_native_gate":gate,"root_manual_dispositions":C["dispositions"],"root_reproduction":C["root_reproduction"],"scope":C["scope"]}
audit={"schema":"p196.cp160.ten-nine-one.root-peer.audit.v1","checks":checks,"counts":{"DATA":len(checks),"failed":0},"native_invocations":0,"codec_invocations":0}
for name,value in [("audit.json",audit),("bindings.json",bindings),("physical.json",physical),("review.json",review)]:
 p=ROOT/name
 with p.open("xb") as f:f.write(dump(value))
 p.chmod(0o444)
print(json.dumps({"status":review["status"],"counts":review["counts"],"outputs":{n:pin((ROOT/n).read_bytes()) for n in ["audit.json","bindings.json","physical.json","review.json"]}}))
