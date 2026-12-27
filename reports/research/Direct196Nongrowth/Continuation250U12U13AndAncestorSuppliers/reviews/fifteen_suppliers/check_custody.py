#!/usr/bin/env python3
"""Independent DATA validator: reads serialized existing evidence, never executes Lean."""
import hashlib,json,re,sys
from pathlib import Path
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def norm(s):return re.sub(r"\s+","",s)
def theorem_type(s,name):
 m=re.search(r"(?m)^theorem "+re.escape(name)+r"\b",s);assert m,name
 e=re.search(r":=\s*by\b",s[m.end():]);assert e,name
 return s[m.end():m.end()+e.start()].strip()
def binders(t):
 i=0;names=[];spans=[]
 while True:
  while i<len(t) and t[i].isspace():i+=1
  if i==len(t) or t[i] not in "({[":break
  start=i;stack=[];pairs={")":"(","}":"{","]":"["}
  while i<len(t):
   c=t[i]
   if c in "({[":stack.append(c)
   elif c in ")}]":
    assert stack and stack.pop()==pairs[c]
    if not stack:i+=1;break
   i+=1
  z=t[start:i];spans.append(z);names.extend(z[1:-1].split(":",1)[0].split())
 return names,spans,t[i:].lstrip().removeprefix(":").strip()
def axiom_log(s):
 matches=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*",s))
 assert "".join(m.group(0) for m in matches)==s
 return {m.group(1):[x.strip() for x in m.group(2).split(",") if x.strip()] for m in matches}
raw=Path(sys.argv[1]).read_bytes();D=json.loads(raw);C=json.loads(Path(sys.argv[2]).read_bytes())
T=D["texts"];F=D["file_descriptors"];checks=[]
def ck(name,value,details=None):
 assert value,name
 r={"name":name,"status":"PASS"}
 if details is not None:r["evidence"]=details
 checks.append(r)
def samepin(name,p,w):
 for k in ["bytes","sha256","git_blob"]:
  if k in w:ck(name+" "+k,p[k]==w[k],p[k])
ck("DATA-only collection",D["scope"]=="DATA_ONLY_EXISTING_ORIGINALS" and all(D[x]==0 for x in ["reviewer_native","provider_original_fetch","ref_mutation"]))
ck("No missing collected file",D["missing_files"]==[])
for path,s in T.items():samepin("Text bytes "+path,pin(s),F[path])
P=json.loads(C["historical_packet_raw"]);samepin("Historical exact packet",pin(C["historical_packet_raw"]),C["historical_packet_pin"])
for name,x in P["files"].items():samepin("Historical payload "+name,pin(x["content"]),x)
hist=P["files"]["ElevenFiveFourMirroredFifteenFollowing.lean.txt"]["content"]
ck("Independent saved-source read matches packet",hist==C["historical_source"])
ck("Historical status remains source only",P["status"]=="SOURCE_ONLY_NATIVE_PENDING" and P["native_runs"]==0)
wanted=["physical_low_one_one_zero_back_one_zero_one","physical_mirrored_fifteen_following"]
ck("Historical public scope is precisely full16/full32",re.findall(r"(?m)^theorem (\w+)",hist)==wanted)
hist_types={name:theorem_type(hist,name) for name in wanted}
ck("Historical point has sixteen arguments",len(binders(hist_types[wanted[0]])[0])==16)
ck("Historical whole attachment has thirty-two arguments",len(binders(hist_types[wanted[1]])[0])==32)
hist_e15=P["files"]["context/ElevenFiveFourMirroredFifteenTwelveExclusion.lean.txt"]["content"]
hist_e15_meta=json.loads(P["files"]["context/FifteenTwelveExclusion.ENDPOINTS.json"]["content"])
ename="physical_fifteen_incoming_twelve_exit_impossible";etype=theorem_type(hist_e15,ename)
ck("Historical full24 exclusion is separate module",len(binders(etype)[0])==24 and "namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredFifteenTwelveExclusion" in hist_e15)
ck("Historical full24 source pin exact",pin(hist_e15)=={k:hist_e15_meta["source"][k] for k in ["bytes","sha256","git_blob"]})
ck("Historical full24 lacks reflected U/T/R premises",all(x not in binders(etype)[0] for x in ["hUB","hTB","hRB","hUBack","hTBack","hRBack","hRows","hIncoming"]))
ck("Historical exact modules absent in bounded saved accepted catalog",D["saved_state"]["accepted_exact_target_matches"]==[])
ck("Historical exact modules absent in bounded current named-file inventory",D["named_file_inventory"]["exact_target_matches"]==[] and D["named_file_inventory"]["exit_code"]==0)
index=json.loads(next(v for k,v in T.items() if k.endswith("ROOT_CURRENT_SUPPLIER_INDEX.json")))
ck("Historical exact modules absent in supplied descriptor index",all(x.get("module") not in ["P196.Direct196Nongrowth.ElevenFiveFourMirroredFifteenFollowing","P196.Direct196Nongrowth.ElevenFiveFourMirroredFifteenTwelveExclusion"] for x in index["records"]))
expected={
 "one_low_terminal_rows_native":("P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows","e87223f2c40bfd7d1e63364d69297ac3665e34f2","5c68d56e471fcb15413168acd1606e154c43b7a4",[14]),
 "fourteen_physical_core_native":("P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore","dff3639010784663d0f0e69b39b98055c1388b03","6eb759d3884f7978b2778644620de60f2669afcf",[23]),
 "seven_fifteen_following_native":("P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing","6998728b4df5f4fb13b93cd344e4fb0334c91916","47cef0d6a185ffc68ec2ab6ec85ac32ee4561709",[23,22,32])}
limits={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200}
originals=[];source_map={};full_types={};audit_examples={}
for label,(module,sourcegit,activationgit,counts) in expected.items():
 B=D["originals"][label]["base"];A=json.loads(T[B+"/ACTIVATION.json"]);R=json.loads(T[B+"/RESULT.json"]);M=json.loads(T[B+"/ENDPOINTS.json"]);DP=json.loads(T[B+"/evidence/dependency-reuse.json"])
 work=B+"/work";rel=module.replace(".","/");srcpath=work+"/"+rel+".lean";objpath=work+"/"+rel+".olean"
 source=T[srcpath];audit=T[B+"/ImportedAudit.lean"];source_map[module]=source
 samepin(label+" activation",pin(T[B+"/ACTIVATION.json"]),{"git_blob":activationgit})
 ck(label+" exact module/source",A["module"]==R["module"]==M["module"]==module and pin(source)["git_blob"]==sourcegit)
 for name,path in [("source",srcpath),("audit",B+"/ImportedAudit.lean"),("endpoints",B+"/ENDPOINTS.json")]:
  samepin(label+" "+name,F[path],A[name]);ck(label+" provider "+name,T[path]==T[A[name]["local_path"]])
 samepin(label+" source packet complete read",F[A["source_packet"]["local_path"]],A["source_packet"])
 ck(label+" exact metadata source/audit",all(M[n][k]==A[n][k] for n in ["source","audit"] for k in ["bytes","sha256","git_blob"]))
 ck(label+" no holes or custom axioms",not re.search(r"\b(?:sorry|admit|unsafe)\b|(?m:^axiom\s)",re.sub(r"/-.*?-/","",source,flags=re.S)))
 ck(label+" strict source options",all(s in source for s in ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]))
 ck(label+" module namespace",("namespace "+module) in source)
 ck(label+" exact literal imports",re.findall(r"(?m)^import (.+)$",source)==M["imports"])
 if isinstance(M["endpoints"][0],str):
  names=M["endpoints"];examples=M["type_examples"]
 else:
  names=[x["fully_qualified_name"] for x in M["endpoints"]]
  examples=[x.get("complete_audit_example",x.get("audit_example")) for x in M["endpoints"]]
 ck(label+" complete public endpoint list",re.findall(r"(?m)^theorem (\w+)",source)==[x.rsplit(".",1)[-1] for x in names] and A["endpoint_names"]==names)
 ck(label+" complete full audit examples",len(examples)==len(counts) and all(isinstance(x,str) and x in audit for x in examples))
 ck(label+" full audit has exactly endpoint examples",len(re.findall(r"(?m)^example\b",audit))==len(names))
 ck(label+" full audit axiom queries exact",re.findall(r"(?m)^#print axioms (.+)$",audit)==names)
 headers=[]
 for i,name in enumerate(names):
  st=theorem_type(source,name.rsplit(".",1)[-1]);ns,_,_=binders(st)
  ck(label+" full argument count "+name,len(ns)==counts[i],counts[i])
  if isinstance(M["endpoints"][i],dict):
   mt=M["endpoints"][i];ck(label+" literal full source type "+name,norm(mt["source_type"])==norm(st));ck(label+" exact binder names "+name,mt["argument_names"]==ns)
  else:
   _,sp,_=binders(examples[i].removeprefix("example"));ck(label+" complete14 domain in imported audit",norm("".join(sp))==norm("".join(binders(st)[1])))
  headers.append({"name":name,"argument_count":counts[i],"full_source_type":st,"complete_audit_example":examples[i]})
 full_types[module]=headers;audit_examples[module]=examples
 ck(label+" observed three-stage original only",R["status"]=="PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION" and R["native_processes"]==3 and R["old_native"]==0 and R["acceptance_credit"]==0)
 ck(label+" exact observed activation/head",R["activation_blob"]==activationgit and R["source_commit"]==A["source_commit"])
 ck(label+" exact source/audit result binding",R["source_sha256"]==A["source"]["sha256"] and R["audit_sha256"]==A["audit"]["sha256"])
 ck(label+" full endpoint scope",R["full_endpoints"]==A["scope"]["full_endpoints"]==len(names) and A["scope"]["max_native"]==3 and A["scope"]["old_native"]==0)
 ck(label+" copied old files only",DP["old_native"]==0 and len(A["dependencies"])==len(DP["files"]))
 ck(label+" exact work inventory",D["originals"][label]["work_inventory"]==sorted(list(DP["files"])+[rel+".lean",rel+".olean"]))
 depmods={}
 for p,d in DP["files"].items():
  a=next(x for x in A["dependencies"] if x["path"]==p)
  ck(label+" literal provider binding "+p,d["source"]==a["original_local_path"] and d["destination"]==work+"/"+p)
  for side in ["source","destination"]:samepin(label+" existing "+side+" "+p,F[d[side]],a)
  if p.endswith(".lean"):depmods[p[:-5].replace("/",".")]=T[d["destination"]]
 ck(label+" old module closure count",len(depmods)==A["scope"]["old_modules"])
 for mod,body in {**depmods,module:source}.items():
  for imp in re.findall(r"(?m)^import (.+)$",body):ck(label+" copied import "+mod+" -> "+imp,imp in depmods or imp=="Std")
 samepin(label+" exact original driver",F[A["driver"]["local_path"]],{"git_blob":"c67f92f0f24640dec5431268f8af2211831bee20","bytes":4268,"sha256":"d4e0a4acdb569de4fe4c7643b9963cc8b850bfb7d3618931573f30bad68551a2"})
 samepin(label+" exact native helper",F[A["stage_helper"]],{"git_blob":"1168180f307e7f4dd05e81a8a07198923e75fbac","sha256":A["stage_helper_sha256"]})
 samepin(label+" exact control",F[A["runtime_control"]],{"git_blob":"7fc407c66850c87e064884a8818a0335fde26683"})
 ck(label+" exact compiler bytes",F[A["compiler"]]["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023")
 ck(label+" exact official checker bytes",F[A["checker"]]["sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9")
 ck(label+" exact original runtime receipt",F[A["runtime_receipt"]]["sha256"]=="76a4a340850940a6bd4ef6577dbeb1638fa9bcdf0a860d86e433cdbd905fb0be")
 stageout=[]
 for i,stage in enumerate(["compile","replay","audit"]):
  rawstage=T[B+"/evidence/"+stage+".json"];S=json.loads(rawstage);log=T[B+"/evidence/"+stage+".log"]
  ck(label+" original result stage matches raw receipt "+stage,S==R["stages"][i])
  expectedcmd=([A["compiler"],"-DwarningAsError=true","-j1","-o",objpath,srcpath] if stage=="compile" else [A["checker"],module] if stage=="replay" else [A["compiler"],"-DwarningAsError=true","-j1",B+"/ImportedAudit.lean"])
  ck(label+" exact command "+stage,S["stage"]==stage and S["command"]==expectedcmd and S["cwd"]==work)
  ck(label+" limits environment "+stage,S["limits"]==limits and S["LEAN_PATH"]==work and S["LEAN_NUM_THREADS"]=="1")
  ck(label+" successful actual stage "+stage,S["exit_code"]==0 and S["status"]=="PASS" and 0<=S["seconds"]<1200)
  ck(label+" immutable inputs "+stage,S["source_sha256"]==A["source"]["sha256"] and S["audit_source_sha256"]==A["audit"]["sha256"] and S["dependency_reuse_sha256"]==pin(T[B+"/evidence/dependency-reuse.json"])["sha256"])
  ck(label+" whole original log hash "+stage,S["log_sha256"]==pin(log)["sha256"])
  ck(label+" same actual object "+stage,S["object_bytes"]==F[objpath]["bytes"] and S["object_sha256"]==F[objpath]["sha256"])
  if stage!="compile":ck(label+" same input object "+stage,S["input_object_sha256"]==F[objpath]["sha256"])
  if stage=="replay":ck(label+" official replay empty log",log=="")
  else:
   ax=axiom_log(log);expectednames=names if stage=="audit" else re.findall(r"(?m)^#print axioms (.+)$",source)
   ck(label+" exact axiom-output scope "+stage,list(ax)==expectednames)
   ck(label+" standard-only axiom output "+stage,all(set(v)<=set(["propext","Classical.choice","Quot.sound"]) for v in ax.values()))
   if stage=="audit":ck(label+" exact result axiom binding",ax==R["axioms"])
  stageout.append({"stage":stage,"command":S["command"],"seconds":S["seconds"],"exit_code":0,"log":pin(log),"receipt":pin(rawstage)})
 originals.append({"module":module,"source_owner":A["source_commit"],"activation":pin(T[B+"/ACTIVATION.json"]),"source":pin(source),"audit":pin(audit),"metadata":pin(T[B+"/ENDPOINTS.json"]),"object":{k:F[objpath][k] for k in ["bytes","sha256","git_blob"]},"object_path":objpath,"full_endpoint_count":len(names),"argument_counts":counts,"stages":stageout,"old_modules":A["scope"]["old_modules"],"old_native":0,"status":"PASS_EXISTING_ORIGINAL_DATA_PENDING_ROOT_ADMISSION"})
point=source_map[expected["one_low_terminal_rows_native"][0]]
rowdef=re.search(r"(?ms)^def MirroredOneLowRows.*?:=\n(.*?)(?=\n(?:private theorem|theorem|def) )",point).group(1)
rows=[tuple(map(int,re.findall(r"=\s*(\d+)",branch))) for branch in rowdef.split(" ∨")]
wantrows=[(11,4,9,9,1,0,1,1,0,0),(12,6,14,9,1,1,1,1,0,1),(13,7,15,10,0,0,0,1,0,1),(13,7,15,11,0,0,1,1,0,1),(13,8,17,14,1,0,0,1,0,1),(14,9,9,9,0,0,1,1,1,0)]
ck("Exact six correlated native point rows",rows==wantrows,rows)
pointtype=full_types[expected["one_low_terminal_rows_native"][0]][0]["full_source_type"]
ck("Native point stronger domain has no upper or Q cover premise","hUpper" not in binders(pointtype)[0] and "hCover" not in binders(pointtype)[0])
ck("Native point retains coefficient range before conditional cover",norm("(u k=11 ∨ u k=12 ∨ u k=13 ∨ u k=14)") in norm(pointtype))
ck("Native point preserves all current six ports",all(norm(t) in norm(pointtype) for t in ["carry u k=1","carry u (L-k)=1","carry (nextColumns u L) k=1","carry (nextColumns u L) (L-k)=0","carry (nextColumns (nextColumns u L) L) k=0","carry (nextColumns (nextColumns u L) L) (L-k)=1"]))
core=source_map[expected["fourteen_physical_core_native"][0]]
ck("Core retains both E6/E15 matched aliases",all(norm(t) in norm(core) for t in ["e p=6+9*carry e (E-p)","carry e (p+1)=carry e (E-p)","e p=6 ∧ carry e (E-p)=0","e p=15 ∧ carry e (E-p)=1"]))
ck("Core result includes complete rows and incoming",all(t in core for t in ["MirroredOneLowRows (u q)","MirroredOneLowIncoming e u E q"]))
ck("Core U12 incoming keeps both E6 and E15",all(norm(t) in norm(core) for t in ["u q=12 ∧ e q=6+9*carry e (E-q)","e q=6 ∧ carry e (E-q)=0","e q=15 ∧ carry e (E-q)=1"]))
adapter=source_map[expected["seven_fifteen_following_native"][0]]
atype=full_types[expected["seven_fifteen_following_native"][0]][0]["full_source_type"]
ck("Adapter23 requires rows and incoming profiles",all(x in binders(atype)[0] for x in ["hRows","hIncoming","hRoom","hBefore","hPrefix","hTwelve"]))
ck("Adapter preserves SAME selected and real room",all(norm(t) in norm(atype) for t in ["q+1<E","start≤q","q≤selected","∀ j, start≤j → j<selected → MirroredThirdRow u L j=9"]))
ck("Adapter exclusion uses exact accepted following endpoint","ElevenFiveFourSeventeenNineFollowing.actual_low_one_zero_one_back_one_following" in adapter)
ck("Historical E15 full24 is not literally adapter23",len(binders(etype)[0])!=len(binders(atype)[0]) and "hRows" not in binders(etype)[0])
findings=[
 "No exact whole FifteenFollowing or FifteenTwelveExclusion successful original/admission was located in the saved235 catalog, supplied30e index, or exact current named-file inventory. This is a bounded custody result, not a global absence theorem.",
 "Historical packet1daf is SOURCE_ONLY_NATIVE_PENDING. Its own two public endpoints have16 and32 arguments. The24-argument E15 exclusion belongs to the distinct imported module FifteenTwelveExclusion.",
 "Three different existing originals genuinely passed nine stages/full5. Their complete current source, audit, metadata, commands, logs and object bytes were independently bound. No native rerun was performed.",
 "OneLowTerminalRows14 is stronger than the historical low110/back101 point domain: it needs neither U<=16 nor a Q-cover premise to derive U in11..14; the full six correlated rows are conditional on the same Q cover.",
 "FourteenPhysicalCore23 uses the same six current ports, prior matched E6/15, actual E->U growth, real p+2<E room, and current Q cover. It retains the complete rows and incoming U/E correlations.",
 "SevenFifteen adapter23 excludes current U12 from those row/incoming profiles and the SAME selected-prefix certificate. Its other endpoints have22 and32 arguments; their complete imported audits were retained and verified as well.",
 "For Support's U14 context, q=p+1, start=q, selected unchanged identifies the core and adapter room q+1<E with p+2<E. This is a proposed direct API composition; no new Lean adapter was authored here.",
 "The native adapter23 does not establish the historical full24 theorem in its original weakest domain: full24 assumes current low110 but no reflected ports or complete row/incoming profiles. Any bridge must explicitly derive those missing premises or the original full24 needs its own verification.",
 "No admission of historical39780-byte source763f, its full32 attachment, or the broader PairedFourteen graph is inferred from these subset originals.",
 "All173 existing files were read completely with stable before/after stat checks; all target/provider/copy object identities match. Original shared hardlinks were read only.",
 "The compiler/checker, original driver/helper/control and runtime receipt were freshly byte-bound. The remainder of the runtime library closure relies on its already accepted manifest custody and the preceding independent runtime review; no fresh full-library census is claimed.",
 "Root remains responsible for admission/publication and for choosing the smaller usable scope. Reviewer native, provider-original acquisition, ref mutation and theorem-admission counts are all zero."
]
report={"schema":"p196-fifteen-supplier-bounded-custody-review-v1","status":"PASS_BOUNDED_CUSTODY_AND_RELEVANT_ORIGINAL_DATA","reviewer":"/root/direct196_frontier","check_count":len(checks),"finding_count":len(findings),"checks":checks,"findings":findings,
 "scope":{"existing_originals":3,"full_endpoints":5,"original_native_stages":9,"reviewer_native":0,"provider_original_fetch":0,"ref_mutations":0,"admission_credit":0},
 "originals":originals,"full_types_and_audits":full_types,
 "historical":{"packet":C["historical_packet_pin"],"source":pin(hist),"audit":{k:P["files"]["ImportedAudit.lean.txt"][k] for k in ["bytes","sha256","git_blob"]},"full16_type":hist_types[wanted[0]],"full32_type":hist_types[wanted[1]],"full24_exclusion_source":pin(hist_e15),"full24_exclusion_type":etype,"status":"EXACT_NATIVE_OBLIGATION_UNLOCATED"},
 "bounded_inventory":D["named_file_inventory"],"saved_state":D["saved_state"],
 "runtime_prior_review":C["prior_independent_runtime_review"],"inputs":{"collected":pin(raw),"context":pin(Path(sys.argv[2]).read_bytes())}}
out=(json.dumps(report,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()
with Path(sys.argv[3]).open("xb") as f:f.write(out)
print(json.dumps({"status":report["status"],"checks":len(checks),"findings":len(findings),"report":pin(out)}))

