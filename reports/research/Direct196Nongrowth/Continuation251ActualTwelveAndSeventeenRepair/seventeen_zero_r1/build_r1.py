from pathlib import Path
import hashlib,json,re,sys

ROOT=Path(__file__).resolve().parent
def raw(x): return json.dumps(x,ensure_ascii=False,indent=2)+"\n"
def pin(s):
 b=s.encode("utf-8")
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def must(ok,name,detail=None):
 if not ok: raise AssertionError(name)
 q={"name":name,"passed":True}
 if detail is not None:q["detail"]=detail
 checks.append(q)
def write(name,s):
 p=ROOT/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(s.encode("utf-8"))
 assert p.read_bytes()==s.encode("utf-8"),name

I=json.loads((ROOT/"INPUTS.json").read_text())
T=I["texts"];old=T["original_source"];audit=T["original_audit"]
oldpacket=json.loads(T["original_packet"]);oldmeta=json.loads(T["original_endpoints"])
result=json.loads(T["original_result"]);receipt=json.loads(T["compile_receipt"])
activation=json.loads(T["original_activation"]);reuse=json.loads(T["dependency_reuse"])
checks=[]
must(pin(old)==oldpacket["source"],"Original full source matches immutable original packet")
must(pin(audit)==oldpacket["audit"],"Original complete audit matches immutable packet")
must(old==T["failed_work_source"],"Observed failure used exact original source")
must(audit==T["failed_audit"],"Observed failure kept exact complete literal audit")
must(T["original_endpoints"]==T["failed_endpoints"],"Observed original endpoint metadata is exact")
for f in oldpacket["files"]:
 must(pin(f["content"])=={k:f[k] for k in ("bytes","sha256","git_blob")},"Original packet member is exact: "+f["path"])
must(oldpacket["module"]==oldmeta["module"]==result["module"]==activation["module"],"All original identities bind the same module")
must(result["status"]=="FAILED" and result["acceptance_credit"]==0,"Original failed result grants no acceptance")
must(result["native_processes"]==1 and result["old_native"]==0,"Original has one new compile and zero old native")
must(len(result["stages"])==1 and result["stages"][0]==receipt,"Original result retains the sole exact compile receipt")
must(receipt["exit_code"]==1 and receipt["status"]=="FAIL","Original compile actually failed")
must(result["axioms"] is None,"Failed diagnostic axiom output is not an accepted audit")
must(pin(T["compile_log"])["sha256"]==receipt["log_sha256"],"Full raw failed log is receipt-bound")
must(receipt["source_sha256"]==pin(old)["sha256"] and result["source_sha256"]==pin(old)["sha256"],"Failure source hashes match")
must(receipt["audit_source_sha256"]==pin(audit)["sha256"] and result["audit_sha256"]==pin(audit)["sha256"],"Failure audit hashes match")
errors=re.findall(r"\.lean:(\d+):(\d+): error:",T["compile_log"])
must(errors==[("56","51"),("77","49")],"Exactly the two reported source diagnostics are retained",errors)
must("carry f (v + 1 + 1)" in T["compile_log"] and "carry f (v + 2)" in T["compile_log"],"First actual diagnostic exposes unnormalized successor index")
must("backCarry f F (v + 2 + 1)" in T["compile_log"] and "backCarry f F (v + 3)" in T["compile_log"],"Second actual diagnostic exposes unnormalized successor index")
must(reuse["old_native"]==0 and pin(T["dependency_reuse"])["sha256"]==receipt["dependency_reuse_sha256"],"Exact prior copied-dependency receipt is preserved")
recipes=[
 {"label":"hBalance successor-index normalization","old":"        10*backCarry f F (v+1)+carry f (v+1) := by omega\n","new":"        10*backCarry f F (v+1)+carry f (v+1) := by\n    simp only [Nat.add_assoc] at hLowP hBackP\n    omega\n","observed_line":56},
 {"label":"hTen successor-index normalization","old":"  have hTen : f (v+2)=10 ∧ carry f (v+3)=1 := by omega\n","new":"  have hTen : f (v+2)=10 ∧ carry f (v+3)=1 := by\n    simp only [Nat.add_assoc] at hLowS hBackS\n    omega\n","observed_line":77}
]
new=old
for r in recipes:
 must(new.count(r["old"])==1,"Unique observed old proof span: "+r["label"])
 r["old_byte_offset"]=len(old[:old.index(r["old"])].encode())
 new=new.replace(r["old"],r["new"],1)
 must(new.count(r["new"])==1,"Unique repaired proof span: "+r["label"])
back=new
for r in reversed(recipes):back=back.replace(r["new"],r["old"],1)
must(back==old,"Complete proof-delta inverse recovers the full failed original")
name="growing_seventeen_zero_predecessor"
begin=old.index("theorem "+name)
header=old[begin:old.index(" := by",begin)]
newbegin=new.index("theorem "+name)
must(header==new[newbegin:new.index(" := by",newbegin)],"Complete public full1 statement is byte-identical")
must(old[:begin]==new[:newbegin],"Entire import/options/private scalar helper prefix is byte-identical")
must(new.count("simp only [Nat.add_assoc] at ")==2,"Only the two requested index normalizations are added")
must(re.findall(r"^(?:private )?(?:theorem|def) (\w+)",old,re.M)==re.findall(r"^(?:private )?(?:theorem|def) (\w+)",new,re.M),"All declaration names and visibility are unchanged")
must(re.findall(r"^set_option .*",old,re.M)==re.findall(r"^set_option .*",new,re.M),"All resource and source options are unchanged")
must(re.findall(r"^import .*",old,re.M)==re.findall(r"^import .*",new,re.M),"Foundation-only literal import is unchanged")
must("#print axioms "+name in new and new[new.index("#print axioms"):]==old[old.index("#print axioms"):],"Exact axiom query suffix is retained")
must(len(oldmeta["endpoints"])==1 and oldmeta["endpoints"][0]["argument_count"]==12,"Full1 public12 endpoint inventory is preserved")
must(oldmeta["endpoints"][0]["fully_qualified_name"]==oldpacket["module"]+"."+name,"Public fully-qualified endpoint is retained")
example=audit[audit.index("example"):audit.index(" := by",audit.index("example"))]
must(example=="example"+header[len("theorem "+name):],"Literal imported audit checks the complete unchanged public type")
args=oldmeta["endpoints"][0]["argument_names"]
must(args==["f","a","F","A","v","hf","hAF","hfg","hfa","hRoom","hSeventeen","hZero"],"All 12 explicit arguments remain unchanged")
must(" ".join(args)+"\n" in audit,"Complete literal audit instantiates all original arguments")
must(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b",new),"Repaired source contains no bypass declaration or tactic")

delta={"schema":"p196-growing-seventeen-zero-r1-proof-delta-v1","status":"PROOF_ONLY_SOURCE_REPAIR_NATIVE_PENDING","original_source":pin(old),"current_source":pin(new),"unchanged_audit":pin(audit),"recipes":recipes,"public_header_exact":header,"argument_count":12,"native":0,"scope":"Only two local proof bodies normalize Nat successor indices before the unchanged omega calls. No new public hypothesis, scalar row, helper, import or resource change.","observed_original":{"source_commit":result["source_commit"],"activation":result["activation_blob"],"compile":pin(T["compile_receipt"]),"log":pin(T["compile_log"]),"result":pin(T["original_result"])}}
metadata=json.loads(T["original_endpoints"])
metadata["schema"]="p196-seventeen-zero-complete-endpoints-r1"
metadata["status"]="SOURCE_ONLY_REPAIR_NATIVE_PENDING"
metadata["source"]=pin(new)
metadata["audit"]=pin(audit)
metadata["full_endpoint_count"]=1
metadata["original_metadata"]=pin(T["original_endpoints"])
metadata["source_delta"]=pin(raw(delta))
must(metadata["endpoints"]==oldmeta["endpoints"],"Original complete endpoint metadata array is unchanged")
must(metadata["audit"]==oldmeta["audit"],"Current metadata keeps exact old full audit pin")
must(metadata["source"]!=oldmeta["source"],"Current source metadata explicitly changes to repaired bytes")
description="""# GrowingSeventeenZero R1

The original compile reported exactly two failed omega goals. The first treated carry/backCarry at v+1+1 separately from v+2; the second treated backCarry at v+2+1 separately from v+3.

The repair adds simp only [Nat.add_assoc] to the two local pairs of column equations before the existing arithmetic proofs. The complete public12 statement, private scalar helper, Foundation import, all options and full1 literal audit are unchanged. The exact inverse recipes recover the original source.

All prior failed source, raw log, receipt, activation, result and copied-dependency receipt are retained. The failed log's sorryAx diagnostic is historical failure output and is not accepted axiom evidence. This packet grants no native or theorem acceptance.
"""
report={"schema":"p196-growing-seventeen-zero-r1-author-checks-v1","status":"PASS","checks_passed":len(checks),"checks":checks,"source":pin(new),"audit":pin(audit),"full_endpoints":1,"arguments":[12],"delta_count":2,"execution":{"kind":"DATA_ONLY_PYTHON","lean":False,"native":0,"provider_originals":0,"refs":0},"qualification":"Author proof-delta and custody checks only; independent review and fresh native remain separate."}
files={
 oldpacket["source_path"]:new,
 "ImportedAudit.lean.txt":audit,
 "ENDPOINTS.json":raw(metadata),
 "PROOF_DELTA.json":raw(delta),
 "AUTHOR_CHECKS.json":raw(report),
 "PROOF.md":description,
 "INPUTS.json":(ROOT/"INPUTS.json").read_text(),
 "build_r1.py":Path(__file__).read_text(),
 "history/original_source.lean.txt":old,
 "history/original_ImportedAudit.lean.txt":audit,
 "history/original_ENDPOINTS.json":T["original_endpoints"],
 "history/original_SOURCE_PACKET.json":T["original_packet"],
 "history/original_build_packet.py":T["original_builder"],
 "failure/compile.log":T["compile_log"],
 "failure/compile.json":T["compile_receipt"],
 "failure/RESULT.json":T["original_result"],
 "failure/ACTIVATION.json":T["original_activation"],
 "failure/dependency-reuse.json":T["dependency_reuse"],
 "failure/work_source.lean.txt":T["failed_work_source"],
 "failure/ImportedAudit.lean":T["failed_audit"],
 "failure/ENDPOINTS.json":T["failed_endpoints"]
}
packet={"schema":"p196-growing-seventeen-zero-r1-source-packet-v1","status":"SOURCE_ONLY_REPAIR_NATIVE_PENDING","module":oldpacket["module"],"source_path":oldpacket["source_path"],"audit_path":"ImportedAudit.lean.txt","source":pin(new),"audit":pin(audit),"endpoint_count":1,"full_endpoint_count":1,"argument_counts":[12],"original_packet":pin(T["original_packet"]),"original_source_commit":result["source_commit"],"delta":pin(raw(delta)),"author_checks":pin(raw(report)),"prior_verified_obstruction":oldpacket.get("prior_verified_obstruction"),"foundation_source":oldpacket.get("foundation_source"),"files":[{"path":p,**pin(s),"content":s} for p,s in files.items()],"execution":{"native":0,"provider_originals":0,"refs":0}}
packetraw=raw(packet)
for n,s in files.items():write(n,s)
write("SOURCE_PACKET.json",packetraw)
reproduction={"schema":"p196-growing-seventeen-zero-r1-data-reproduction-v1","status":"PASS","command":"python3 build_r1.py","inputs":pin(files["INPUTS.json"]),"builder":pin(files["build_r1.py"]),"files":{n:pin(s) for n,s in files.items()},"packet":pin(packetraw),"full_readbacks":len(files)+1,"author_checks":len(checks),"no_native":True}
write("REPRODUCTION.json",raw(reproduction))
print(raw({"status":"PASS","author_checks":len(checks),"source":pin(new),"audit":pin(audit),"packet":pin(packetraw),"files":len(files),"reproduction":pin(raw(reproduction))}))
