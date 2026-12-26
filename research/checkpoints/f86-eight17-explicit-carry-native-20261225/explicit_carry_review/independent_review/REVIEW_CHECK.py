#!/usr/bin/env python3
"""Data-only review of a frozen one-proof Lean source delta. Never invokes Lean or a project helper."""
from pathlib import Path
import hashlib,json,re,sys
W=Path(__file__).resolve().parent
I=json.loads((W/"REVIEW_INPUTS.json").read_text())
B=I["bodies"]; C=I["candidate"]; checks=[]
def pin(s):
 b=s.encode("utf-8")
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def ck(name,ok,detail=None):
 checks.append({"name":name,"pass":bool(ok),"detail":detail})
def equal_pin(name,s,p):
 q=pin(s)
 for k in ("bytes","sha256","git_blob_sha1"):
  ck(name+"."+k,q[k]==p[k],{"actual":q[k],"expected":p[k]})
tree={r["path"]:r for r in I["git_tree"]["tree"] if r["type"]=="blob"}
ck("current.complete17",len(B)==len(tree)==17)
ck("current.tree_sha",I["git_tree"]["sha"]==C["packet_tree"])
ck("current.tree_not_truncated",I["git_tree"].get("truncated") is False)
local={x["path"]:x for x in I["local_inventory"]}
reads={x["path"]:x for x in I["remote_reads"]}
for p,s in B.items():
 q=pin(s);r=tree[p]
 ck("git."+p,q["git_blob_sha1"]==r["sha"] and q["bytes"]==r["size"] and r["mode"]=="100644",q)
 ck("local."+p,all(q[k]==local[p][k] for k in q) and local[p]["mode"]=="0o644")
 ck("complete_read."+p,reads[p]["complete"] and all(q[k]==reads[p][k] for k in q))
commit=I["commit_record"]
ck("commit.identity",commit["sha"]==C["commit"] and commit["tree"]==C["tree"] and commit["parents"]==[C["sole_parent"]])
ck("commit.exact17additions",len(commit["files"])==17 and all(r["status"]=="added" and r["filename"]==C["root"]+"/"+r["filename"].split(C["root"]+"/",1)[1] for r in commit["files"]))
for f in commit["files"]:
 p=f["filename"][len(C["root"])+1:]
 ck("commit.file."+p,p in tree and tree[p]["sha"]==f["sha"])
m=json.loads(B["SOURCE_MANIFEST.json"])
ck("manifest.exclusion",m["excludes"]==["SOURCE_MANIFEST.json"])
ck("manifest.paths",set(m["files"])==set(B)-{"SOURCE_MANIFEST.json"})
for p,r in m["files"].items():
 ck("manifest."+p,all(pin(B[p])[k]==r[k] for k in ("bytes","sha256","git_blob_sha1")) and r["mode"]=="100644")
pr=json.loads(B["PRIOR_SOURCE_BINDINGS.json"])
pt={r["path"]:r for r in I["prior_tree"]["tree"] if r["type"]=="blob"}
ck("prior.exact46",len(pr["files"])==len(pt)==46 and set(pr["files"])==set(pt))
for p,r in pr["files"].items():
 ck("prior.actual_git."+p,pt[p]["sha"]==r["git_blob_sha1"] and pt[p]["size"]==r["bytes"] and pt[p]["mode"]==r["mode"])
prev=json.loads(B["prior_review/INDEPENDENT_SOURCE_REVIEW.json"])
prev_bind=json.loads(I["prior_review_bindings_remote"])
ck("prior.review_complete_equal",I["prior_review_remote"]==B["prior_review/INDEPENDENT_SOURCE_REVIEW.json"])
equal_pin("prior.review_companion",I["prior_review_bindings_remote"],prev["bindings"])
ck("prior.review_genuine_fields",prev["status"]=="PASS_UNCOMPILED" and prev["candidate"]["commit"]==pr["commit"] and prev["source"]["sha256"]=="1cbe783b07c1f6a3d104896aa257cb76fa8c797d2ff1a70140535d7e8ccc5eee")
s=B["draft/OuterElevenTenEightFourNineSeventeen.lean.txt"]; old=B["prior_source/OuterElevenTenEightFourNineSeventeen.lean.txt"];a=B["draft/ImportedAudit.lean.txt"]
d=json.loads(B["PROOF_DELTA.json"])
equal_pin("source",s,d["source"]);equal_pin("old_source",old,d["original_source"]);equal_pin("audit",a,d["audit"])
ck("delta.one_before",old.count(d["before"])==1)
ck("delta.one_after",s.count(d["after"])==1)
ck("delta.forward",old.replace(d["before"],d["after"],1)==s)
ck("delta.inverse",s.replace(d["after"],d["before"],1)==old)
pat=r"(?ms)^(?:private )?theorem\s+(\w+)\b(.*?)(?::=\s*by)"
headers=lambda z:[{"name":n,"header":h} for n,h in re.findall(pat,z)]
hs,ho=headers(s),headers(old)
ck("headers.exact20",len(hs)==len(ho)==20 and hs==ho)
before_header=d["before"].split(":= by",1)[0];after_header=d["after"].split(":= by",1)[0]
ck("changed_header.exact",before_header==after_header)
changed_name=d["private_proof"]
ck("changed_name",changed_name=="grand_ninth_from_nine")
ck("carry.derived_exact","have hcarry : (z + b) / 10 = 0 ∨ (z + b) / 10 = 1 := by omega" in d["after"])
ck("carry.splits_exact",d["after"].count("rcases hcarry with hcarry | hcarry")==2)
ck("carry.rewrites_exact",d["after"].count("all_goals rw [hcarry] at he")==2)
ck("carry.arithmetic_closes_exact",d["after"].count("all_goals omega")==2)
ck("carry.original_hypotheses",all(x in after_header for x in ["hx : x = 6 ∨ x = 15","hz : z ≤ 18","hb : b ≤ 1","(z + (x + 1) / 10) % 10","(x + (z + b) / 10) % 10"]))
ck("carry.no_admitted_or_native_term",re.search(r"\b(sorry|admit|axiom|native_decide)\b",d["after"]) is None)
opts=lambda z:re.findall(r"(?m)^(?:import |set_option ).*$",z)
ck("imports_options.exact",opts(s)==opts(old))
ck("options.stricter_historical1024","set_option maxRecDepth 1024" in s)
ck("source.no_admissions",re.search(r"(?m)^\s*(?:sorry|admit|axiom)\b",s) is None)
ck("source.no_new_native_decide",s.count("native_decide")==old.count("native_decide")==0)
ep=json.loads(B["ENDPOINTS.json"])["endpoints"][0]
pub=json.loads(B["PUBLIC_TYPES.json"])
name=ep["endpoint"].split(".")[-1]
marker="theorem "+name
suffix=s[s.index(marker):];oldsuffix=old[old.index(marker):]
ck("public.suffix_exact",suffix==oldsuffix)
equal_pin("public.suffix",suffix,d["full_public_suffix"])
ty=suffix[len(marker):].split(":= by",1)[0].rstrip()
aty=a.split("\nexample",1)[1].split(":= by",1)[0].rstrip()
ck("public.source_audit_type",ty==aty)
ck("public.endpoint_literal",ty==ep["literal_type"]==ep["audit_literal_type"])
ck("public.metadata_literal",ty==pub["literal_full_type"]==prev["literal_full_type"])
ck("public.literal_sha",pin(ty)["sha256"]==ep["literal_type_sha256"]==ep["audit_literal_type_sha256"])
names=re.findall(r"(?m)^\s*\((\w+)\s*:",ty.split(" :\n",1)[0])
# The first line contains four binders, so count opening binder occurrences before the conclusion.
telescope=ty[:ty.index(" :\n    columnSum")]
binders=re.findall(r"\((\w+)\s*:",telescope)
ck("public.original17_14",len(binders)==17 and len([n for n in binders if n not in ("t","d","L")])==14,binders)
ck("public.five_conditional_antecedents",all(x in ty for x in ["columnSum d L 4 = 9 →","columnSum d L 5 = 8 →","columnSum d L 7 = 4 →","columnSum d L 8 = 9 →","columnSum d L 9 = 17 →"]))
ck("public.Q9three_not_excluded","1 ≤ Q (columnSum d L) L 9 ∧ Q (columnSum d L) L 9 ≤ 4" in ty and "≠ 3" not in ty)
ck("audit.original_byte_identity",pin(a)["sha256"]==pr["files"]["draft/ImportedAudit.lean.txt"]["sha256"]==prev["audit"]["sha256"])
ck("audit.direct_full_application","exact "+ep["endpoint"] in a and "t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree" in a)
ck("physical.caller_unchanged","grand_ninth_from_nine (A 8) (A 9) (carry A (V - 10))\n      hA8 (hA.2.2.1 9 hi9A) hABit10 hPEmit9" in s)
ck("physical.same_two_edges",all(x in suffix for x in ["hAP hPU hUeight hUnine","(orbit 196 (t - 2))","(orbit 196 (t - 1))"]))
inp=json.loads(B["ACCEPTED_INPUTS42.json"]);g=json.loads(B["EXACT_SOURCE_CLOSURE.json"])
for path in ("ACCEPTED_INPUTS42.json","EXACT_SOURCE_CLOSURE.json"):
 equal_pin("prior.exact_reuse."+path,B[path],pr["files"][path])
ck("accepted.whole42_records",inp["imports"]==prev_bind["accepted_input_records"] and len(inp["imports"])==42)
for row,prior in zip(inp["imports"],prev_bind["accepted_input_records"]):
 ck("accepted.record."+row["module"],row==prior)
ck("accepted.graph_prior_exact",g["graph"]==prev_bind["source_graph"])
mods={r["module"] for r in inp["imports"]};graph=g["graph"];target=ep["module"]
ck("closure43",len(graph)==43 and set(graph)==mods|{target})
imports=re.findall(r"(?m)^import (.+)$",s)
ck("closure.direct",imports==g["direct_imports"]==graph[target]==["P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation"])
ck("closure.no_pending",g["pending_dependency_modules"]==[] and target not in mods)
ck("closure.targets",g["new_modules"]==g["endpoints"]==1 and g["accepted_inputs"]==42)
project=sum(v in graph for deps in graph.values() for v in deps)
standard=sum(v not in graph for deps in graph.values() for v in deps)
ck("closure.edges79plus5",project==79 and standard==5 and project==g["project_edges"] and standard==g["standard_edges"])
seen=set()
def visit(n):
 if n in seen:return
 seen.add(n)
 for dep in graph[n]:
  if dep in graph:visit(dep)
visit(target)
ck("closure.all_reachable",seen==set(graph))
order=g["topological_order"];pos={x:i for i,x in enumerate(order)}
ck("closure.topological",len(order)==len(graph) and set(order)==set(graph) and all(pos[dep]<pos[n] for n,deps in graph.items() for dep in deps if dep in graph))
ck("closure.only_five_Std",all(dep=="Std" or dep.startswith("Std.") for deps in graph.values() for dep in deps if dep not in graph))
ck("authority.no_native_for_bypassed",d["origin"]["native_attempts_of_pending_source"]==0 and json.loads(B["AUTHORITY_BINDINGS.json"])["bypassed_controls_native_attempts"]==0)
ck("status.uncompiled",json.loads(B["STATUS.json"])["status"]=="SOURCE_ONLY_UNCOMPILED" and json.loads(B["STATUS.json"])["native_acceptance"] is False)
result={"schema":1,"status":"PASS_DATA_ONLY" if all(c["pass"] for c in checks) else "FAIL_DATA_ONLY","check_count":len(checks),"checks":checks,"failed":[c for c in checks if not c["pass"]],"theorem_headers":hs,"literal_full_type":ty,"public_telescope":telescope,"full_audit_text":a,"source_pin":pin(s),"audit_pin":pin(a),"candidate":C,"native_processes":0,"model_evaluations":0,"provider_acquisitions":0,"controller_or_project_helper_invocations":0}
(W/"REVIEW_CHECK_RESULT.json").write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"status":result["status"],"check_count":len(checks),"failed":result["failed"]},ensure_ascii=False))
sys.exit(0 if not result["failed"] else 1)
