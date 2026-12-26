#!/usr/bin/env python3
"""Independent static byte, source, type and authority review. No project helpers or proof execution."""
from pathlib import Path
import hashlib,json,re,sys,copy
W=Path(__file__).resolve().parent
I=json.loads((W/"REVIEW_INPUTS.json").read_text());B=I["bodies"];C=I["candidate"];checks=[]
def pin(s):
 b=s.encode("utf-8")
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def ck(n,x,e=None):checks.append({"name":n,"pass":bool(x),"detail":e})
def ep(n,s,p):
 for k,v in pin(s).items():ck(n+"."+k,p[k]==v,{"actual":v,"expected":p[k]})
tree={r["path"]:r for r in I["git_tree"]["tree"] if r["type"]=="blob"}
local={r["path"]:r for r in I["local_inventory"]};reads={r["path"]:r for r in I["remote_reads"]}
ck("candidate.files19",len(B)==len(tree)==19)
ck("candidate.packet_tree",I["git_tree"]["sha"]==C["packet_tree"] and I["git_tree"]["truncated"] is False)
for p,s in B.items():
 q=pin(s);r=tree[p]
 ck("current.actual_git."+p,q["git_blob_sha1"]==r["sha"] and q["bytes"]==r["size"] and r["mode"]=="100644")
 ck("current.local_exact."+p,all(q[k]==local[p][k] for k in q) and local[p]["mode"]=="0o644")
 ck("current.full_remote."+p,reads[p]["complete"] and all(q[k]==reads[p][k] for k in q))
co=I["commit_record"]
ck("commit.identity",co["sha"]==C["commit"] and co["tree"]==C["tree"] and co["parents"]==[C["sole_parent"]])
ck("commit.exact19_additions",len(co["files"])==19 and all(f["status"]=="added" for f in co["files"]))
for f in co["files"]:
 p=f["filename"][len(C["root"])+1:]
 ck("commit.path."+p,f["filename"].startswith(C["root"]+"/") and p in tree and f["sha"]==tree[p]["sha"])
m=json.loads(B["SOURCE_MANIFEST.json"])
ck("manifest.exclusion",m["excludes"]==["SOURCE_MANIFEST.json"])
ck("manifest.inventory",set(m["files"])==set(B)-{"SOURCE_MANIFEST.json"})
for p,r in m["files"].items():
 ck("manifest."+p,all(pin(B[p])[k]==r[k] for k in ("bytes","sha256","git_blob_sha1")) and r["mode"]=="100644")
pr=json.loads(B["PRIOR_SOURCE_BINDINGS.json"]);pt={r["path"]:r for r in I["prior_tree"]["tree"] if r["type"]=="blob"}
ck("prior57.complete",len(pr["files"])==len(pt)==57 and set(pr["files"])==set(pt))
for p,r in pr["files"].items():
 ck("prior57.actual_git."+p,pt[p]["sha"]==r["git_blob_sha1"] and pt[p]["size"]==r["bytes"] and pt[p]["mode"]==r["mode"])
prev=json.loads(B["prior_review/INDEPENDENT_SOURCE_REVIEW.json"])
ck("prior.review_exact",I["prior_review_remote"]==B["prior_review/INDEPENDENT_SOURCE_REVIEW.json"])
ep("prior.bindings",I["prior_bindings_remote"],prev["static_verification"]["bindings"])
ck("prior.review_scope",prev["status"]=="PASS_UNCOMPILED" and prev["candidate"]["commit"]==pr["commit"])
s=B["draft/OuterElevenTenEightFourNineEighteen.lean.txt"];old=B["prior_source/OuterElevenTenEightFourNineEighteen.lean.txt"];audit=B["draft/ImportedAudit.lean.txt"];d=json.loads(B["PROOF_DELTA.json"])
ep("source",s,d["source"]);ep("old_source",old,d["original_source"]);ep("audit",audit,d["audit"])
ck("delta.single_before",old.count(d["before"])==1)
ck("delta.single_after",s.count(d["after"])==1)
ck("delta.exact_forward",old.replace(d["before"],d["after"],1)==s)
ck("delta.exact_inverse",s.replace(d["after"],d["before"],1)==old)
ck("delta.private_name",d["private_proof"]=="a9_cases")
ck("delta.unchanged_header",d["before"].split(":= by",1)[0]==d["after"].split(":= by",1)[0])
headers=lambda x:[{"name":n,"header":h} for n,h in re.findall(r"(?ms)^(?:private )?theorem\s+(\w+)\b(.*?)(?::=\s*by)",x)]
ck("headers.exact36",len(headers(s))==len(headers(old))==36 and headers(s)==headers(old))
ck("carry.derived_bit","have hcarry : (x + h) / 10 = 0 ∨ (x + h) / 10 = 1 := by omega" in d["after"])
ck("carry.two_splits",d["after"].count("rcases hcarry with hcarry | hcarry")==2)
ck("carry.two_rewrites",d["after"].count("all_goals rw [hcarry] at he")==2)
ck("carry.four_linear_closures",d["after"].count("all_goals omega")==2)
ck("carry.fixed_low6","have hy0 : (6 + l) / 10 = 0 := by omega\n    rw [hy0, Nat.add_zero] at he" in d["after"])
ck("carry.fixed_low15","have hy1 : (15 + l) / 10 = 1 := by omega\n    rw [hy1] at he" in d["after"])
ck("carry.hypotheses_exact",all(x in d["after"].split(":= by",1)[0] for x in ["hx : x ≤ 18","hy : y = 6 ∨ y = 15","hl : l ≤ 1","hh : h ≤ 1"]))
opts=lambda z:re.findall(r"(?m)^(?:import |set_option ).*$",z)
ck("imports_options.unchanged",opts(s)==opts(old))
ck("options.not_increased","set_option maxRecDepth 100000" in s and "set_option maxHeartbeats 8000000" in s)
ck("source.no_admissions",not re.search(r"(?m)^\s*(?:sorry|admit|axiom)\b",s))
ck("source.no_native_decide","native_decide" not in s)
pub=json.loads(B["PUBLIC_TYPES.json"]);end=json.loads(B["ENDPOINTS.json"])["endpoints"][0]
name=end["endpoint"].split(".")[-1];marker="theorem "+name
suffix=s[s.index(marker):];old_suffix=old[old.index(marker):]
ck("public.full_suffix_exact",suffix==old_suffix);ep("public.suffix",suffix,d["full_public_suffix"])
ty=suffix[len(marker):].split(":= by",1)[0].rstrip();aty=audit.split("\nexample",1)[1].split(":= by",1)[0].rstrip()
ck("public.literal_audit",ty==aty==pub["literal_full_type"]==pub["literal_audit_type"]==prev["literal_full_type"]["text"])
ck("public.prior_literal_bytes",pin(ty)["bytes"]==prev["literal_full_type"]["bytes"])
ck("public.prior_literal_sha",pin(ty)["sha256"]==prev["literal_full_type"]["sha256"])
ep("public.type",ty,pub["type_hash"])
ck("public.endpoint_type_hash",pin(ty)["sha256"]==end["type_sha256"])
ck("public.original_prefix",ty.startswith(pub["original_binder_prefix"]))
binders=re.findall(r"\((\w+)\s*:",pub["original_binder_prefix"])
ck("public.17_14",len(binders)==17 and len([n for n in binders if n not in ("t","d","L")])==14,binders)
ck("public.five_conclusion_arrows",all(x in ty for x in ["columnSum d L 4 = 9 →","columnSum d L 5 = 8 →","columnSum d L 7 = 4 →","columnSum d L 8 = 9 →","columnSum d L 9 = 18 →"]))
ck("audit.original_identity",pin(audit)["sha256"]==pr["files"]["draft/ImportedAudit.lean.txt"]["sha256"]==prev["audit"]["sha256"])
ck("audit.full_direct_application","exact "+end["endpoint"] in audit)
ck("same_physical_caller","a9_cases (A 9) (A 8) (carry A 8) (carry A (V - 10))\n      (hA.2.2.1 9 hi9A) hA8 hABit8 hABit10 hPEmit9" in s)
ck("same_retained_history",all(x in ty for x in ["Canonical (orbit 196 (t - 2)) a V","Canonical (orbit 196 (t - 1)) p W","W = V + 1 ∧ L = W + 1","nextColumns (columnSum a V) V i = columnSum p W i","nextColumns (columnSum p W) W i = columnSum d L i"]))
a=json.loads(B["ACCEPTED_INPUTS43.json"]);pa=json.loads(I["prior_accepted_inputs"]);g=json.loads(B["EXACT_SOURCE_CLOSURE.json"]);pg=json.loads(I["prior_closure"])
ck("accepted.whole_manifest_exact",B["ACCEPTED_INPUTS43.json"]==I["prior_accepted_inputs"])
ep("accepted.prior_manifest_pin",B["ACCEPTED_INPUTS43.json"],pr["files"]["ACCEPTED_INPUTS43.json"])
ck("accepted43.count",len(a["imports"])==43)
for row,prr in zip(a["imports"],pa["imports"]):
 ck("accepted.record."+row["module"],row==prr)
ep("prior.closure_pin",I["prior_closure"],pr["files"]["EXACT_SOURCE_CLOSURE.json"])
norm=copy.deepcopy(g)
targets=[r for r in norm["nodes"] if r["module"]==end["module"]]
ck("closure.exact_target_source",len(targets)==1 and targets[0]["source_sha256"]==pin(s)["sha256"] and targets[0]["object_sha256"] is None)
targets[0]["source_sha256"]=pin(old)["sha256"]
ck("closure.only_target_hash_changed",norm==pg)
graph={r["module"]:r["imports"] for r in g["nodes"]};mods={r["module"] for r in a["imports"]}
ck("closure44.complete",len(graph)==44 and set(graph)==mods|{end["module"]})
direct=re.findall(r"(?m)^import (.+)$",s)
ck("closure.direct_accepted49",direct==graph[end["module"]]==["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"])
ck("closure.exact_counts",g["counts"]=={"nodes":44,"project_edges":80,"standard_edges":5})
edges=[{"from":n,"to":dep} for n,deps in graph.items() for dep in deps if dep in graph]
std=[{"from":n,"to":dep} for n,deps in graph.items() for dep in deps if dep not in graph]
ck("closure.project_edges",edges==g["project_edges"] and len(edges)==80)
ck("closure.standard_edges",std==g["standard_edges"] and len(std)==5 and all(r["to"]=="Std" for r in std))
seen=set();active=set();cycles=[]
def dfs(n):
 if n in active:cycles.append(n);return
 if n in seen:return
 active.add(n)
 for dep in graph[n]:
  if dep in graph:dfs(dep)
 active.remove(n);seen.add(n)
dfs(end["module"])
ck("closure.reachable_acyclic",seen==set(graph) and not cycles and g["missing"]==[] and g["cycles"]==[] and g["unreachable"]==[])
out=json.loads(B["original_repair1_failure/OUTCOME.json"])
ck("failure.original_outcome_exact",I["actual_outcome_remote"]==B["original_repair1_failure/OUTCOME.json"])
ep("failure.original_compile_log",I["actual_compile_log"],out["compile_log"])
ck("failure.actual_ids",out["original_run"]==51884678468 and out["original_job"]==160411962012 and out["head"]==d["origin"]["actual_head"] and out["attempt"]==1)
ck("failure.one_compile",len(out["observed_stages"])==1 and out["observed_stages"][0]["stage"]=="compile" and out["observed_stages"][0]["returncode"]==1)
ck("failure.two_exact_errors",re.findall(r"\.lean:(\d+):(\d+): error:",I["actual_compile_log"])==[("83","4"),("86","4")])
ck("failure.rejected_sorry","sorryAx" in I["actual_compile_log"] and out["recovery_axioms"]["rejected"] is True)
ck("failure.no_new_object_replay_audit",out["new_objects"]==[] and out["accepted_targets"]==[] and out["official_replay_reached"] is False and out["full_type_audit_reached"] is False)
ck("failure.original43_runtime_preserved",out["all43_original_input_and5151_runtime_guards_passed"] is True and out["observed_stages"][0]["postcheck"]["status"]=="passed")
ck("candidate.uncompiled",json.loads(B["STATUS.json"])["status"]=="SOURCE_ONLY_UNCOMPILED")
result={"schema":1,"status":"PASS_DATA_ONLY" if all(x["pass"] for x in checks) else "FAIL_DATA_ONLY","check_count":len(checks),"checks":checks,"failed":[x for x in checks if not x["pass"]],"candidate":C,"source":pin(s),"audit":pin(audit),"literal_full_type":ty,"public_telescope":pub["original_binder_prefix"],"full_audit_text":audit,"theorem_headers":headers(s),"current_native_execution":False,"model_evaluations":0,"project_helper_invocations":0,"provider_acquisitions":0,"ref_mutations":0}
(W/"REVIEW_CHECK_RESULT.json").write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"status":result["status"],"check_count":len(checks),"failed":result["failed"]},ensure_ascii=False))
sys.exit(0 if not result["failed"] else 1)
