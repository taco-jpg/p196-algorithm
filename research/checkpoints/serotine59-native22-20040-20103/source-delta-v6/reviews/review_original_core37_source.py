"""Independent Core37 source review. No Lean, checker, generator or downloads."""
from pathlib import Path
import ast, hashlib, json, re
R=Path("/workspace/scratch/e7d374d77b0e/work59")
D="P196/FoldedDFAMonitor/Native22Refutation/"
N="Agent104.DFASafety.Native22Refutation.SavedRup20040_20103OriginalCore37"
IDS=list(range(20040,20053))+[20063,20064,20065,20066,20071,20072,20080]+list(range(20087,20104))
IX=[s-19463 for s in IDS]
EP=["original_hints_initial","original_local_unsat_all","original_core_entails_all"]
checks=[];inputs={}
def sha(b):return hashlib.sha256(b).hexdigest()
def ck(n,b):checks.append({"check":n,"pass":bool(b)})
def rd(p,h=None):
 b=(R/p).read_bytes();inputs[p]={"sha256":sha(b),"bytes":len(b)}
 if h:ck("pin:"+p,sha(b)==h)
 return b
def comp(s):return re.sub(r"\s+","",s)
def nums(s):return [int(v.strip()) for v in s.split(",") if v.strip()]
sp="sources/"+D+"SavedRup20040_20103OriginalCore37.lean.txt"
s=rd(sp,"9bef19e3e24bb56ea5495e529ad2eb1d2cde9c9c95efd369b2c5f3d7b0e2b358").decode()
m=json.loads(rd("provenance/original_core37_source.json","0647d6e4c624c7d6410c0f303fe1a186f3902ad1cb0b00d4f507405d727634f0"))
g=rd("programs/generate_original_core37.py","dfc60c2d515d4dfa7bcfcafbaa141c6d18d989361a02a2d745246eefff56f79e")
ast.parse(g)
old=rd("drafts/SavedRup20040_20103OriginalCore64.lean.txt","c61314bebee78901438f83235ff2f64b73507634e3c2a8a1ce5a9aec40bcfc83").decode()
raw=json.loads(rd("data/exact_saved_actions_20040_20103.json","3ceb34d434bd123d8c960b04cfcf4135c7718106786a82908e27ffaf470ae8b2"))
rawrev=json.loads(rd("reviews/original_actions_review.json","e881c4c4718d671b4b4b39385c0fe9bd4276e7e928be48a11e3d20615efb017d"))
acc=json.loads(rd("accepted_originalbindings37_recovery/accepted_originalbindings37_result.json","f55cdea091da451c6fdf259d36d1e738af005f567a0151f13a21fb4b1cdc9c97"))
ap="accepted_originalbindings37_recovery/artifact/gate/"
bs=rd(ap+"lean_env/"+D+"SavedRup20040_20103OriginalBindings37.lean","63c40d94a99e07c2130615b3ed7a21a3fe23d4cdbee38dfc88417d2c31488cc3").decode()
rd(ap+"lean_env/"+D+"SavedRup20040_20103OriginalBindings37.olean","30dc256def6a3b5d3ab890d1f84d8d291d1ff7690255f4250714bf157af48201")
rd(ap+"receipt.json","93fb1c6bda7147a76e4dc719e1d1e3ad16988090afc5bb4554f749ca0f2a870b")
apis={}
for p,h in {
"SavedTraceAssembly.lean":"29091ac8814fe8e72ad4b14b4f3dbf8a6efae90a9a7b936170f6b056166e8a20",
"SavedTraceAccess.lean":"687b4ed01479d69d3af9905f11353e99826a05acdff103c6b7ffdac1edd03de9",
"InitialClauseTransport.lean":"83ae7fd62a5341b29494e4db9f994d40f2ecdd20c5d474338bfa4225a5bcb870",
"RupComposition.lean":"e062a5ec1d361e89e5e60400c1520f804860fde52dcc52fe55a9689e43e3fdfe"}.items():
 apis[p]=rd("global_lean_env/"+D+p,h).decode()
ck("37_distinct_accepted_cases",len(IDS)==len(set(IDS))==37 and IDS==sorted(IDS))
ck("source_size",len(s.encode())==17756)
ck("manifest_source",m["source"]["sha256"]==inputs[sp]["sha256"] and m["source"]["bytes"]==17756)
ck("manifest_cases",m["action_ids"]==IDS and m["original_learned_indices"]==IX)
ck("manifest_endpoints",m["endpoints"]==[N+"."+n for n in EP])
ck("actual_prior_acceptance",acc["status"]=="PASS_ACTUAL_STRICT_COMPILE_OFFICIAL_SAME_OBJECT_REPLAY_IMPORTED_111_AUDITS" and acc["run_id"]==51658666579 and acc["artifact_id"]==17797312501)
ck("manifest_acceptance_binding",all(m["accepted_bindings_"+k]==acc[k] for k in ["source_sha256","object_sha256","receipt_sha256","run_id","artifact_id"]))
ck("prior_raw_review",rawrev["status"]=="PASS_ORIGINAL_ORDERED_DATA_AND_DELETION_LIVENESS")
ck("two_imports",re.findall(r"^import (\S+)$",s,re.M)==["P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalBindings37","Init.Data.Fin.Lemmas"])
ck("namespace",re.findall(r"^namespace (.+)$",s,re.M)==[N] and s.rstrip().endswith("end "+N))
ck("public_theorems",re.findall(r"^theorem (\w+)",s,re.M)==EP)
ck("axiom_prints",re.findall(r"^#print axioms (\w+)$",s,re.M)==EP)
ck("no_pending_dependency",not re.search(r"Remaining27|OriginalCore64|OriginalBlock64",s))
ck("no_proof_escape",not re.search(r"\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*axiom\b|skipKernelTC",s,re.M))
ixpart=s.split("def originalIndex : Fin 37 → Fin 11649 :=",1)[1].split("private theorem",1)[0]
ck("Fin37_map",list(map(int,re.findall(r"Fin\.cases \(⟨(\d+), by decide⟩ : Fin 11649\) <\|",ixpart)))==IX and ixpart.strip().endswith("Fin.elim0"))
hp=s.split("private theorem hints_initial_checked",1)[1].split("/-- Every original hint",1)[0]
up=s.split("theorem original_local_unsat_all",1)[1].split("/-- The original learned",1)[0]
ck("hint_cases_exhaustive",hp.count("refine Fin.cases ?_ ?_")==37 and hp.strip().endswith("exact Fin.elim0 j"))
ck("UNSAT_cases_exhaustive",up.count("refine Fin.cases ?_ ?_")==37 and up.strip().endswith("exact Fin.elim0 j"))
ck("UNSAT_constant_order",list(map(int,re.findall(r"exact SavedRup20040_20103OriginalBindings37\.original_local_unsat_(\d+)",up)))==IDS)
pat=re.compile(r"  refine Fin\.cases \?_ \?_\n  · change \(savedHintIndices\n      \(⟨(?P<index>\d+), by decide⟩ : Fin 11649\)\)\.all \(fun k => decide \(k < 19462\)\) = true\n    simp only \[savedHintIndices, learnedHints, (?P<binding>SavedRup20040_20103OriginalBindings(?:37|Remaining27))\.action_(?P<sid>\d+)_exact\] <;>\n      decide \+kernel\n")
blocks=list(pat.finditer(hp));hist={int(v["sid"]):v for v in pat.finditer(old)}
ck("historical64_complete",sorted(hist)==list(range(20040,20104)))
ck("hint_case_order",[int(v["sid"]) for v in blocks]==IDS)
acpat=re.compile(r"theorem action_(\d+)_exact : learnedAction \(⟨(\d+), by decide⟩ : Fin 11649\) = \.addRup (\d+) #\[([^\]]*)\] #\[([^\]]*)\] := by")
actions={int(v[1]):v for v in acpat.finditer(bs)}
records={r["saved_id"]:r for r in raw["records"]};rows=[]
for slot,(sid,idx,b) in enumerate(zip(IDS,IX,blocks,strict=True)):
 r=records[sid];a=actions[sid];h=r["saved_hints"]
 ck(f"case_{sid}_historical_bytes",b.group(0)==hist[sid].group(0))
 ck(f"case_{sid}_index",int(b["index"])==idx==r["learned_index"]==int(a[2]) and int(a[3])==sid and b["binding"]=="SavedRup20040_20103OriginalBindings37")
 ck(f"case_{sid}_original_literals_and_hints",nums(a[4])==r["learned_clause"] and nums(a[5])==h)
 ck(f"case_{sid}_initial_hints",all(1<=x<=19462 for x in h) and all(x["origin"]["kind"]=="core" for x in r["ordered_hint_clauses"]) and [x["id"] for x in r["ordered_hint_clauses"]]==h)
 typ=f"theorem original_local_unsat_{sid} : CNF.Unsat ((savedHintIndices (⟨{idx}, by decide⟩ : Fin 11649)).map savedClause ++ negUnits (learnedClause (⟨{idx}, by decide⟩ : Fin 11649))) := by"
 ck(f"case_{sid}_accepted_full_UNSAT_type",comp(typ) in comp(bs))
 mm=m["mapping_and_future_core64_reuse"][slot]
 ck(f"case_{sid}_manifest_mapping",mm["core37_index"]==slot and mm["saved_action"]==sid and mm["original_learned_index"]==idx and mm["core64_index"]==sid-20040 and mm["historical_hint_case_sha256"]==sha(b.group(0).encode()) and mm["future_core64_reuse"]=={n:f"SavedRup20040_20103OriginalCore37.{n} ⟨{slot}, by decide⟩" for n in EP})
 rows.append({"slot":slot,"saved_action":sid,"learned_index":idx,"hints":len(h),"largest_raw_hint":max(h),"all_hints_initial":True})
for name,statement in {
"original_hints_statement":"theorem original_hints_initial (j : Fin 37) : ∀ k ∈ savedHintIndices (originalIndex j), k < 19462 := by",
"original_UNSAT_statement":"theorem original_local_unsat_all : ∀ j : Fin 37, CNF.Unsat ((savedHintIndices (originalIndex j)).map savedClause ++ negUnits (learnedClause (originalIndex j))) := by",
"core_entailment_statement":"theorem original_core_entails_all (j : Fin 37) : EntailsClause compactCore (learnedClause (originalIndex j)) := by"}.items():ck(name,comp(statement) in comp(s))
ck("hint_ID_conversion_once",comp("(learnedHints j).toList.map (fun id => id - 1)") in comp(apis["SavedTraceAssembly.lean"]))
ck("initial_entailment_API",comp("theorem savedClause_initial_entailed (i : Fin 19462) : EntailsClause compactCore (savedClause i.val) := by") in comp(apis["SavedTraceAssembly.lean"]))
ck("generic_transport_API",comp("theorem entails_of_local_unsat {base hints : CNF α} {c : CNF.Clause α} (hh : ∀ d ∈ hints, EntailsClause base d) (h : CNF.Unsat (hints ++ negUnits c)) : EntailsClause base c := by") in comp(apis["RupComposition.lean"]))
ck("consequence_bridge", "exact savedClause_initial_entailed ⟨k, original_hints_initial j k hk⟩" in s and "· exact original_local_unsat_all j" in s and "obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc" in s)
fail=[x for x in checks if not x["pass"]]
report={
"schema":"p196-r59-original-core37-independent-source-review-v1",
"status":"PASS_SOURCE_ONLY_NATIVE_VERIFICATION_PENDING" if not fail else "SOURCE_REVIEW_FAILED",
"review_script_sha256":sha(Path(__file__).read_bytes()),
"source_sha256":inputs[sp]["sha256"],"inputs":inputs,
"checks_total":len(checks),"checks_passed":len(checks)-len(fail),"failures":fail,
"case_mapping":rows,
"manual_API_review":{
"Fin_cases":"37 branches reduce originalIndex by definitional equality; both proof chains terminate with Fin.elim0.",
"initial_hints":"Action equalities expose the accepted exact raw hint arrays. Every raw ID is positive and at most19462; the existing accessor subtracts one exactly once.",
"complete_formula":"Every UNSAT branch reuses the accepted full ordered hints plus negUnits theorem at the matching original index.",
"entailment":"List.mem_map exposes each hint index; original_hints_initial supplies Fin19462. savedClause_initial_entailed proves compactCore entails each hint. entails_of_local_unsat yields the original learned clause.",
"scope":"Exactly37 original compactCore consequences, with no circular prior learned-clause assumption. No compactCore UNSAT, all64 coverage, Remaining27 acceptance, or P196 verdict asserted.",
"likely_Lean_blocker":None,
"formal_acceptance":"Pending actual strict compilation, official same-object replay, and imported axiom audits."},
"checks":checks,"native_runs":0,"generator_runs":0,"prior_acceptance_audit_repeats":0,"downloads":0}
out=R/"reviews/original_core37_independent_source_review.json"
out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"checks_total":len(checks),"failures":fail,"report":str(out),"report_sha256":sha(out.read_bytes()),"script_sha256":report["review_script_sha256"]},indent=2))
if fail:raise SystemExit(1)
