"""Independent Core64 v2 source/partition review; no native execution."""
from pathlib import Path
import ast,hashlib,json,re
R=Path("/workspace/scratch/e7d374d77b0e/work59")
checks=[];pins={}
def sha(b):return hashlib.sha256(b).hexdigest()
def ck(n,v):checks.append({"check":n,"pass":bool(v)})
def rd(p,h):
 b=(R/p).read_bytes();pins[p]={"sha256":sha(b),"bytes":len(b)};ck("pin:"+p,sha(b)==h);return b
def cp(s):return re.sub(r"\s+","",s)
def nums(s):return [int(x.strip()) for x in s.split(",") if x.strip()]
s=rd("drafts/core64_v2/SavedRup20040_20103OriginalCore64.lean.txt","3eb9b34bf785d876796213e83536a230c00293de654488e9ddabaf86cb101b1f").decode()
m=json.loads(rd("provenance/original_core64_v2_source.json","443fad4a8ab7f646d1d4b97076128979c32c6e8341b948ac7d3b7390e707e43e"))
g=rd("programs/generate_original_core64_v2.py","3af618589c69f2fb19cf47045bd2da059f81bdceeab09e466fc12fa73f403861");ast.parse(g)
old=rd("drafts/SavedRup20040_20103OriginalCore64.lean.txt","c61314bebee78901438f83235ff2f64b73507634e3c2a8a1ce5a9aec40bcfc83").decode()
c37=rd("sources/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20040_20103OriginalCore37.lean.txt","9bef19e3e24bb56ea5495e529ad2eb1d2cde9c9c95efd369b2c5f3d7b0e2b358").decode()
b64=rd("drafts/SavedRup20040_20103OriginalBlock64.lean.txt","a74c9551cf1c6fcfe45a9b2030a59f3ba5f35d39bcde4ce6150364fef4607cc9").decode()
b27=rd("drafts/SavedRup20040_20103OriginalBindingsRemaining27.lean.txt","abd8007c0580b4a768d9af0999f6f2ab96d113d8516149567a78214bc6e93873").decode()
raw=json.loads(rd("data/exact_saved_actions_20040_20103.json","3ceb34d434bd123d8c960b04cfcf4135c7718106786a82908e27ffaf470ae8b2"))
rd("reviews/original_actions_review.json","e881c4c4718d671b4b4b39385c0fe9bd4276e7e928be48a11e3d20615efb017d")
rd("reviews/original_core37_independent_source_review.json","3b69701e9e43a14984de7ddd293cfa6e11d5ca79435815004dc0526d87295488")
prefix="global_lean_env/P196/FoldedDFAMonitor/Native22Refutation/"
assembly=rd(prefix+"SavedTraceAssembly.lean","29091ac8814fe8e72ad4b14b4f3dbf8a6efae90a9a7b936170f6b056166e8a20").decode()
composition=rd(prefix+"RupComposition.lean","e062a5ec1d361e89e5e60400c1520f804860fde52dcc52fe55a9689e43e3fdfe").decode()
N="Agent104.DFASafety.Native22Refutation.SavedRup20040_20103OriginalCore64"
eps=["original_hints_initial","original_core_entails_all"]
ck("size_namespace",len(s.encode())==23865 and re.findall(r"^namespace (.+)$",s,re.M)==[N] and s.rstrip().endswith("end "+N))
ck("public_endpoints_and_prints",re.findall(r"^theorem (\w+)",s,re.M)==eps and re.findall(r"^#print axioms (\w+)$",s,re.M)==eps and m["endpoints"]==[N+"."+n for n in eps])
ck("direct_imports",re.findall(r"^import (\S+)$",s,re.M)==["P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalBlock64","P196.FoldedDFAMonitor.Native22Refutation.SavedRup20040_20103OriginalCore37"])
indexpat=r"def originalIndex \(j : Fin 64\) : Fin 11649 :=\n[^\n]+\n"
idx=re.search(indexpat,s).group();oldidx=re.search(indexpat,old).group()
ck("originalIndex_byte_identical",idx==oldidx and sha(idx.encode())==m["historical_original_index_definition_sha256"])
for n in eps:
 p=r"theorem "+n+r" \(j : Fin 64\) :\n.*? := by\n"
 a=re.search(p,s,re.S).group();b=re.search(p,old,re.S).group()
 ck("unchanged_public_statement:"+n,a==b and sha(a.encode())==m["public_statements_unchanged"][n])
slots=[int(v) for v in re.findall(r"Fin\.cases \(⟨(\d+), by decide⟩ : Fin 64\) <\|",s)]
wanted=list(range(13,23))+list(range(27,31))+list(range(33,40))+list(range(41,47))
coreidx=[int(v) for v in re.findall(r"Fin\.cases \(⟨(\d+), by decide⟩ : Fin 11649\) <\|",c37)]
coreslots=[v-577 for v in coreidx]
ck("exact_disjoint_complete_partition",slots==wanted and len(slots)==len(set(slots))==27 and len(coreslots)==len(set(coreslots))==37 and set(slots).isdisjoint(coreslots) and sorted(slots+coreslots)==list(range(64)))
ck("manifest_partition_slots",m["remaining_slot_map"]==slots and m["remaining_action_ids"]==[20040+x for x in slots])
pat=re.compile(r"  refine Fin\.cases \?_ \?_\n  · change \(savedHintIndices\n      \(⟨(?P<index>\d+), by decide⟩ : Fin 11649\)\)\.all \(fun k => decide \(k < 19462\)\) = true\n    simp only \[savedHintIndices, learnedHints, (?P<binding>SavedRup20040_20103OriginalBindings(?:37|Remaining27))\.action_(?P<sid>\d+)_exact\] <;>\n      decide \+kernel\n")
blocks=list(pat.finditer(s));history={int(v["sid"]):v for v in pat.finditer(old)}
ck("only27_historical_hint_checks",[int(v["sid"]) for v in blocks]==[20040+x for x in slots] and s.count("decide +kernel")==27 and "SavedRup20040_20103OriginalBindings37.action_" not in s)
actions={int(v[1]):v for v in re.finditer(r"theorem action_(\d+)_exact : learnedAction \(⟨(\d+), by decide⟩ : Fin 11649\) = \.addRup (\d+) #\[([^\]]*)\] #\[([^\]]*)\] := by",b27)}
records={x["saved_id"]:x for x in raw["records"]}
for i,b in enumerate(blocks):
 sid=int(b["sid"]);idx=int(b["index"]);a=actions[sid];r=records[sid]
 ck(f"hint_{sid}_unchanged_body",b.group()==history[sid].group())
 ck(f"hint_{sid}_correct_binding",b["binding"]=="SavedRup20040_20103OriginalBindingsRemaining27" and idx==577+slots[i]==r["learned_index"]==int(a[2]) and int(a[3])==sid)
 ck(f"hint_{sid}_original_ordered_action",nums(a[4])==r["learned_clause"] and nums(a[5])==r["saved_hints"])
 ck(f"hint_{sid}_initial_only",all(1<=x<=19462 for x in r["saved_hints"]) and all(x["origin"]["kind"]=="core" for x in r["ordered_hint_clauses"]))
 row=m["remaining_initial_hint_cases"][i]
 ck(f"hint_{sid}_manifest_pin",row["saved_action"]==sid and row["fin27_slot"]==i and row["core64_slot"]==slots[i] and row["original_learned_index"]==idx and row["historical_case_sha256"]==sha(b.group().encode()) and row["body_unchanged"] is True)
proof_parts=[
 s.split("theorem original_hints_initial (j : Fin 64)",1)[1].split("theorem original_core_entails_all",1)[0],
 s.split("theorem original_core_entails_all (j : Fin 64)",1)[1].split("#print axioms",1)[0]]
mapping=[]
for name,private,part in zip(eps,["remaining_hints_initial","remaining_core_entails"],proof_parts,strict=True):
 branches=re.findall(r"^  · exact ([A-Za-z0-9_.]+) ⟨(\d+), by decide⟩$",part,re.M)
 ck("exhaustive64_branches:"+name,len(branches)==64 and part.count("refine Fin.cases ?_ ?_")==64 and "  revert j\n" in part and part.strip().endswith("exact Fin.elim0 j"))
 for target_slot,(theorem,raw_slot) in enumerate(branches):
  family_slot=int(raw_slot)
  if theorem=="SavedRup20040_20103OriginalCore37."+name:
   target=coreidx[family_slot];family="Core37"
  elif theorem==private:
   target=577+slots[family_slot];family="Remaining27"
  else:target=-1;family="INVALID"
  ck(name+f":original_index_{target_slot}",target==577+target_slot)
  if name==eps[0]:mapping.append({"saved_action":20040+target_slot,"original_learned_index":target,"core64_slot":target_slot,"family":family,"family_slot":family_slot})
 ck("37_reuses_and27_remaining:"+name,sum(x[0]=="SavedRup20040_20103OriginalCore37."+name for x in branches)==37 and sum(x[0]==private for x in branches)==27)
ck("manifest_full_partition",mapping==m["full64_partition"])
ck("only_one_remaining_semantic_composition",s.count("refine entails_of_local_unsat")==1 and s.count("SavedRup20040_20103OriginalBlock64.original_local_unsat_all")==1 and "SavedRup20040_20103OriginalBlock64.original_local_unsat_all (remainingSlot j)" in s)
ck("remaining_lemma_full_formula",cp("theorem original_local_unsat_all : ∀ j : Fin 64, CNF.Unsat ((savedHintIndices (⟨577 + j.val, block_index_lt j⟩ : Fin 11649)).map savedClause ++ negUnits (learnedClause (⟨577 + j.val, block_index_lt j⟩ : Fin 11649))) := by") in cp(b64))
ck("remaining_semantic_bridge", "exact savedClause_initial_entailed ⟨k, remaining_hints_initial j k hk⟩" in s and "(hints := (savedHintIndices (originalIndex (remainingSlot j))).map savedClause)" in s)
ck("existing_initial_clause_API",cp("theorem savedClause_initial_entailed (i : Fin 19462) : EntailsClause compactCore (savedClause i.val) := by") in cp(assembly))
ck("existing_composition_API",cp("theorem entails_of_local_unsat {base hints : CNF α} {c : CNF.Clause α} (hh : ∀ d ∈ hints, EntailsClause base d) (h : CNF.Unsat (hints ++ negUnits c)) : EntailsClause base c := by") in cp(composition))
ck("no_unsafe_escape",not re.search(r"\b(?:sorry|admit|native_decide|implemented_by|unsafe)\b|#eval|^\s*(?:axiom|constant)\b|skipKernelTC",s,re.M))
ck("manifest_does_not_claim_acceptance",m["status"]=="GENERATED_UNCOMPILED_REQUIRED_DEPENDENCY_ACCEPTANCES_NOT_SUPPLIED" and all(x["acceptance_receipt_supplied_to_generator"] is False for x in m["required_direct_dependencies"]) and m["required_pending_transitive_dependency"]["status"]=="SOURCE_ONLY_UNCOMPILED")
ck("no_circular_direct_import", "SavedRup20040_20103OriginalCore64" not in "\n".join(re.findall(r"^import (.+)$",c37+b64,re.M)))
fail=[x for x in checks if not x["pass"]]
report={"schema":"p196-r59-core64-v2-independent-source-review-v1","status":"PASS_SOURCE_ONLY_DEPENDENCY_ACCEPTANCE_AND_NATIVE_VERIFICATION_PENDING" if not fail else "SOURCE_REVIEW_FAILED","review_script_sha256":sha(Path(__file__).read_bytes()),"inputs":pins,"checks_total":len(checks),"checks_passed":len(checks)-len(fail),"failures":fail,"full64_partition":mapping,"remaining_slots":slots,"manual_API_review":{"coverage":"The37 imported cases and27 remaining cases are disjoint and exhaust all64 original slots. Both public proof chains select the matching original learned index.","definition_equality":"OriginalIndex is unchanged. Numeric Fin.cases branches reduce definitionally; proof irrelevance reconciles Fin bounds with Core37 and OriginalBlock64.","remaining_proof":"Only the27 complement cases check initial hints. Existing semantic composition applies to each complete ordered local formula from Block64 at remainingSlot j.","reuse":"Both public theorems reuse Core37 directly on37 cases. No repeated Core37 hint checks or semantic transport is introduced.","claims":"The historical namespace and two Fin64 statements are unchanged. There is no compactCore UNSAT or P196 verdict claim.","dependency_status":"Core37 and Block64 acceptance receipts were not supplied to this source review; Remaining27 original bindings remain an explicitly pending source dependency.","likely_Lean_blocker":None},"native_runs":0,"generator_runs":0,"dependency_rebuilds":0,"publications":0}
out=R/"reviews/core64_v2_independent_source_review.json"
out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"checks":len(checks),"failures":fail,"report":str(out),"report_sha256":sha(out.read_bytes()),"script_sha256":report["review_script_sha256"]},indent=2))
if fail:raise SystemExit(1)
