#!/usr/bin/env python3
"""Preserve a prospective two-site proof-body repair; no native invocation."""
from pathlib import Path
import difflib,hashlib,json,re
ROOT=Path("/workspace/scratch/ee28969dc423");OUT=Path(__file__).resolve().parent
ORIGINAL=ROOT/"evidence/future5_preparation/sources/P196/NeutralNineCap/EightBulkForcedPrefixInletMismatch.lean.txt"
REVIEW=ROOT/"evidence/future5_preparation/reviews/forced_prefix_inlet_review.json"
def pin(p):
 b=p.read_bytes();return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def save(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
old=ORIGINAL.read_text();review=json.loads(REVIEW.read_text())
assert pin(REVIEW)["sha256"]=="87f752691ff5149e2473a415fe69db487c2993227e6fc05fc907a6c6a3648f6f"
assert pin(ORIGINAL)["sha256"]==review["source"]["sha256"]
assert old.count("  by_contra hnone\n")==1 and old.count("    by_contra hne\n")==1
new=old.replace("  by_contra hnone\n","  apply Classical.byContradiction\n  intro hnone\n").replace("    by_contra hne\n","    apply Classical.byContradiction\n    intro hne\n")
headers=lambda s:re.findall(r"(?m)^theorem[\s\S]*?:=\s*by",s)
assert headers(old)==headers(new) and len(headers(new))==3
for pattern in [r"(?m)^import .*",r"(?m)^#print axioms .*"]:
 assert re.findall(pattern,old)==re.findall(pattern,new)
assert not re.search(r"\bby_contra\b",new)
history=OUT/"history";oldcopy=history/("original-"+pin(ORIGINAL)["sha256"][:12]+".lean.txt")
save(oldcopy,ORIGINAL.read_bytes());save(history/"original-review-87f752691ff5.json",REVIEW.read_bytes())
target=OUT/"P196/NeutralNineCap/EightBulkForcedPrefixInletMismatch.lean";save(target,new.encode())
patch="".join(difflib.unified_diff(old.splitlines(keepends=True),new.splitlines(keepends=True),fromfile="original/"+target.name,tofile="repaired/"+target.name))
save(OUT/"source_repair.patch",patch.encode())
audits=[]
for p in sorted((ROOT/"evidence/future5_preparation/audits/EightBulkForcedPrefixInletMismatch").glob("*.lean.txt")):
 q=history/"imported-audits"/p.name;save(q,p.read_bytes());audits.append({"original":pin(p),"preserved":pin(q)})
assert len(audits)==3
scan=json.loads((OUT/"closure_tactic_audit.json").read_text())
assert scan["project_dependency_count"]==scan["forced_consumer_reachable_project_count"]==113 and not scan["project_by_contra_occurrences"]
assert len(scan["project_registration_candidates"])==15
assert all(any(": term =>" in line and line.lstrip().startswith("macro ") for line in x["context"]) for x in scan["project_registration_candidates"])
manifest={
 "schema":"p196-forced3-prospective-tactic-repair-v1","status":"SOURCE_ONLY_REPAIR_PENDING_INDEPENDENT_REVIEW_AND_NATIVE_GATE",
 "original_source":pin(ORIGINAL),"preserved_original":pin(oldcopy),"original_source_review":pin(REVIEW),
 "preserved_original_review":pin(history/"original-review-87f752691ff5.json"),"repaired_source":pin(target),"patch":pin(OUT/"source_repair.patch"),
 "changed_sites":2,"changed_theorem":"NeutralNineCap.EightBulkForcedPrefixInletMismatch.periodic_prefix_walk_lap_inlet_mismatch",
 "unchanged_theorem_headers":3,"unchanged_printed_axiom_requests":3,"imports_unchanged":True,"all_hypotheses_unchanged":True,"all_other_source_bytes_unchanged":True,
 "imported_audits_unchanged":audits,"closure_audit":pin(OUT/"closure_tactic_audit.json"),"runtime_source_inventory":pin(OUT/"runtime_source_inventory.json"),
 "runtime_inventory_serialization_note":"The closure audit's runtime_source_inventory_sha256 hashes compact canonical JSON; this manifest separately pins the formatted inventory file bytes.",
 "source_findings":{"exact_project_dependencies_scanned":113,"project_by_contra_occurrences":0,"project_registered_macros_reviewed":15,"project_macro_categories":"All15 are named term macros expanding existing private theorem names; none registers a tactic.","runtime_sources_scanned":scan["runtime_source_file_count"],"runtime_occurrences_classification":"Decidable.by_contra is a theorem name; the other by_contra references are an internal grind name and documentation. No user-facing by_contra parser/macro/elaborator registration was found.","replacement_lemma":scan["replacement_lemma_declaration"],"replacement_lemma_source":scan["replacement_lemma_source"]},
 "rationale":"At each original goal p, apply Classical.byContradiction uses the existing theorem (not p -> False) -> p; intro then restores the same named negative hypothesis. Outer hnone remains the negation of the existing existential; inner hne remains the negation of the same equality. No statement, witness, source-row identity, width, period or inlet hypothesis changes.",
 "original_forced3_has_recorded_compile_failure":False,"original_forced3_actual_compile_attempted":False,"repaired_forced3_actual_compile_attempted":False,
 "accepted_dependency":{"commit":"41e3e67fadd0669251b840f6ae17c0d42856887f","source_sha256":"a364df36d5624385ee542891e31d23abcf78b92676ac9005672fded40c7ca72d","object_sha256":"d14fddbb7ae49d35f03bdd6eafc824e8d56649a69f78b4f842ea0085491c1d5c","full_acceptance_sha256":"cad0342ac12a6798a48d74f6f826e0d7d80d0c54cdf23464668adba60a7f411d"},
 "native_processes_launched":0,"graph_queries":0,"accepted_proofs_rebuilt":0,"accepted_proofs_replayed":0,"new_proof_credit":0,"p196_status":"UNRESOLVED"}
save(OUT/"repair_manifest.json",(json.dumps(manifest,indent=2,sort_keys=True)+"\n").encode())
print(json.dumps({"status":manifest["status"],"original":pin(ORIGINAL),"repaired":pin(target),"patch":pin(OUT/"source_repair.patch"),"manifest":pin(OUT/"repair_manifest.json"),"unchanged_headers":3,"unchanged_audits":3,"native_processes":0}))
