#!/usr/bin/env python3
"""Format two exact saved RUP actions as literal inputs to the existing Std checker."""
import pathlib,hashlib,json
ROOT=pathlib.Path(__file__).resolve().parent
PINS={"saved_samples.json":"36cc8878130f6c292584ea9ea5683ec97ab1b0e89deeb3311cd686490ba13137"}
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
    path=ROOT/"saved_samples.json";raw=path.read_bytes()
    if sha(raw)!=PINS[path.name]:raise ValueError("saved input pin mismatch")
    doc=json.loads(raw);out=ROOT.parent/"local_lean/P196/FoldedDFAMonitor/Native22Refutation"
    records=[]
    for row in doc["samples"]:
        sid=row["saved_id"];variables=row["dense_to_saved_variable"];n=len(variables)+1
        if variables!=sorted(set(variables))or any(v<=0 for v in variables):raise ValueError("variable map")
        vm={v:i+1 for i,v in enumerate(variables)}
        hints=row["unique_hint_clauses"]
        ids=[x["id"]for x in hints]
        if len(ids)!=len(set(ids)):raise ValueError("duplicate hint record")
        positions={c:i+1 for i,c in enumerate(ids)}
        hs=[positions[h]for h in row["saved_hints"]]
        local=[x["clause"]for x in hints]+[[-l]for l in row["learned_clause"]]
        for c in local:
            if len({abs(x)for x in c})!=len(c):raise ValueError("nonunique clause variable")
        lines=["import P196.FoldedDFAMonitor.Native22Refutation.LiteralClause","",
          "namespace Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep"+str(sid),
          "open Std.Sat","open Std.Tactic.BVDecide.LRAT.Internal",
          "open Agent104.DFASafety.Native22Refutation.RupComposition",
          "set_option Elab.async false","set_option maxRecDepth 1000000","set_option maxHeartbeats 0","",
          "/- Exact saved action "+str(sid)+". Input pins and dense variable map are in saved_samples.json.",
          "   No new solver, proof search, trajectory, or new checker. -/"]
        for i,v in enumerate(variables):
            lines.append(f"private def p{i:03d} : PosFin {n} := ⟨{i+1}, by decide⟩")
        lines.append("")
        for i,c in enumerate(local):
            literals=", ".join(f"(p{vm[abs(l)]-1:03d}, {'true'if l>0 else'false'})"for l in c)
            lines.append(f"private def c{i:03d} : DefaultClause {n} :=")
            lines.append(f"  literalClause [{literals}] (by decide +kernel)")
        lines+=["",f"def clauses : List (DefaultClause {n}) :=",
          "  ["+", ".join(f"c{i:03d}"for i in range(len(local)))+"]",
          "def hints : Array Nat := #["+", ".join(map(str,hs))+"]","",
          '#eval do IO.println "literal input elaborated"; (← IO.getStdout).flush',"",
          "theorem local_rup_check :",
          "    (DefaultFormula.performRupAdd (literalFormula clauses)",
          "      DefaultClause.empty hints).2 = true := by",
          "  decide +kernel","",
          '#eval do IO.println "saved RUP check proved"; (← IO.getStdout).flush',"",
          "theorem local_unsat : CNF.Unsat (clauses.map DefaultClause.clause) :=",
          "  literal_rup_unsat clauses hints local_rup_check",""]
        def balanced(lo,hi):
            if hi-lo==1:return str(variables[lo]-1)
            mid=(lo+hi)//2
            return f"(if v.val < {mid+1} then {balanced(lo,mid)} else {balanced(mid,hi)})"
        def natclause(c):return "["+", ".join(f"({abs(l)-1}, {'true' if l>0 else 'false'})" for l in c)+"]"
        lines += [f"def toSaved (v : PosFin {n}) : Nat := {balanced(0,len(variables))}",
          "def savedHints : CNF Nat := ["+", ".join(natclause(x["clause"])for x in hints)+"]",
          "def savedLearned : CNF.Clause Nat := "+natclause(row["learned_clause"]),"",
          "theorem renamed_local_formula :",
          "    CNF.relabel toSaved (clauses.map DefaultClause.clause) =",
          "      savedHints ++ negUnits savedLearned := by",
          "  decide +kernel","",
          '#eval do IO.println "saved clause binding proved"; (← IO.getStdout).flush',"",
          "theorem saved_local_unsat : CNF.Unsat (savedHints ++ negUnits savedLearned) := by",
          "  rw [← renamed_local_formula]",
          "  exact CNF.unsat_relabel toSaved local_unsat","",
          "theorem saved_clause_entailment :",
          "    ∀ a, CNF.Sat a savedHints → CNF.Clause.eval a savedLearned = true :=",
          "  clause_of_unsat_negUnits savedHints savedLearned saved_local_unsat","",
          "#print axioms local_rup_check","#print axioms local_unsat",
          "#print axioms renamed_local_formula","#print axioms saved_local_unsat",
          "#print axioms saved_clause_entailment","",
          "end Agent104.DFASafety.Native22Refutation.RupComposition.SavedStep"+str(sid),""]
        source="\n".join(lines).encode();target=out/f"SavedRupControl{sid}.lean"
        if target.exists()and target.read_bytes()!=source:
            prior=ROOT/"uncompiled_v1";prior.mkdir(exist_ok=True);oldpath=prior/target.name
            if oldpath.exists()and oldpath.read_bytes()!=target.read_bytes():raise ValueError("history collision")
            oldpath.write_bytes(target.read_bytes())
        target.write_bytes(source)
        records.append({"id":sid,"source_path":str(target),"source_sha256":sha(source),"source_bytes":len(source),
          "hint_clauses":len(hints),"negated_units":len(row["learned_clause"]),"variables":len(variables),"hints":len(hs),
          "status":"UNCOMPILED","scope":"Saved local implication only; no global refutation."})
    receipt={"schema":"p196-saved-rup-local-control-generation-v1","generator_sha256":sha(pathlib.Path(__file__).read_bytes()),
      "input_sha256":sha(raw),"core_sha256":doc["core_sha256"],"trace_sha256":doc["trace_sha256"],"outputs":records}
    (ROOT/"generation_v2.json").write_text(json.dumps(receipt,indent=2)+"\n");print(json.dumps(receipt))
if __name__=="__main__":main()
