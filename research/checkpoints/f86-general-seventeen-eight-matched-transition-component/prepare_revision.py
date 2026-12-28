from pathlib import Path
import shutil,json
r=Path(__file__).resolve().parent;h=r/'history/attempt1';h.mkdir(parents=True,exist_ok=False)
paths=['SeventeenEightMatchedTransition.lean','SeventeenEightMatchedTransitionAudit.lean','SOURCE_PREFIX.lean.txt','SCALARS.lean.txt','FUTURE_PROOF.lean.txt','FINAL_PROOF.lean.txt','END.lean.txt','ASSEMBLY_RECIPE.json','LITERAL_TYPE_EXPANSION.json','prepare_execution.py','prepare_audit.py','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log']
for n in paths:shutil.copyfile(r/n,h/n)
before='''  have psmall : p < 10 := by
    by_cases h : p < 10
    · exact h
    · omega'''
after='''  have psmall : p < 10 := by
    by_cases h : p < 10
    · exact h
    · have div : p / 10 = 1 := by omega
      have balance := Nat.mod_add_div p 10
      rw [div] at balance
      omega'''
s=(r/'SCALARS.lean.txt').read_text();assert s.count(before)==1;(r/'SCALARS.lean.txt').write_text(s.replace(before,after))
(r/'QUOTIENT_NORMALIZATION_CORRECTION.json').write_text(json.dumps({'schema':1,'before':before,'after':after,'actual_failure':'history/attempt1/LEAN_VERIFICATION.json','diagnostic':'history/attempt1/compile.log','original_public_types_changed':False,'additional_source_result':'A new public wrapper separately appends the Qnext14 exclusion; earlier two public types are preserved.'},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log']:(r/n).unlink()
print(len(paths))
