from pathlib import Path
import json,hashlib,shutil
r=Path(__file__).resolve().parent
h=r/'history/attempt1';h.mkdir(parents=True,exist_ok=False)
paths=['SixteenNineMatchedExitRestriction.lean','SixteenNineMatchedExitRestrictionAudit.lean','SOURCE_PREFIX.lean.txt','FUTURE_PROOFS.lean.txt','FINAL_PROOF.lean.txt','END.lean.txt','ASSEMBLY_RECIPE.json','LITERAL_TYPE_EXPANSION.json','verify_three_stages.py','prepare_audit.py','prepare_execution.py','LEAN_VERIFICATION.json','compile.log']
for n in paths:shutil.copyfile(r/n,h/n)
s=(r/'FINAL_PROOF.lean.txt').read_text()
before='''    have backP2 : carry P (W - (i + 2)) = 0 := by
      have he := row_high P W (i + 1) hP (by omega)
      have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      rw [pNext9,backP] at he
      omega'''
after='''    have backP2 : carry P (W - (i + 2)) = 0 := by
      have he : carry P (W - (i + 1)) =
          (P (i + 1) + carry P (W - (i + 2))) / 10 :=
        row_high P W (i + 1) hP (by omega)
      have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
      rw [pNext9,backP] at he
      omega'''
assert s.count(before)==1
s=s.replace(before,after)
(r/'FINAL_PROOF.lean.txt').write_text(s)
parts=json.loads((r/'ASSEMBLY_RECIPE.json').read_text())['parts']
source='\n\n'.join((r/p).read_text().rstrip()for p in parts)+'\n'
(r/'SixteenNineMatchedExitRestriction.lean').write_text(source)
assert source.replace(after,before)==(h/'SixteenNineMatchedExitRestriction.lean').read_text()
record={'schema':1,'actual_failure':'history/attempt1/LEAN_VERIFICATION.json','diagnostic':'history/attempt1/compile.log','operation':{'before':before,'after':after},'whole_inverse_exact':True,'source_type_changed':False,'audit_changed':False,'reason':'Explicit row_high proposition normalizes the reflected successor index to i + 2 before omega; no mathematical premise or conclusion change.'}
(r/'INDEX_NORMALIZATION_CORRECTION.json').write_text(json.dumps(record,indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log']:(r/n).unlink()
print(json.dumps({'preserved_files':len(paths),'source_bytes':len(source.encode())}))
