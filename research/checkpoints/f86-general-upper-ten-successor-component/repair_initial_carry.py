from pathlib import Path
import json,shutil
r=Path(__file__).resolve().parent;h=r/'history/attempt1';h.mkdir(parents=True,exist_ok=False)
paths=['UpperTenSuccessor.lean','UpperTenSuccessorAudit.lean','GENERIC_PROOF.lean.txt','ACTUAL_PROOF.lean.txt','prepare_source.py','verify_three_stages.py','LITERAL_TYPE_EXPANSION.json','PUBLIC_INTERFACES.json','PARENT_CONCLUSION_PRESERVATION.json','LEAN_VERIFICATION.json','compile.log','seal_packet.py']
for n in paths:shutil.copyfile(r/n,h/n)
before='''    have aOne : carry A 1 = 0 := by
      have he := row_low A 0
      rw [aZero] at he
      omega'''
after='''    have aOne : carry A 1 = 0 := by
      have he : carry A 1 = (A 0 + carry A 0) / 10 := row_low A 0
      rw [aZero,Nat.add_zero] at he
      omega'''
for n in ['GENERIC_PROOF.lean.txt','UpperTenSuccessor.lean']:
 s=(r/n).read_text();assert s.count(before)==1;s=s.replace(before,after);(r/n).write_text(s)
assert (r/'UpperTenSuccessor.lean').read_text().replace(after,before)==(h/'UpperTenSuccessor.lean').read_text()
(r/'INITIAL_CARRY_NORMALIZATION_CORRECTION.json').write_text(json.dumps({'schema':1,'before':before,'after':after,'whole_inverse_exact':True,'actual_failure':'history/attempt1/LEAN_VERIFICATION.json','diagnostic':'history/attempt1/compile.log','public_type_changed':False,'expanded_audit_changed':False,'reason':'Normalize carry A (0+1) and A0+0 explicitly before the quotient arithmetic; no premise or conclusion change.'},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log']:(r/n).unlink()
print(json.dumps({'preserved_files':len(paths),'source_bytes':(r/'UpperTenSuccessor.lean').stat().st_size}))
