from pathlib import Path
import shutil,json,hashlib
P=Path(__file__).resolve().parent;D=P/'failed_attempt1';D.mkdir(exist_ok=False)
for n in ['SeventeenOneU26OneFourFutureTails30.lean','SeventeenOneU26OneFourFutureTails30Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json']:shutil.copy2(P/n,D/n)
s=(P/'SeventeenOneU26OneFourFutureTails30.lean').read_text()
a='''    ¬good 18 16 18 a.val b.val c.val ∧ ¬good 9 13 18 a.val b.val c.val := by decide'''
b='''    ¬good 18 16 18 a.val b.val c.val ∧ ¬good 9 13 18 a.val b.val c.val := by
  unfold good
  decide'''
assert s.count(a)==1;t=s.replace(a,b);assert t.replace(b,a)==s
(P/'SeventeenOneU26OneFourFutureTails30.lean').write_text(t)
(P/'SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'operation':{'before':a,'after':b},'failed_compile_seconds':1.0230285420002474,'cause':'Finite decidability did not unfold the private good predicate automatically; the exact conjunction is now explicitly unfolded before decide.','source_before_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_after_sha256':hashlib.sha256(t.encode()).hexdigest(),'all_declaration_types_and_literal_audit_unchanged':True,'native_successful_stage_repetitions':0},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
print('Preserved initial finite-predicate elaboration failure; exact unfold only.')
