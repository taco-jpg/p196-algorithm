from pathlib import Path
import shutil,json,hashlib
P=Path(__file__).resolve().parent;D=P/'failed_attempt1';D.mkdir(exist_ok=False)
for n in ['SeventeenOneU26OneEleven28TwentyRows29.lean','SeventeenOneU26OneEleven28TwentyRows29Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json']:shutil.copy2(P/n,D/n)
s=(P/'SeventeenOneU26OneEleven28TwentyRows29.lean').read_text();a='  exact ⟨h.1,h.2.1⟩';b='  exact ⟨h.1.1,h.1.2.1⟩';assert s.count(a)==1;t=s.replace(a,b)
(P/'SeventeenOneU26OneEleven28TwentyRows29.lean').write_text(t)
(P/'SOURCE_REPAIR_DELTA.json').write_text(json.dumps({'schema':1,'operation':{'before':a,'after':b},'failed_compile_seconds':10.606233581002016,'cause':'The pair membership simplifier retained the first-row conjunction as h.1; the exact nested projections now select its T28/R28 equalities.','source_before_sha256':hashlib.sha256(s.encode()).hexdigest(),'source_after_sha256':hashlib.sha256(t.encode()).hexdigest(),'all_declaration_types_and_literal_audit_unchanged':True,'native_successful_stage_repetitions':0},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
print('Preserved failed nested projection; exact proof-only correction.')
