from pathlib import Path
import json,hashlib,shutil
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneZero35Transitions36'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
assert not (P/(m+'.olean')).exists()
hist=P/'failed_attempt1';hist.mkdir()
for f in P.iterdir():
 if f.is_file() and f.name!=Path(__file__).name:shutil.copy2(f,hist/f.name)
old='first | exact False.elim (h7 rfl) | exact False.elim (h11 rfl) | decide'
new='first | exact False.elim (h7 rfl) | exact False.elim (h11 rfl) | (unfold Rows6; decide)'
changes=[]
for name in [m+'.lean','build_source.py']:
 s=(P/name).read_text();assert s.count(old)==1;t=s.replace(old,new);assert t.replace(new,old)==s
 (P/name).write_text(t);changes.append({'file':name,'before':old,'after':new,'before_sha256':hashlib.sha256(s.encode()).hexdigest(),'after_sha256':hashlib.sha256(t.encode()).hexdigest(),'inverse_exact':True})
(P/'FINITE_DEFINITION_CORRECTION.json').write_text(json.dumps({'schema':1,'failure':r,'changes':changes,'public_type_unchanged':True,'public_proof_unchanged':True,'literal_audit_unchanged':True,'qualification':'Explicitly unfold the private six-row proposition before deciding the closed cases; no row or hypothesis changed.','successful_stages_repeated':0},indent=2)+'\n')
for name in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/name).unlink()
print(json.dumps({'one_private_proof_edit':True}))
