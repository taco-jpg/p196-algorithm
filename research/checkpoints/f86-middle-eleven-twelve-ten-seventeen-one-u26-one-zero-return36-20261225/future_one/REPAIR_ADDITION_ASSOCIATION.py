from pathlib import Path
import json,hashlib,shutil
P=Path(__file__).resolve().parent;m='OneZeroLowFutureExclusions'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
assert not (P/(m+'.olean')).exists()
h=P/'failed_attempt1';h.mkdir()
for f in P.iterdir():
 if f.is_file() and f.name!=Path(__file__).name:shutil.copy2(f,h/f.name)
old='simpa only [C,Nat.reduceAdd,Nat.reduceMod,Nat.add_assoc] using he'
new='simpa only [C,←Nat.add_assoc,Nat.reduceAdd,Nat.reduceMod] using he'
changes=[]
for name in [m+'.lean','build_source.py']:
 s=(P/name).read_text();assert s.count(old)==1;t=s.replace(old,new)
 assert t.replace(new,old)==s;(P/name).write_text(t)
 changes.append({'file':name,'before':old,'after':new,'before_sha256':hashlib.sha256(s.encode()).hexdigest(),'after_sha256':hashlib.sha256(t.encode()).hexdigest(),'inverse_exact':True})
(P/'PROOF_NORMALIZATION_DELTA.json').write_text(json.dumps({'schema':1,'failure':r,'changes':changes,'public_type_unchanged':True,'literal_audit_unchanged':True,'qualification':'Explicitly normalize 1+(1+b) to (1+1)+b. No hypothesis or result changed.'},indent=2)+'\n')
for name in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/name).unlink()
print(json.dumps({'exact_one_proof_normalization':True}))
