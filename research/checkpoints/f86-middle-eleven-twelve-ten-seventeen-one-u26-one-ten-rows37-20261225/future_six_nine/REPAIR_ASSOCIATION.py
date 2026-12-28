from pathlib import Path
import hashlib,json,shutil
P=Path(__file__).resolve().parent;m='OneSixNineFutureExclusion'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
assert r['stages'][0]['returncode']==1 and not (P/(m+'.olean')).exists()
f=P/'failed_attempt1';f.mkdir()
for q in list(P.iterdir()):
 if q.is_file() and q.name!='REPAIR_ASSOCIATION.py':shutil.copy2(q,f/q.name)
old='have bh2 : carry B ((L+1)-(i+2))=0 := fourteen_small _ _ b2 c2 small'
new='have bh2 : carry B ((L+1)-(i+2))=0 := fourteen_small _ _ b2 c2 (by simpa only [Nat.add_assoc] using small)'
s=(P/(m+'.lean')).read_text();b=(P/'build_source.py').read_text();a=(P/(m+'Audit.lean')).read_bytes()
assert s.count(old)==1 and b.count(old)==1
n=s.replace(old,new);assert n.replace(new,old)==s
(P/(m+'.lean')).write_text(n);(P/'build_source.py').write_text(b.replace(old,new))
(P/'ASSOCIATION_CORRECTION.json').write_text(json.dumps({'schema':1,'before':old,'after':new,'whole_source_before':fp(s),'whole_source_after':fp(n),'literal_audit_unchanged':fp(a),'public_header_unchanged':True,'full_inverse_exact':True,'failed_attempt':'failed_attempt1','failed_seconds':r['stages'][0]['seconds'],'reason':'Normalize associativity in the already derived small-D scalar argument before applying the closed-case theorem.'},indent=2)+'\n')
for x in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/x).unlink()
print(json.dumps({'source':fp(n),'audit':fp(a),'preserved_failure_seconds':r['stages'][0]['seconds']}))
