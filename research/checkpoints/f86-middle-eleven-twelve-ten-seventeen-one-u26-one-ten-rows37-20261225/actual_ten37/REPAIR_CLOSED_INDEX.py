from pathlib import Path
import hashlib,json,shutil
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneTenRows37'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
assert r['stages'][0]['returncode']==1 and not (P/(m+'.olean')).exists()
f=P/'failed_attempt2';f.mkdir()
for q in list(P.iterdir()):
 if q.is_file() and q.name!='REPAIR_CLOSED_INDEX.py':shutil.copy2(q,f/q.name)
old='''      rw [Nat.mod_eq_of_lt (bit_eight_small _ pb)] at he
      omega'''
new='''      rw [Nat.mod_eq_of_lt (bit_eight_small _ pb)] at he
      simpa only [Nat.reduceAdd,Nat.add_assoc] using he'''
s=(P/(m+'.lean')).read_text();b=(P/'PROOF_BODY.lean.txt').read_text();a=(P/(m+'Audit.lean')).read_bytes()
assert s.count(old)==1 and b.count(old)==1
n=s.replace(old,new);assert n.replace(new,old)==s
(P/(m+'.lean')).write_text(n);(P/'PROOF_BODY.lean.txt').write_text(b.replace(old,new))
(P/'CLOSED_INDEX_CORRECTION.json').write_text(json.dumps({'schema':1,'before':old,'after':new,'whole_source_before':fp(s),'whole_source_after':fp(n),'literal_audit_unchanged':fp(a),'public_header_unchanged':True,'full_inverse_exact':True,'failed_attempt':'failed_attempt2','failed_seconds':r['stages'][0]['seconds'],'reason':'Normalize the closed index37+1 to38 and addition association before using the exact growing-row emission. The failed omega call treated P(37+1) and P38 as separate atoms.'},indent=2)+'\n')
for x in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/x).unlink()
print(json.dumps({'source':fp(n),'audit':fp(a),'preserved_failure_seconds':r['stages'][0]['seconds']}))
