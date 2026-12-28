from pathlib import Path
import hashlib,json,shutil
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneOne36High37'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
r=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
assert r['stages'][0]['returncode']==1 and not (P/(m+'.olean')).exists()
f=P/'failed_attempt1';f.mkdir()
for q in list(P.iterdir()):
 if q.is_file() and q.name!='REPAIR_PRIVATE_CASE_UNFOLDING.py':shutil.copy2(q,f/q.name)
old='''    q≠2 → q≠7 → q≠11 → Rows12 u.val t r q a.val b.val c.val := by
  decide'''
new='''    q≠2 → q≠7 → q≠11 → Rows12 u.val t r q a.val b.val c.val := by
  unfold Rows12
  decide'''
before=(P/(m+'.lean')).read_text();audit=(P/(m+'Audit.lean')).read_bytes();builder=(P/'build_source.py').read_text()
assert before.count(old)==1 and builder.count(old)==1
after=before.replace(old,new);assert after.replace(new,old)==before
(P/(m+'.lean')).write_text(after);(P/'build_source.py').write_text(builder.replace(old,new))
assert (P/(m+'Audit.lean')).read_bytes()==audit
(P/'FINITE_CASE_CORRECTION.json').write_text(json.dumps({'schema':1,'reason':'Closed finite theorem needs the private Rows12 definition unfolded before Decidable synthesis.','before':old,'after':new,'whole_source_before':fp(before),'whole_source_after':fp(after),'full_inverse_exact':True,'public_header_unchanged':True,'public_proof_unchanged':True,'literal_audit_unchanged':fp(audit),'failed_compile_preserved':'failed_attempt1','failed_seconds':r['stages'][0]['seconds'],'failed_object':None},indent=2)+'\n')
for n in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/n).unlink()
print(json.dumps({'source':fp(after),'audit':fp(audit),'failed_seconds':r['stages'][0]['seconds']}))
