from pathlib import Path
import json,hashlib,re,shutil
P=Path(__file__).resolve().parent;m='MatchedNineZeroTwoStep'
r=json.loads((P/'LEAN_VERIFICATION.json').read_text())
assert r['status']=='FAILED' and len(r['stages'])==1 and r['stages'][0]['returncode']==1
assert not (P/(m+'.olean')).exists()
assert "unused variable `hRh`" in (P/'compile.log').read_text()
hist=P/'failed_attempt1';hist.mkdir()
for f in P.iterdir():
 if f.is_file() and f.name!=Path(__file__).name:shutil.copy2(f,hist/f.name)
delta=[]
for name in [m+'.lean',m+'Audit.lean','PUBLIC_TYPES.json','build_source.py']:
 old=(P/name).read_text();new=re.sub(r'\bhRh\b','_hRh',old)
 assert old!=new and re.sub(r'\b_hRh\b','hRh',new)==old
 if name==m+'.lean':
  a=old.index(' := by\n',old.index('theorem matched_nine_zero_return_or_exit'))
  b=new.index(' := by\n',new.index('theorem matched_nine_zero_return_or_exit'))
  assert old[a:]==new[b:]
 (P/name).write_text(new)
 delta.append({'file':name,'before_sha256':hashlib.sha256(old.encode()).hexdigest(),'after_sha256':hashlib.sha256(new.encode()).hexdigest(),'old_identifier':'hRh','new_identifier':'_hRh','count':len(re.findall(r'\bhRh\b',old)),'inverse_exact':True})
name='verify_three_stages.py';old=(P/name).read_text()
assert old.count('len(groups)==6')==1
new=old.replace('len(groups)==6','len(groups)==2')
(P/name).write_text(new)
delta.append({'file':name,'before':'len(groups)==6','after':'len(groups)==2','before_sha256':hashlib.sha256(old.encode()).hexdigest(),'after_sha256':hashlib.sha256(new.encode()).hexdigest(),'inverse_exact':True,'qualification':'Static correction of an inherited three-theorem count. The failed compilation stopped before this finalization guard, so no failed six-count result is claimed.'})
(P/'SOURCE_AND_WRAPPER_CORRECTION.json').write_text(json.dumps({'schema':1,'status':'EXACT_ALPHA_BINDER_REPAIR_AND_UNREACHED_REPORT_COUNT','failure':r,'changes':delta,'proof_body_unchanged':True,'mathematical_proposition_unchanged':True,'hypotheses_removed_or_added':0,'successful_stages_repeated':0,'strict_warning_option_retained':True},indent=2)+'\n')
for name in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:(P/name).unlink()
print(json.dumps({'source_alpha_repair':True,'proof_unchanged':True,'unreached_count_correction':True}))
