from pathlib import Path
import ast,copy,hashlib,json,os,re
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase17_pair_profile'
B=R/'runtime_pending/actual_continuation/phase17_pair_profile_decidable_repair'
A=R/'semantic_pending/phase17_pair_profile_decidable_repair/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'preparation exists; reconcile'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='8f31fa45ae3cff3804a7ba4151d1c6b0e13c1d9c'
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection'),('INVERSE.json','inverse'),('DIAGNOSIS.json','diagnosis')]:assert pin((A/f).read_bytes())==h[k]
for name,x in read(A/'INDEX.json')['files'].items():assert pin((A/name).read_bytes())==x
cmp=read(A/'COMPARISON.json');assert cmp['passed']==819 and cmp['failed']==0
cfg0=read(P/'CONFIG.json');pr0=read(P/'PROJECTION.json');imp=read(P/'IMPORTS.json');oldapi=read(P/'AUTHOR_COMPLETE_API.json')
api=read(A/'COMPLETE_API.json');assert api['counts']==oldapi['counts']=={'own':7,'called':115,'whole_sources':10,'prints':4}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 t=texts[x['module']]['source_text'];s=x['span'];assert t[s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 assert t.encode()[s['byte_start']:s['byte_end']]==x['full'].encode()
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
before={x['qualified_name']:x for x in oldapi['own']};after={x['qualified_name']:x for x in api['own']}
assert before.keys()==after.keys() and all(before[k]['type']==after[k]['type'] for k in before)
assert all(before[k]['full']==after[k]['full'] for k in before if not k.endswith('.phase17_pair_gate'))
assert oldapi['called']==api['called'] and oldapi['prints']==api['prints']
prior=read(P/'local_phase17_pair_profile_attempt01/RESULT.json');auth=read(P/'AUTHENTICATION.json')
assert [x['status'] for x in prior['results']]==['FAILURE','BLOCKED_NOT_INVOKED'] and auth['accepted_count']==auth['fail_checks']==0
assert not (P/'local_phase17_pair_profile_attempt01/source_1').exists()
ns=read(A/'NATIVE_PROJECTION.json');assert ns['scope']=={'subjects':2,'pending_imports':0,'accepted_originals':26,'modules':28,'audits':4}
assert ns['accepted_rows']==imp['installed'] and ns['complete_import_map']==pr0['complete_import_map'] and ns['prints']==pr0['prints'] and ns['limits']==pr0['limits']
assert len(imp['installed'])==26
for row in imp['installed']:
 p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
subjects=ns['subjects'];assert [x['source']['git_blob'] for x in subjects]==['0ddc6f3a689098bfdf8b7f9d295ca053375cee1c','e3fe44c855ffeddfac82795993d8189b5921db80']
for i,x in enumerate(subjects):
 raw=Path(x['path']).read_bytes();assert pin(raw)==x['source']==texts[x['module']]['pin']
 assert re.findall(r'^import (\S+)',raw.decode(),re.M)==pr0['complete_import_map'][x['module']]
 for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/folder/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
assert subjects[1]['source']==cfg0['sources'][1]['pin']
inv=read(A/'INVERSE.json');old=inv['complete_baseline'];new=inv['complete_current'];e=inv['region']
assert pin(old.encode())==inv['baseline']==cfg0['sources'][0]['pin'] and pin(new.encode())==inv['current']==subjects[0]['source']
assert old.count(e['before'])==new.count(e['after'])==1 and old.replace(e['before'],e['after'])==new and new.replace(e['after'],e['before'])==old
assert inv['statement_changes'] is False and h['history']['original_native_result']==prior['results'][0]['result_pin']
cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase17-pair-profile-decidable-repair-v1'
cfg['authorization']={'text':'Standing Root authorization releases the exact observed Decidable proof repair after the complete819 author source/interface checks, followed by the unchanged blocked Actual first invocation. All26 originals and all public statements, imports, selectors and limits remain unchanged.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'source_inverse':h['inverse'],'prior_original_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_original_global_result':pin((P/'local_phase17_pair_profile_attempt01/RESULT.json').read_bytes()),'scope':cfg['scope']}
for i,x in enumerate(subjects):cfg['sources'][i].update(source_file=x['path'],pin=x['source'],prior_status='CHANGED_PROOF_FIRST_INVOCATION_PENDING' if i==0 else 'UNCHANGED_BLOCKED_NOT_INVOKED')
pr=copy.deepcopy(pr0);pr.update(schema='p196-phase17-pair-profile-decidable-repair-current-v1',subjects=subjects,status=ns['status'])
oldrunner=(P/'run_local_phase17_pair_profile_once.py').read_text();runner=oldrunner
ed=[('actual_continuation/phase17_pair_profile"','actual_continuation/phase17_pair_profile_decidable_repair"'),('local_phase17_pair_profile_attempt01','local_phase17_pair_profile_decidable_repair_attempt01'),('p196-local-phase17-pair-profile-','p196-local-phase17-pair-profile-decidable-repair-'),('UNCHANGED_SOURCE_FIRST_INVOCATION_PENDING','CHANGED_ALGEBRA_THEN_FIRST_ACTUAL_INVOCATIONS_PENDING')]
for a,b in ed:assert a in runner;runner=runner.replace(a,b)
back=runner
for a,b in reversed(ed):back=back.replace(b,a)
assert back==oldrunner;ast.parse(runner)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr)
for f in ['IMPORTS.json','AGENTS_CURRENT.md']:write(B/f,(P/f).read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json','INVERSE.json','DIAGNOSIS.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('PRIOR_'+f),(P/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':pin((P/'PROJECTION.json').read_bytes()),'after':pin((B/'PROJECTION.json').read_bytes()),'fields':[{'field':k,'before':pr0[k],'after':pr[k]} for k in pr0 if pr0[k]!=pr[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(oldrunner.encode()),'after':pin(runner.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase17_pair_profile_decidable_repair_once.py',runner.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(runner.encode()),'scope':cfg['scope']}))
