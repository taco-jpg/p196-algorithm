from pathlib import Path
import ast,copy,hashlib,json,os,re
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/phase5_six_eight_fourth_repair2'
B=R/'runtime_pending/actual_continuation/phase5_six_eight_fourth_repair3'
A=R/'frontier_pending/phase5_six_eight_fourth_repair3/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'preparation exists; reconcile'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='69e79b765ac5a3217339b5e7e77fdc0a24dd29dc'
for f,k in [('INDEX.json','index'),('API.json','api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope'),('INVERSE.json','whole_inverse'),('SOURCE_INDEX.json','source_index')]:assert pin((A/f).read_bytes())==h[k]
for x in read(A/'INDEX.json')['files']:assert pin((A/x['path']).read_bytes())==x['pin']
cmp=read(A/'COMPARISON.json');assert cmp['pass']==262 and cmp['fail']==0
api=read(A/'API.json');assert api['counts']=={'own':17,'called':14,'whole_sources':10,'prints':12}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_SCOPE.json');cfg0=read(P/'CONFIG.json');pr0=read(P/'PROJECTION.json');imp=read(P/'IMPORTS.json');auth=read(P/'AUTHENTICATION.json');prior=read(P/'local_phase5_six_eight_fourth_repair2_attempt01/RESULT.json')
assert ns['subject_count']==2 and ns['print_count']==12 and ns['prior_failure_history'][-1]['result']==prior['results'][0]['result_pin']
assert auth['fail_checks']==0 and auth['accepted_count']==0 and [x['status'] for x in prior['results']]==['FAILURE','BLOCKED_NOT_INVOKED']
assert not (P/'local_phase5_six_eight_fourth_repair2_attempt01/source_1').exists()
assert cfg0['scope']=={'subjects':2,'original_imports':80,'total_modules':82,'prints':12,'old_source_compiles':0,'original_endpoint_requests':0}
assert len(imp['installed'])==len({x['module'] for x in imp['installed']})==80
for row in imp['installed']:
 p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
subjects=ns['subjects'];assert len(subjects)==2 and [x['pin']['git_blob'] for x in subjects]==['c9769818816a129f3a4735bcb6a32296b822686d','9d2f6440e8ac29a22e636735dcaf1e6932278234']
assert ns['order']==[x['module'] for x in cfg0['sources']]==pr0['dependency_order'][-2:]
for i,x in enumerate(subjects):
 raw=Path(x['source_path']).read_bytes();assert pin(raw)==x['pin']==texts[x['module']]['pin']
 assert re.findall(r'^import (\S+)',raw.decode(),re.M)==pr0['complete_import_map'][x['module']]
 assert [t['selector'] for t in x['prints']]==cfg0['sources'][i]['prints']
 assert x['process_limits']=={'wall_seconds':1200,'rss_bytes':6442450944}
 for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
assert subjects[1]['pin']==cfg0['sources'][1]['pin'] and h['preservation']['unchanged_actual9d2'] is True
inv=read(A/'INVERSE.json');before=inv['whole_before_text'];after=inv['whole_after_text']
assert pin(before.encode())==inv['before']==cfg0['sources'][0]['pin'] and pin(after.encode())==inv['after']==subjects[0]['pin']
assert len(inv['regions'])==1 and inv['regions'][0]['name']=='W20ScalarT240.Terminal5SixEightFourth.eight_gate'
fwd=before
for e in inv['regions']:
 assert pin(e['before_full'].encode())==e['before_full_pin'] and pin(e['after_full'].encode())==e['after_full_pin']
 assert fwd.count(e['before_full'])==1;fwd=fwd.replace(e['before_full'],e['after_full'])
back=after
for e in reversed(inv['regions']):
 assert back.count(e['after_full'])==1;back=back.replace(e['after_full'],e['before_full'])
assert fwd==after and back==before
oldapi=read(P/'AUTHOR_API.json');oldown={x['qualified_name']:x for x in oldapi['own']};newown={x['qualified_name']:x for x in api['own']}
assert set(oldown)==set(newown) and len(oldown)==17
for name,x in oldown.items():assert x['type']==newown[name]['type']
assert oldapi['called']==api['called'] and oldapi['prints']==api['prints']
cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-phase5-six-eight-fourth-repair3-v1'
cfg['authorization']={'text':'Standing Root authorization permits the exact observed Algebra proof repair after complete author source/interface closure, followed by the unchanged blocked Actual first invocation. All80 accepted originals and all source statements, imports, audits and native limits remain unchanged.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'source_inverse':h['whole_inverse'],'scope':cfg['scope'],'prior_original_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_original_global_result':pin((P/'local_phase5_six_eight_fourth_repair2_attempt01/RESULT.json').read_bytes())}
for i,x in enumerate(subjects):cfg['sources'][i].update(source_file=x['source_path'],pin=x['pin'],prior_status=x['status'])
assert cfg['limits']==cfg0['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr=copy.deepcopy(pr0);pr.update(schema='p196-phase5-six-eight-fourth-repair3-current-projection-v1',source_scope=h['native_scope'],prior_original_source=cfg['authorization']['prior_original_global_result'])
old=(P/'run_local_phase5_six_eight_fourth_repair2_once.py').read_text();new=old
ed=[('actual_continuation/phase5_six_eight_fourth_repair2"','actual_continuation/phase5_six_eight_fourth_repair3"'),('local_phase5_six_eight_fourth_repair2_attempt01','local_phase5_six_eight_fourth_repair3_attempt01'),('p196-local-phase5-six-eight-fourth-repair2-','p196-local-phase5-six-eight-fourth-repair3-')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr)
for f in ['IMPORTS.json','AGENTS_CURRENT.md']:write(B/f,(P/f).read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','API.json','COMPARISON.json','NATIVE_SCOPE.json','INVERSE.json','DIAGNOSIS.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('PRIOR_'+f),(P/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':pin((P/'PROJECTION.json').read_bytes()),'after':pin((B/'PROJECTION.json').read_bytes()),'whole_before':pr0,'whole_after':pr})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_phase5_six_eight_fourth_repair3_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope']}))
