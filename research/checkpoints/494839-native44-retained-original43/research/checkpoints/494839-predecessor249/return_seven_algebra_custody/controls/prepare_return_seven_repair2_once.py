from pathlib import Path
import copy,hashlib,json,os,shutil
R=Path('/workspace/scratch/494839441414');P=R/'runtime_pending/actual_continuation/return_seven_repair';B=R/'runtime_pending/actual_continuation/return_seven_repair2';A=R/'semantic_pending/return_seven/repair2/packet';T=P/'local_262c5f_attempt01'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
def dump(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists()
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='6e597c3bddd09eaa0ed0648116e38ecb6e18fee3'
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('WHOLE_INVERSE.json','inverse')]:assert pin((A/f).read_bytes())==h[k]
for f,p in read(A/'INDEX.json')['files'].items():assert pin((A/f).read_bytes())==p
c=read(A/'COMPARISON.json');assert c['passed']==87 and c['failed']==0
v=read(A/'WHOLE_INVERSE.json');a=v['before_source'];b=v['after_source'];e=v['replacement'];assert e=={'before':'    rw [s0,u7,csmall] at ek','after':'    rw [csmall,s0,u7] at ek'}
assert a.count(e['before'])==b.count(e['after'])==1 and a.replace(e['before'],e['after'])==b and b.replace(e['after'],e['before'])==a
assert pin(a.encode())==v['before'] and pin(b.encode())==v['after']==h['source']==pin(Path(h['local_source']).read_bytes())
api=read(A/'COMPLETE_API.json');oldapi=read(A/'history/API02.json');assert api['counts']=={'own':13,'called':1,'whole_sources':2,'prints':3}
texts={x['module']:x for x in api['whole_sources']};oldrows={x['qualified_name']:x for x in oldapi['own']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']
for x in api['own']+api['called']:assert texts[x['module']]['source_text'][x['span']['char_start']:x['span']['char_end']]==x['full']==x['type']+x['separator']+x['body']
for x in api['own']:assert x['type']==oldrows[x['qualified_name']]['type'] and (x['name']=='seventh_return_seven' or x['full']==oldrows[x['qualified_name']]['full'])
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);pr=read(P/'PROJECTION.json');np=read(A/'NATIVE_PROJECTION.json');imp=read(P/'IMPORTS.json')
for k in ['dependency_order','complete_import_map','accepted_rows']:assert pr[k]==np[k]
assert len(imp['installed'])==7 and len(pr['dependency_order'])==8 and cfg['scope']['subjects']==1 and cfg['scope']['prints']==3
for x in imp['installed']:assert pin(Path(x['path']).read_bytes())==x['object'] and Path(x['path']).stat().st_mode&0o222==0
assert read(T/'RESULT.json')['pass_count']==0 and read(P/'AUTHENTICATION.json')['accepted_count']==0
assert pin((T/'source_0/RESULT.json').read_bytes())['git_blob']=='c5f929aea3f0e3e35acfdc67414dfab1acab1b8a'
for r in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/r/Path(*np['module'].split('.')).with_suffix('.olean')).exists()
assert shutil.disk_usage(R).free>=256*1024*1024+sum(x['object']['bytes'] for x in imp['installed'])
cfg['schema']='p196-local-return-seven-repair2-v1';cfg['sources'][0].update(source_file=h['local_source'],pin=h['source'],prior_status='CHANGED_SOURCE_AFTER_OBSERVED_REWRITE_ORDER_ERROR')
cfg['authorization'].update(text='Standing Root authorization: exact one-line rewrite-order repair,87 author/interface checks; seven imports restore-only; both prior failed originals retained.',source_scope=pin((A/'NATIVE_PROJECTION.json').read_bytes()),source_handoff=pin((A/'HANDOFF.json').read_bytes()),source_api=h['api'],source_inverse=h['inverse'],second_failed_result=pin((T/'source_0/RESULT.json').read_bytes()),second_authentication=pin((P/'AUTHENTICATION.json').read_bytes()))
pr['source_scope']=cfg['authorization']['source_scope'];pr['schema']='p196-return-seven-repair2-current-projection-v1'
old=(P/'run_local_262c5f_corrected_once.py').read_text();new=old;ed=[('actual_continuation/return_seven_repair"','actual_continuation/return_seven_repair2"'),('local_262c5f_attempt01','local_c4e0cd_attempt01'),('p196-local-return-seven-repair-','p196-local-return-seven-repair2-')]
for x,y in ed:assert x in new;new=new.replace(x,y)
back=new
for x,y in reversed(ed):back=back.replace(y,x)
assert back==old and 'dependency_order"][:-1]' in new and 'len(config["sources"])==1' in new
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr)
for f in ['IMPORTS.json','AGENTS_CURRENT.md']:write(B/f,(P/f).read_bytes())
for f in ['HANDOFF.json','INDEX.json','COMPLETE_API.json','WHOLE_INVERSE.json','COMPARISON.json','NATIVE_PROJECTION.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['RESULT.json','BATCH_CONSUMED.json']:write(B/('PRIOR_'+f),(T/f).read_bytes())
for f in ['AUTHENTICATION.json','CONTROL_PREFLIGHT_FAILURE.json','CONTROLLER_CORRECTION_INVERSE.json']:write(B/('PRIOR_'+f),(P/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':x,'after':y} for x,y in ed]});write(B/'run_local_c4e0cd_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope']}))
