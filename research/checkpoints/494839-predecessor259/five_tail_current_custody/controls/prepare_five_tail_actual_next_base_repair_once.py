from pathlib import Path
import ast,copy,hashlib,json,os,re
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/five_tail_actual_repair'
B=R/'runtime_pending/actual_continuation/five_tail_actual_next_base_repair'
A=R/'semantic_pending/return_five_six_trap/five_tail_actual_next_base_repair/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'preparation exists; reconcile'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='228a566af37ae0ec53a502f1bf90a3717ae94336'
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection'),('WHOLE_INVERSE.json','inverse')]:assert pin((A/f).read_bytes())==h[k]
for f,expected in read(A/'INDEX.json')['files'].items():assert pin((A/f).read_bytes())==expected
cmp=read(A/'COMPARISON.json');assert cmp['passed']==1589 and cmp['failed']==0
api=read(A/'COMPLETE_API.json');assert api['counts']=={'own':9,'called':184,'whole_sources':18,'prints':3}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
np=read(A/'NATIVE_PROJECTION.json');cfg0=read(P/'CONFIG.json');pr0=read(P/'PROJECTION.json');imp=read(P/'IMPORTS.json');auth=read(P/'AUTHENTICATION.json');prior=read(P/'local_five_tail_actual_repair_attempt01/RESULT.json')
assert np['scope']=={'subjects':1,'accepted_originals':85,'modules':86,'audits':3}
assert np['limits']=={'wall_seconds':1200,'address_space_bytes':6442450944,'max_heartbeats':8000000}
assert auth['fail_checks']==0 and auth['accepted_count']==0 and [x['status'] for x in prior['results']]==['FAILURE']
assert np['original_failure']==prior['results'][0]['result_pin'] and prior['results'][0]['object'] is None
assert np['complete_import_map']==pr0['complete_import_map'] and set(np['dependency_order'])==set(pr0['dependency_order'])
assert {x['module']:x for x in np['accepted_rows']}=={x['module']:x for x in imp['installed']} and len(imp['installed'])==85
for row in imp['installed']:
 p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
assert np['subjects']==h['sources'] and len(np['subjects'])==1
x=np['subjects'][0];assert x['source']['git_blob']=='37055267f740e0902a5a3c7060cd2be9fc12049c'
assert x['module']==cfg0['sources'][0]['module']==pr0['dependency_order'][-1]
raw=Path(x['path']).read_bytes();assert pin(raw)==x['source']==texts[x['module']]['pin']
assert re.findall(r'^import (\S+)',raw.decode(),re.M)==pr0['complete_import_map'][x['module']]
for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
inv=read(A/'WHOLE_INVERSE.json');before=inv['before_text'];after=inv['after_text']
assert pin(before.encode())==inv['before']==cfg0['sources'][0]['pin'] and pin(after.encode())==inv['after']==x['source']
fwd=before
for e in reversed(inv['regions']):
 assert before[e['before_start']:e['before_end']]==e['before'];fwd=fwd[:e['before_start']]+e['after']+fwd[e['before_end']:]
back=after
for e in reversed(inv['regions']):
 assert after[e['after_start']:e['after_end']]==e['after'];back=back[:e['after_start']]+e['before']+back[e['after_end']:]
assert fwd==after and back==before
oldapi=read(P/'AUTHOR_COMPLETE_API.json');oldown={z['name']:z for z in oldapi['own']};newown={z['name']:z for z in api['own']}
assert set(oldown)==set(newown) and len(oldown)==9
for name,z in oldown.items():assert z['type']==newown[name]['type']
assert [p['name'] for p in api['prints']]==cfg0['sources'][0]['prints'] and len(api['prints'])==3
cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-five-tail-actual-next-base-repair-v1'
cfg['authorization']={'text':'Standing Root authorization permits the exact final nextBase type annotation after complete source/interface checks. All85 accepted originals, statements, options, audits and limits remain unchanged. Both earlier rejected Actual originals are retained.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'source_inverse':h['inverse'],'scope':cfg['scope'],'prior_original_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_original_global_result':pin((P/'local_five_tail_actual_repair_attempt01/RESULT.json').read_bytes())}
cfg['sources'][0].update(source_file=x['path'],pin=x['source'],prior_status=x['prior_status'])
assert cfg['scope']==cfg0['scope'] and cfg['limits']==cfg0['limits']
pr=copy.deepcopy(pr0);pr.update(schema='p196-five-tail-actual-next-base-repair-current-projection-v1',source_scope=h['native_projection'],prior_original_source=cfg['authorization']['prior_original_global_result'])
old=(P/'run_local_five_tail_actual_repair_once.py').read_text();new=old
ed=[('actual_continuation/five_tail_actual_repair"','actual_continuation/five_tail_actual_next_base_repair"'),('local_five_tail_actual_repair_attempt01','local_five_tail_actual_next_base_repair_attempt01'),('p196-local-five-tail-actual-repair-','p196-local-five-tail-actual-next-base-repair-')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr)
for f in ['IMPORTS.json','AGENTS_CURRENT.md']:write(B/f,(P/f).read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json','WHOLE_INVERSE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('PRIOR_'+f),(P/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':pin((P/'PROJECTION.json').read_bytes()),'after':pin((B/'PROJECTION.json').read_bytes()),'whole_before':pr0,'whole_after':pr})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_five_tail_actual_next_base_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope']}))
