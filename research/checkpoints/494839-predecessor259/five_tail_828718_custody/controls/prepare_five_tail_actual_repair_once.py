from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414')
P=R/'runtime_pending/actual_continuation/five_tail_selection_repair'
B=R/'runtime_pending/actual_continuation/five_tail_actual_repair'
A=R/'semantic_pending/return_five_six_trap/five_tail_actual_repair/packet'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
assert not B.exists(),'preparation exists; reconcile without replay'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='0db87b32f31f32975e70745653ef128c2686138e'
for f,k in [('INDEX.json','index'),('COMPLETE_API.json','api'),('COMPARISON.json','comparison'),('NATIVE_PROJECTION.json','native_projection'),('WHOLE_INVERSE.json','inverse')]:assert pin((A/f).read_bytes())==h[k]
for f,expected in read(A/'INDEX.json')['files'].items():assert pin((A/f).read_bytes())==expected
cmp=read(A/'COMPARISON.json');assert cmp['passed']==1583 and cmp['failed']==0
api=read(A/'COMPLETE_API.json');assert api['counts']=={'own':9,'called':184,'whole_sources':18,'prints':3}
texts={x['module']:x for x in api['whole_sources']}
for x in texts.values():assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
for x in api['own']+api['called']:
 s=x['span'];assert texts[x['module']]['source_text'][s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
np=read(A/'NATIVE_PROJECTION.json');cfg0=read(P/'CONFIG.json');pr0=read(P/'PROJECTION.json');imp0=read(P/'IMPORTS.json');auth=read(P/'AUTHENTICATION.json');accepted=read(P/'ACCEPTED_ORIGINALS.json');oldresult=read(P/'local_five_tail_selection_repair_attempt01/RESULT.json')
assert np['scope']=={'subjects':1,'accepted_originals':85,'modules':86,'audits':3}
assert np['limits']=={'wall_seconds':1200,'address_space_bytes':6442450944,'max_heartbeats':8000000}
assert auth['fail_checks']==0 and auth['accepted_count']==1 and [x['status'] for x in oldresult['results']]==['PASS','FAILURE']
assert oldresult['results'][1]['returncode']==-9 and oldresult['results'][1]['object'] is None
assert np['original_failure']==oldresult['results'][1]['result_pin']
assert len(accepted)==1 and accepted[0]['source']==cfg0['sources'][0]['pin']
assert accepted[0]['process']==oldresult['results'][0]['result_pin'] and accepted[0]['object']==oldresult['results'][0]['object']
assert accepted[0]['authentication']==pin((P/'AUTHENTICATION.json').read_bytes())
rows=copy.deepcopy(imp0['installed'])+copy.deepcopy(accepted)
assert len(rows)==len({x['module'] for x in rows})==85
assert {x['module']:x for x in rows}=={x['module']:x for x in np['accepted_rows']}
assert np['complete_import_map']==pr0['complete_import_map'] and set(np['dependency_order'])==set(pr0['dependency_order'])
for row in rows:
 p=Path(row['path']);assert pin(p.read_bytes())==row['object'] and p.stat().st_mode&0o777==0o444
subjects=np['subjects'];assert subjects==h['sources'] and len(subjects)==1
x=subjects[0];assert x['source']['git_blob']=='828718b8c389d00729b20a04ffa6dc19c4334b2f'
order=pr0['dependency_order'];g=pr0['complete_import_map'];assert order[-1]==x['module'] and len(order)==len(set(order))==86
assert set(order[:-1])=={r['module'] for r in rows}
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in g[m])
raw=Path(x['path']).read_bytes();assert pin(raw)==x['source']==texts[x['module']]['pin']
assert re.findall(r'^import (\S+)',raw.decode(),re.M)==g[x['module']]
for parent in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/parent/Path(*x['module'].split('.')).with_suffix('.olean')).exists()
inv=read(A/'WHOLE_INVERSE.json');before=inv['before_text'];after=inv['after_text']
assert pin(before.encode())==inv['before']==cfg0['sources'][1]['pin'] and pin(after.encode())==inv['after']==x['source']
fwd=before
for e in reversed(inv['regions']):
 assert before[e['before_start']:e['before_end']]==e['before'];fwd=fwd[:e['before_start']]+e['after']+fwd[e['before_end']:]
back=after
for e in reversed(inv['regions']):
 assert after[e['after_start']:e['after_end']]==e['after'];back=back[:e['after_start']]+e['before']+back[e['after_end']:]
assert fwd==after and back==before
oldapi=read(P/'AUTHOR_COMPLETE_API.json');oldown={z['name']:z for z in oldapi['own'] if z['module']==x['module']};newown={z['name']:z for z in api['own']}
assert len(oldown)==7 and len(newown)==9
for name,prior in oldown.items():assert name in newown and newown[name]['type']==prior['type']
prints=[p for p in np['prints'] if p['module']==x['module']]
assert api['prints']==prints and len(prints)==3 and cfg0['sources'][1]['prints']==[p['name'] for p in prints]
assert shutil.disk_usage(R).free>=120*1024*1024
cfg=copy.deepcopy(cfg0);cfg['schema']='p196-local-five-tail-actual-repair-v1'
cfg['scope']={'subjects':1,'original_imports':85,'total_modules':86,'prints':3,'old_source_compiles':0,'original_endpoint_requests':0}
cfg['authorization']={'text':'Standing Root authorization permits the statement-preserving FiveTail Actual repair after complete author source/interface closure. The accepted77917 Algebra and all84 prior imports are restore-only. The rejected ae799 original remains retained without cause or declaration attribution.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['api'],'source_scope':h['native_projection'],'source_comparison':h['comparison'],'source_inverse':h['inverse'],'scope':cfg['scope'],'prior_original_authentication':pin((P/'AUTHENTICATION.json').read_bytes()),'prior_original_global_result':pin((P/'local_five_tail_selection_repair_attempt01/RESULT.json').read_bytes())}
cfg['sources']=[copy.deepcopy(cfg0['sources'][1])]
cfg['sources'][0].update(source_file=x['path'],pin=x['source'],prior_status=x['prior_status'],depends_on_subjects=[])
assert cfg['limits']==cfg0['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
pr=copy.deepcopy(pr0);pr.update(schema='p196-five-tail-actual-repair-current-projection-v1',scope=cfg['scope'],accepted_rows=rows,source_scope=h['native_projection'],prior_original_source=cfg['authorization']['prior_original_global_result'])
imp=copy.deepcopy(imp0);imp.update(schema='p196-five-tail-actual-repair-originals-v1',status='EXACT_85_ORIGINALS_INSTALLED_READ_ONLY',installed=rows)
imp['history']={'prior_history':imp0['history'],'prior_imports':pin((P/'IMPORTS.json').read_bytes()),'new_accepted_algebra':pin((P/'ACCEPTED_ORIGINALS.json').read_bytes()),'new_accepted_algebra_authentication':pin((P/'AUTHENTICATION.json').read_bytes())}
old=(P/'run_local_five_tail_selection_repair_once.py').read_text();new=old
ed=[('actual_continuation/five_tail_selection_repair"','actual_continuation/five_tail_actual_repair"'),('local_five_tail_selection_repair_attempt01','local_five_tail_actual_repair_attempt01'),('p196-local-five-tail-selection-repair-','p196-local-five-tail-actual-repair-'),('EXACT_84_ORIGINALS_INSTALLED_READ_ONLY','EXACT_85_ORIGINALS_INSTALLED_READ_ONLY'),('len(hydration["installed"])==84','len(hydration["installed"])==85'),('["dependency_order"][:-2]','["dependency_order"][:-1]'),('len({r["module"] for r in hydration["installed"]})==84','len({r["module"] for r in hydration["installed"]})==85'),('len(config["sources"])==2 and sum(len(s["prints"]) for s in config["sources"])==12','len(config["sources"])==1 and sum(len(s["prints"]) for s in config["sources"])==3'),('len(list(objects.rglob("*.olean")))==84','len(list(objects.rglob("*.olean")))==85'),('CHANGED_ALGEBRA_THEN_FIRST_ACTUAL_INVOCATIONS_PENDING','CHANGED_ACTUAL_ONLY_ACCEPTED_ALGEBRA_RESTORE_ONLY'),('"PASS" if len(passed)==2 else "MIXED_OR_FAILURE"','"PASS" if len(passed)==1 else "MIXED_OR_FAILURE"')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new)
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_INDEX.json','COMPLETE_API.json','COMPARISON.json','NATIVE_PROJECTION.json','WHOLE_INVERSE.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
for f in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:write(B/('PRIOR_'+f),(P/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'PROJECTION_INVERSE.json',{'before':pin((P/'PROJECTION.json').read_bytes()),'after':pin((B/'PROJECTION.json').read_bytes()),'whole_before':pr0,'whole_after':pr})
dump(B/'IMPORTS_INVERSE.json',{'before':pin((P/'IMPORTS.json').read_bytes()),'after':pin((B/'IMPORTS.json').read_bytes()),'whole_before':imp0,'whole_after':imp})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_five_tail_actual_repair_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':cfg['scope']}))
