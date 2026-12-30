from pathlib import Path
import ast,copy,hashlib,json,os,re,shutil
R=Path('/workspace/scratch/494839441414');D=R/'runtime_pending/actual_continuation'
A=R/'frontier_pending/five_row_low_middle/packet';K=D/'phase11_final_consumers'
P=D/'return_six_small_seventh_closed';B=D/'five_row_low_middle'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
def dump(p,v):return write(p,(json.dumps(v,indent=2)+'\n').encode())
def source_sha(row):return row.get('source',{}).get('sha256',row.get('source_sha256'))
assert not B.exists(),'Reconcile any existing preparation before a new action.'
h=read(A/'HANDOFF.json');assert pin((A/'HANDOFF.json').read_bytes())['git_blob']=='24de6948125edb526858e06ae8833efae6741104'
for f,k in [('INDEX.json','index'),('SOURCE_API.json','source_api'),('COMPARISON.json','comparison'),('NATIVE_SCOPE.json','native_scope'),('SEMANTIC_MAP.json','semantic_map'),('PREPUBLICATION_HISTORY.json','source_history')]:assert pin((A/f).read_bytes())==h[k]
idx=read(A/'INDEX.json')['files'];assert len(idx)==15
for row in idx:assert pin((A/row['path']).read_bytes())==row['pin']
cmp=read(A/'COMPARISON.json');assert (cmp['pass'],cmp['fail'])==(88,0)
api=read(A/'SOURCE_API.json');assert api['counts']=={'own':2,'called':4,'whole_sources':6,'prints':1}
texts={x['module']:x for x in api['whole_sources']};graph={}
for m,x in texts.items():
 assert pin(x['source_text'].encode())==x['pin']==pin((A/x['path']).read_bytes())
 graph[m]=re.findall(r'^import (\S+)',x['source_text'],re.M)
for x in api['own']+api['called']:
 t=texts[x['module']]['source_text'];s=x['span'];assert t[s['char_start']:s['char_end']]==x['full']==x['type']+x['separator']+x['body']
 for k in ['full','type','body']:assert pin(x[k].encode())==x[k+'_pin']
ns=read(A/'NATIVE_SCOPE.json');assert ns['scope']==h['scope']=={'new':1,'accepted':5,'total':6,'prints':1}
assert ns['owner']==h['native_owner']=='/root/runtime_setup' and h['actual_attachment_owner']=='/root'
assert len(ns['subjects'])==1 and ns['old_source_replays']==ns['original_endpoint_requests']==ns['author_native_invocations']==0
s=ns['subjects'][0];raw=Path(s['path']).read_bytes();assert pin(raw)==s['source']==h['source']==texts[s['module']]['pin']
assert s['source']['git_blob']=='c6307db0c6ebab1b2703cf579e1ef57d46725bf1'
assert s['prints']==[x['selector'] for x in api['prints']]==['W20ScalarT240.FiveRowLowMiddleObstruction.column_low_middle_dual']
for c in D.glob('*/CONFIG.json'):assert all(x['pin']['git_blob']!=s['source']['git_blob'] for x in read(c)['sources']),('existing boundary',str(c))
known={x['module']:x for x in read(K/'IMPORTS.json')['installed']};kg=read(K/'PROJECTION.json')['complete_import_map']
rows=[];aliases=[]
for x in ns['installed']:
 y=known[x['module']];assert x['object']==y['object'] and source_sha(x)==source_sha(y)==texts[x['module']]['pin']['sha256']
 assert graph[x['module']]==kg[x['module']]
 a=Path(x['path']);b=Path(y['path']);assert pin(a.read_bytes())==pin(b.read_bytes())==y['object'] and b.stat().st_mode&0o777==0o444 and y['read_only']
 for k in ['process','authentication']:
  if k in x and k in y:assert x[k]==y[k]
 if 'retained_original_row' in x and 'retained_original_row' in y:assert x['retained_original_row']==y['retained_original_row']
 rows.append(copy.deepcopy(y));aliases.append({'module':x['module'],'author_path':str(a),'runtime_path':str(b),'object':x['object'],'full_bytes_verified':True})
assert len(rows)==len({x['module'] for x in rows})==5
order=[];active=set()
def visit(m):
 if m=='Std' or m in order:return
 assert m in graph and m not in active
 active.add(m)
 for d in graph[m]:visit(d)
 active.remove(m);order.append(m)
visit(s['module']);assert len(order)==6 and set(order[:-1])=={x['module'] for x in rows}
pool={x['module']:x for x in rows};rows=[pool[m] for m in order[:-1]]
for i,m in enumerate(order):assert all(d=='Std' or d in order[:i] for d in graph[m])
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b',raw.decode())
assert 'set_option maxHeartbeats 8000000' in raw.decode() and 'set_option maxRecDepth 10000' in raw.decode()
for folder in ['runtime_cache/accepted_imports','root_pending/checkpoint235/native/objects']:assert not (R/folder/Path(*s['module'].split('.')).with_suffix('.olean')).exists()
cfg0=read(P/'CONFIG.json');cfg=copy.deepcopy(cfg0);scope={'subjects':1,'original_imports':5,'total_modules':6,'prints':1,'old_source_compiles':0,'original_endpoint_requests':0}
cfg.update(schema='p196-local-five-row-low-middle-v1',scope=scope)
cfg['authorization']={'text':'Root-assigned pure five-row obstruction; standing Runtime ownership for one new first-native module after complete88-check source/interface intake. All5 exact accepted imports restore-only. Root retains the actual attachment.','source_handoff':pin((A/'HANDOFF.json').read_bytes()),'source_api':h['source_api'],'source_scope':h['native_scope'],'source_comparison':h['comparison'],'scope':scope,'retained_import_inventory':pin((K/'IMPORTS.json').read_bytes())}
cfg['sources']=[{'module':s['module'],'source_file':s['path'],'pin':s['source'],'prints':s['prints'],'prior_status':'NEW_SOURCE_NOT_INVOKED','depends_on_subjects':[]}]
assert cfg['limits']==ns['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1}
imp={'schema':'p196-five-row-low-middle-originals-v1','status':'EXACT_5_ORIGINALS_INSTALLED_READ_ONLY','installed':rows,'source_invocations':0,'original_endpoint_requests':0,'accepted_source_compiles':0,'history':{'author_scope':h['native_scope'],'retained_runtime_inventory':pin((K/'IMPORTS.json').read_bytes()),'path_aliases':aliases}}
pr={'schema':'p196-five-row-low-middle-projection-v1','status':'EXACT_5_ACCEPTED_ORIGINALS_READY','scope':scope,'dependency_order':order,'complete_import_map':graph,'accepted_rows':rows,'source_scope':h['native_scope']}
old=(P/'run_local_return_six_small_seventh_closed_once.py').read_text();new=old
ed=[('return_six_small_seventh_closed','five_row_low_middle'),('return-six-small-seventh-closed','five-row-low-middle'),('EXACT_95_ORIGINALS_INSTALLED_READ_ONLY','EXACT_5_ORIGINALS_INSTALLED_READ_ONLY'),('==95','==5')]
for a,b in ed:assert a in new;new=new.replace(a,b)
back=new
for a,b in reversed(ed):back=back.replace(b,a)
assert back==old;ast.parse(new);assert shutil.disk_usage(R).free>=120*1024*1024
B.mkdir();dump(B/'CONFIG.json',cfg);dump(B/'PROJECTION.json',pr);dump(B/'IMPORTS.json',imp);write(B/'AGENTS_CURRENT.md',(P/'AGENTS_CURRENT.md').read_bytes())
for f in ['HANDOFF.json','INDEX.json','SOURCE_API.json','COMPARISON.json','NATIVE_SCOPE.json','SEMANTIC_MAP.json','PREPUBLICATION_HISTORY.json']:write(B/('AUTHOR_'+f),(A/f).read_bytes())
dump(B/'CONFIG_INVERSE.json',{'before':pin((P/'CONFIG.json').read_bytes()),'after':pin((B/'CONFIG.json').read_bytes()),'fields':[{'field':k,'before':cfg0[k],'after':cfg[k]} for k in cfg0 if cfg0[k]!=cfg[k]]})
dump(B/'RUNNER_INVERSE.json',{'before':pin(old.encode()),'after':pin(new.encode()),'edits':[{'before':a,'after':b} for a,b in ed]})
write(B/'run_local_five_row_low_middle_once.py',new.encode())
print(json.dumps({'status':'PREPARED_NOT_INVOKED','config':pin((B/'CONFIG.json').read_bytes()),'runner':pin(new.encode()),'scope':scope}))
