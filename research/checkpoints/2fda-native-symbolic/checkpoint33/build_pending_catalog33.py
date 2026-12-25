from pathlib import Path
import hashlib,json,re,zipfile
R=Path('/workspace/scratch/2fda1e9ac317');O=R/'restored_after_native05/root_checkpoint33';C=R/'orbit_route/hosted_continuation03/draft01/controls'
sha=lambda b:hashlib.sha256(b).hexdigest()
reg=json.loads((O/'ACCEPTED_PAIR_REGISTRY_LIVE.json').read_bytes());assert reg['count']==310
accepted={p['module'] for p in reg['pairs']};S={};B={};hist=[]
def add(s,b):
 m=s['module'];assert sha(b)==s['sha256'] and len(b)==s['bytes'],m
 if m in accepted:return
 if m in S and S[m]['sha256']!=s['sha256']:
  n=O/'source_history'/S[m]['sha256']/Path(S[m]['name'])
  n.parent.mkdir(parents=True,exist_ok=True);n.write_bytes(B[m])
  hist.append({**S[m],'historical_local_path':str(n),'superseded_by':s['sha256']})
 S[m]=s;B[m]=b
def planadd(m,t,b,status,run,group):
 add({'module':m,'name':m.rsplit('.',1)[-1]+'.lean','blob':t['source_blob'],'sha256':t['source_sha256'],'bytes':t['source_bytes'],'printed_endpoint_names':t['endpoints'],'source_reviews':t.get('source_reviews',[]),'status':status,'accepted':False,'original_run_id':run,'group':group},b)
prior=json.loads((R/'restored_after_native05/root_checkpoint32/PENDING_SYMBOLIC_SOURCES.json').read_bytes())
for s in prior['sources']:add(dict(s),Path(s['local_path']).read_bytes())
active=set()
for group in ['corridor','splice','twelve']:
 p=json.loads((C/'plans'/f'{group}.json').read_bytes())
 for m,t in p['targets'].items():
  active.add(m);planadd(m,t,(C/t['control_source']).read_bytes(),'ORIGINAL_CONTINUATION03_ROOT_AUDIT_PENDING',51724687211,group)
p=json.loads((C/'provenance/template_plan304.json').read_bytes())
with zipfile.ZipFile('/dev/shm/p196_root_continuation02/P196_HostedContinuation02_Ready_Original.zip') as z:
 for m,t in p['targets'].items():
  b=z.read('_temp/p196-hosted-registry-continuation02/controls/'+t['control_source'])
  planadd(m,t,b,('ORIGINAL_STRICT_CPU_BOUNDARY_FAILURE' if m.endswith('EightBulkNineThirteenTail') else 'ORIGINAL_CONTINUATION02_UNATTEMPTED_AFTER_PREFIX_FAILURE'),51720408338,'ready')
fp=json.loads((O/'fourteen_repair/ORIGINAL_PLAN.json').read_bytes())
with zipfile.ZipFile('/dev/shm/p196_recovery01_orbit/P196_HostedRecovery01_FourteenOne_Original.zip') as z:
 for m,t in fp['targets'].items():
  b=z.read('_temp/p196-hosted-registry-recovery01/controls/'+t['control_source'])
  planadd(m,t,b,('ORIGINAL_STRICT_CPU_BOUNDARY_FAILURE' if m.endswith('EightBulkFourteenOneArithmetic') else 'ORIGINAL_FOURTEEN_UNATTEMPTED_AFTER_PREFIX_FAILURE'),51715795281,'fourteen_one')
prefix='P196.NeutralNineCap.'
for r in json.loads((O/'NEW_SOURCE_BINDINGS.json').read_bytes()):
 n=r['name'];m=prefix+n;b=(O/r['path']).read_bytes();s=dict(S.get(m,{}))
 eps=re.findall(r'^#print axioms (\S+)',b.decode(),re.M);eps=[e if '.' in e else 'NeutralNineCap.'+n+'.'+e for e in eps]
 if s:assert s['printed_endpoint_names']==eps,m
 s.update({'module':m,'name':n+'.lean','blob':r['blob'],'sha256':r['sha256'],'bytes':r['bytes'],'printed_endpoint_names':eps,'review_blob':r['review_blob'],'review_sha256':r['review_sha256'],'source_reviews':[{'blob':r['review_blob'],'sha256':r['review_sha256'],'status':'SOURCE_SEMANTIC_API_PASS_STRICT_PENDING'}],'status':'SOURCE_REVIEWED_STRICT_PENDING','accepted':False})
 add(s,b)
for suffix in ['Arithmetic','Closing','']:
 m=prefix+'EightBulkSeventeenTwelveSixth'+suffix
 S[m].update({'status':'SOURCE_REVIEWED_STRICT_PENDING','review_blob':'828607ca9829525b21dabc1d19352c7d048ba749','review_sha256':'4bcd515981b5952d062ba04f82a4c94372d025236d15423e8d0a76d931e10438'})
for m in active:
 s=S[m];g=s['group']
 if g=='corridor':
  s['status']='ORIGINAL_TRIPLE_REPORTED_ROOT_AUDIT_PENDING' if m.endswith('EightBulkThreeNinesFiveFive') else ('ORIGINAL_STRICT_FAILED_REPAIR_PENDING' if m.endswith('EightBulkTwoNinesFiveFive') else 'ORIGINAL_CONTINUATION03_UNATTEMPTED_AFTER_PREFIX_FAILURE')
 elif g=='splice':s['status']='ORIGINAL_TRIPLE_REPORTED_ROOT_AUDIT_PENDING'
 else:s['status']='ACTIVE_CONTINUATION03_STRICT_PENDING'
for m,s in S.items():
 path=O/'publication_sources'/Path(m.replace('.','/')+'.lean');path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(B[m])
 s['local_path']=str(path);s['imports']=re.findall(r'^import (\S+)',B[m].decode(),re.M);s.pop('archive_path',None)
 missing=[x for x in s['imports'] if x.startswith('P196.') and x not in accepted and x not in S]
 assert not missing,(m,missing)
 s['pending_imports']=[x for x in s['imports'] if x in S]
def active_dependencies(m,seen=None):
 seen=set() if seen is None else seen
 if m in seen:return set()
 seen.add(m);r=set()
 for d in S[m]['pending_imports']:
  if d in active:r.add(d)
  r|=active_dependencies(d,seen)
 return r
for m,s in S.items():s['continuation03_dependencies']=sorted(active_dependencies(m))
eps=sum(len(s['printed_endpoint_names']) for s in S.values())
result={'schema':'p196.neutral9.pending-symbolic33.v1','accepted_pair_snapshot':310,'source_count':len(S),'printed_endpoint_count':eps,'counts_include_wrappers_and_scalar_lemmas':True,'all_catalog_sources_unaccepted_at_snapshot':True,'inventory_scope':'Frozen union of checkpoint32 pending catalog, remaining original02 targets, original14 targets, active03 targets, and the four entries in NEW_SOURCE_BINDINGS. Later source repairs and original03 root acceptances belong to a successor snapshot. Existing inventory reconciliation is not new mathematics.','sources':[S[m] for m in sorted(S)],'source_history':hist,'continuation03_original_run_id':51724687211,'continuation03_reserved_modules':sorted(active),'p196_status':'UNRESOLVED'}
(O/'PENDING_SYMBOLIC_SOURCES.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
print(json.dumps({'sources':len(S),'endpoints':eps,'active03_reserved':len(active),'history_versions':len(hist),'modules_outside03':[{'module':m,'active03_dependencies':s['continuation03_dependencies']} for m,s in sorted(S.items()) if m not in active]}))
