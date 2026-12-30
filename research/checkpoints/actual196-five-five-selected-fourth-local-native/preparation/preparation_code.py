#!/usr/bin/env python3
"""Prepare exact reviewed targets; reuse immutable accepted bytes without proof execution."""
import ast,hashlib,json,os,pathlib,re,shutil,sys
ROOT=pathlib.Path(__file__).resolve().parent
WORK=ROOT.parent
TEMPLATE=WORK/'p196-root95-native-rsg-149'
ORIGINAL=WORK/'p196-root95-native15299-recovery144/original_controller.py'
CORE=['pin_bytes','pin','write_json','save_state','checked','put','clean_env','_child_accounting_snapshot','_child_accounting_sampler','_wait_with_child_accounting','command','imports','check_known','run_target']
CONFIG={
 'M259':{'count':107,'kind':'FIRST_NATIVE_REVIEWED_THREE_ACTUAL_FIVE_FIVE_EXCLUSIONS','author':'4caa73f070ee827a142e00b8bb8396b00daae118','review':'e56563077200caf871d815e81d20bf880879c6e4'},
 'M258':{'count':108,'kind':'FIRST_NATIVE_REVIEWED_SAME_FIVE_ONE_FIVE_CORRELATED_HISTORY','author':'1065162c2827120929d8cf40869533c2f0ac1505','review':'36fc49182f98b0f9ec6f34a284609bbb44fc1084'},
 '1179':{'count':124,'kind':'FIRST_NATIVE_REVIEWED_SAME_ELEVEN_SEVEN_NINE_THREE_STEP_HISTORY','author':'d893d12bc63c7df6060e39ff5c60e3bdeefacf2e','review':'f0adcec8d5f510c4e373959687ceabdc27b16ab1'},
 'M257':{'count':119,'kind':'FIRST_NATIVE_REVIEWED_SAME_TEN_CORRELATED_FIVE_NONGROWING_HISTORY','author':'37a05c0659a2f9bcb577b3f19741487f4247a922','review':'20717b9159ab388c88a75c878b330644b4400ec5'},
}
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(b,w):
 g=pin(b);assert all(g[k]==w[k] for k in g),(g,w);return g
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def js(p,v):put(p,(json.dumps(v,indent=2)+'\n').encode())
def funcs(s):
 lines=s.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def imports(s):return [x for line in s.splitlines() if line.startswith('import ') for x in line[7:].split()]
cache={}
for result in WORK.glob('p196-root95-native-*/RESTORE_RESULT.json'):
 try:
  for row in json.loads(result.read_text())['records']:
   p=pathlib.Path(row['path'])
   if p.is_file():cache.setdefault(row['git_blob'],p)
 except (KeyError,ValueError):pass
for d in [WORK/'p196-root95-original123-recovery148/accepted-inputs',WORK/'p196-root95-runtime-recovery147/accepted-inputs']:
 if d.exists():
  for p in d.iterdir():
   if p.is_file():cache.setdefault(p.name,p)
# Newly accepted M255 is a supplier, never a selected target in this preparation.
base=WORK/'p196-root95-native-m255-repair1-147/execution/evidence/targets/EighteenTwelveTwelveNineFifthAncestry'
for p in base.rglob('*') if base.exists() else []:
 if p.is_file() and (p.suffix=='.olean' or p.name=='source.lean.txt'):cache.setdefault(pin(p.read_bytes())['git_blob'],p)
for label in sys.argv[1:]:
 cfg=CONFIG[label];review_b=(ROOT/(label+'_review.json')).read_bytes();review=json.loads(review_b)
 assert review['checks_failed']==0 and review['full_source_read'] and review['full_audit_read']
 source_b=(ROOT/(label+'_source.lean.txt')).read_bytes();audit_b=(ROOT/(label+'_audit.lean.txt')).read_bytes()
 source=check(source_b,review['source']);audit=check(audit_b,review['audit'])
 if label=='M259':providers=json.loads((WORK/'p196-root95-native-m256-148/NATIVE_MANIFEST.json').read_text())['providers']
 elif label=='M258':providers=json.loads((ROOT/'M258_closure.json').read_text())['providers']
 elif label=='1179':providers=json.loads((ROOT/'1179_closure.json').read_text())['providers']
 else:providers=json.loads((ROOT/'M257_dependencies.json').read_text())['accepted_provider_closure']
 providers=[{'module':r['module'],'imports':r['imports'],'source':{k:r['source'][k] for k in ['bytes','sha256','git_blob']},'object':{k:r['object'][k] for k in ['bytes','sha256','git_blob']}} for r in providers]
 assert len(providers)==cfg['count'] and len({r['module'] for r in providers})==cfg['count']
 modules={r['module'] for r in providers}
 assert all(x in modules or x in ['Lean','Std','Init'] for r in providers for x in r['imports'])
 assert all(x in modules or x in ['Lean','Std','Init'] for x in imports(source_b.decode()))
 dest=WORK/('p196-root95-native-'+label.lower()+'-150');dest.mkdir(exist_ok=False)
 endpoints=[]
 for ep in review['endpoints']:
  if isinstance(ep,str):
   endpoints.append({'name':ep,'raw_type':review['raw_public_types'][ep],'arguments':review['argument_order'][ep]})
  else:endpoints.append({k:ep[k] for k in ['name','raw_type','arguments']})
 for ep in endpoints:
  assert ep['raw_type'] in source_b.decode() and ep['raw_type'] in audit_b.decode(),ep['name']
 manifest=json.loads((TEMPLATE/'NATIVE_MANIFEST.json').read_text());manifest['providers']=providers
 manifest['targets']=[{'module':review['module'],'kind':cfg['kind'],'source':source,'audit':audit,'endpoints':endpoints,'source_api_review':pin(review_b),'source_origin':{'commit':cfg['author'],'blob':source['git_blob']},'audit_origin':{'commit':cfg['author'],'blob':audit['git_blob']},'review_origin':{'commit':cfg['review'],'blob':pin(review_b)['git_blob']}}]
 manifest['historical_qualification']='First native compile/replay/full imported audit for '+review['module']+'. All '+str(cfg['count'])+' original accepted providers are imported only. Prior target source and accepted object are not selected again.'
 driver=(TEMPLATE/'run_native_local.py').read_text().replace('==120','=='+str(cfg['count'])).replace('==240','=='+str(2*cfg['count'])).replace('P196.Actual196NongrowthAdjacency.CZeroRSGFifthHistory',review['module'])
 original_functions=funcs(ORIGINAL.read_text());new_functions=funcs(driver)
 assert all(new_functions[n]==original_functions[n] for n in CORE)
 put(dest/'run_native_local.py',driver.encode());put(dest/'source.lean.txt',source_b);put(dest/'audit.lean.txt',audit_b);put(dest/'SOURCE_API_REVIEW.json',review_b);js(dest/'NATIVE_MANIFEST.json',manifest)
 records=[];missing=[];d=dest/'accepted-by-git';d.mkdir()
 for provider in providers:
  for role in ['source','object']:
   expected=provider[role];prior=cache.get(expected['git_blob'])
   if prior is None:missing.append({'module':provider['module'],'role':role,'expected':expected});continue
   data=prior.read_bytes();actual=check(data,expected);target=d/actual['git_blob']
   if role=='source':assert imports(data.decode())==provider['imports']
   if not target.exists():os.link(prior,target)
   assert target.resolve().parent==d
   records.append({'module':provider['module'],'role':role,'path':str(target),**actual,'route':{'kind':'EXACT_EXISTING_ACCEPTED_LOCAL_BYTES_HARDLINK','prior_path':str(prior)}})
 if missing:js(dest/'MISSING_INPUTS.json',missing);raise RuntimeError(missing)
 runtime=(TEMPLATE/'runtime_manifest.json').read_bytes();check(runtime,manifest['runtime']['manifest']);put(dest/'runtime_manifest.json',runtime)
 result={'schema':'p196-root95-selected-local-accepted-restoration-v1','status':'ALL_EXPECTED_BYTES_RESTORED','provider_count':cfg['count'],'roles':2*cfg['count'],'raw_bytes':sum(x['bytes'] for x in records),'records':records,'native_calls':0,'accepted_provider_builds':0,'accepted_provider_replays':0,'runtime_archive_downloads':0,'original_artifact_requests':0,'source_api_review':pin(review_b),'literal_core_functions':CORE,'original_controller':pin(ORIGINAL.read_bytes()),'local_controller':pin(driver.encode()),'preparation_code':pin(pathlib.Path(__file__).read_bytes()),'provider_transport':'hardlinks to exact existing accepted bytes; every byte hashed before admission'}
 js(dest/'RESTORE_RESULT.json',result)
 print(json.dumps({'label':label,'root':str(dest),'providers':cfg['count'],'roles':len(records),'source':source,'audit':audit,'review':pin(review_b),'native_calls':0}),flush=True)
