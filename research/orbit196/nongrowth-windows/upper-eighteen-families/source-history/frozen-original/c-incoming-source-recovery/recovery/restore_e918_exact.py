from pathlib import Path
import base64,gzip,hashlib,json,os,time
root=Path('/workspace/scratch/p196-manager599-recovery-20261229')
rec=root/'recovery/e918630'
data=json.loads((rec/'INPUT.json.part').read_text())
def ident(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(b,p):
 d=ident(b)
 assert d['bytes']==p['bytes'] and d['sha256']==p['sha256'] and d['git_blob']==p.get('git_blob',p.get('sha')),(d,p)
 return d
ready=[]
for m in data['modules']:
 s=m['source']['content'].encode();a=m['audit']['content'].encode()
 check(s,m['source']);check(a,m['audit'])
 z=base64.b64decode(m['gzip']['base64'],validate=True);check(z,m['gzip'])
 o=gzip.decompress(z);check(o,m['object'])
 ready.append((m,s,a,o,ident(z)))
for r in data['records']:check(r['content'].encode(),r)
receipt=data['publication_receipt']['content'].encode()
assert ident(receipt)['sha256']==data['publication_receipt']['sha256']
assert ident(receipt)['git_blob']==data['publication_receipt']['git_blob']
old=data['earlier_b11'];check(old['content'].encode(),old)
changes=[]
def put(p,b):
 assert root in p.parents
 p.parent.mkdir(parents=True,exist_ok=True)
 before=None;backup=None
 if p.exists() or p.is_symlink():
  previous=p.read_bytes();before=ident(previous)
  if previous==b:
   changes.append({'path':str(p),'action':'UNCHANGED_IDENTICAL','identity':ident(b)});return
  backup=root/'attempts/e918_restore630'/p.relative_to(root)
  backup=backup.with_name(backup.name+'.'+before['sha256']+'.before')
  backup.parent.mkdir(parents=True,exist_ok=True)
  if backup.exists():assert backup.read_bytes()==previous
  else:backup.write_bytes(previous)
  assert backup.read_bytes()==previous
 temp=p.with_name(p.name+'.restore630.tmp')
 with temp.open('wb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert temp.read_bytes()==b
 os.replace(temp,p);assert p.read_bytes()==b
 changes.append({'path':str(p),'action':'RESTORED_EXACT_PUBLISHED_BYTES','identity':ident(b),'prior':before,'prior_preserved_at':str(backup) if backup else None})
modules=[]
for m,s,a,o,zid in ready:
 for suffix,b in [('.lean',s),('Audit.lean',a),('.olean',o)]:put(root/(m['module']+suffix),b)
 modules.append({'module':m['module'],'source_path':str(root/(m['module']+'.lean')),'audit_path':str(root/(m['module']+'Audit.lean')),'object_path':str(root/(m['module']+'.olean')),'source':ident(s),'audit':ident(a),'object':ident(o),'compressed_carrier':zid,'published_carrier_path':m['gzip']['path'],'all_identities_match':True})
for r in data['records']:
 put((root/'run_stage.py') if r['name']=='run_stage.py' else (rec/r['name']),r['content'].encode())
 if r['name']=='run_stage.py':put(rec/'run_stage.original.py',r['content'].encode())
put(rec/'PUBLICATION_RECEIPT.json',receipt)
put(root/'attempts/e918_restore630/remote_previous_B11.lean.in',old['content'].encode())
overlay=json.loads(next(r['content'] for r in data['records'] if r['name']=='B11_PROVIDER_OVERLAY.json'))
providers={}
for name,p in overlay['providers'].items():
 item={}
 for kind in ('source','object'):
  path=Path(p[kind+'_path'])
  if path.is_file():
   actual=ident(path.read_bytes());item[kind]={'path':str(path),'exists':True,'actual':actual,'expected':p[kind],'exact':actual==p[kind]}
  else:item[kind]={'path':str(path),'exists':False,'expected':p[kind],'exact':False}
 providers[name]=item
report={'schema':'p196.publisher630.e918_recovery.v1','status':'FOUR_ACCEPTED_MODULE_PAIRS_RESTORED_EXACTLY','commit':data['commit'],'root':str(root),'observed_time_unix':time.time(),'selected_executor_observation':'Before creation, this selected executor lacked the requested manager599 root, original runtime36 compiler and old tmp-native root. An earlier executor observation had the old B11 draft; its published version is preserved separately. No shared physical-custody assumption between observations.','modules':modules,'changes':changes,'publication_receipt':{'path':str(rec/'PUBLICATION_RECEIPT.json'),'identity':ident(receipt),'exact':True},'provider_overlay':{'count':overlay['provider_count'],'source_record_git':'8322616cf70a5ea64f2457490b7a5d633844c1f1','providers':providers,'exact_pairs_available':sum(v['source']['exact'] and v['object']['exact'] for v in providers.values()),'provider_paths_not_manufactured':True},'runtime_compiler_exists':Path('/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean').is_file(),'runner':'Exact e918 runner restored; original path context retained, no execution. Older receipts unchanged.','native_calls':0,'provider_rebuilds':0,'runtime_copies':0,'source_changes':0,'missing_dependency_status':'Unavailable original provider paths need separate existing-byte custody; not marked restored.'}
body=(json.dumps(report,indent=2)+'\n').encode();put(rec/'RECOVERY_MAP.json',body)
print(json.dumps({'recovery_map':str(rec/'RECOVERY_MAP.json'),'identity':ident(body),'modules':modules,'exact_provider_pairs':report['provider_overlay']['exact_pairs_available'],'provider_count':overlay['provider_count'],'runtime_compiler_exists':report['runtime_compiler_exists'],'native_calls':0}))
