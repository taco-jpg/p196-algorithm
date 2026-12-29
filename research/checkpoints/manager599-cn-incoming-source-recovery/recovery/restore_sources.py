from pathlib import Path
import json,hashlib,os,time
root=Path('/workspace/scratch/p196-manager599-recovery-20261229')
rec=root/'recovery/cn_source630'
d=json.loads((rec/'INPUT.json').read_text())
def identity(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
ready=[]
for m in d['modules']:
 s=m['source'].encode();a=m['audit']['content'].encode()
 assert identity(s)['sha256']==m['source_sha256']
 if m['source_git']:assert identity(s)['git_blob']==m['source_git']
 assert identity(a)['sha256']==m['audit']['sha256'] and identity(a)['git_blob']==m['audit']['sha']
 for suffix,b in [('.lean',s),('Audit.lean',a)]:
  p=root/(m['module']+suffix)
  if p.exists() and p.read_bytes()!=b:
   h=identity(p.read_bytes())['sha256']
   assert m['module']=='CnIncomingLanguage607' and suffix=='.lean' and h==d['original_language']['sha256'],('Unexpected newer working file; not replaced',str(p),h)
 ready.append((m,s,a))
original=d['original_language']['content'].encode()
assert identity(original)['git_blob']==d['original_language']['git']
changes=[]
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 prior=None;backup=None
 if p.exists():
  old=p.read_bytes()
  if old==b:
   changes.append({'path':str(p),'action':'UNCHANGED_IDENTICAL','identity':identity(b)});return
  prior=identity(old)
  backup=root/'attempts/cn_source_restore630'/p.relative_to(root)
  backup=backup.with_name(backup.name+'.'+prior['sha256']+'.before')
  backup.parent.mkdir(parents=True,exist_ok=True)
  if backup.exists():assert backup.read_bytes()==old
  else:backup.write_bytes(old)
  assert backup.read_bytes()==old
 t=p.with_name(p.name+'.restore630.tmp');t.write_bytes(b);assert t.read_bytes()==b
 os.replace(t,p);assert p.read_bytes()==b
 changes.append({'path':str(p),'action':'RESTORED_EXACT_SOURCE_BYTES','identity':identity(b),'prior':prior,'backup':str(backup) if backup else None})
put(root/'attempts/cnlang_original_source_recovered630/CnIncomingLanguage607.lean.in',original)
out=[]
for m,s,a in ready:
 put(root/(m['module']+'.lean'),s);put(root/(m['module']+'Audit.lean'),a)
 out.append({'module':m['module'],'source':identity(s),'audit':identity(a),'source_path':str(root/(m['module']+'.lean')),'audit_path':str(root/(m['module']+'Audit.lean')),'status':m['status'],'olean_exists_at_restore':(root/(m['module']+'.olean')).exists()})
report={'schema':'p196.cn-source-restoration630.v1','parent':'e91860b3a4e2991697f1666e5b2eff32bb1ae725','root':str(root),'time_unix':time.time(),'modules':out,'changes':changes,'original_language':identity(original),'only_language_edit':'Append rfl immediately after the unique rw [hr] in flat_C_inverse; exact final SHA0a171e4a116beb0d73fd1f10e4e18652ccaae8fb2497a20ccfd8804004b6a53d.','native_calls':0,'provider_rebuilds':0,'runtime_copies':0,'acceptance':'No custody-complete acceptance is created by source restoration. Original observed gates and erased bodies are recorded separately.'}
body=(json.dumps(report,indent=2)+'\n').encode();(rec/'WORKING_SOURCE_RESTORATION.json').write_bytes(body)
print(json.dumps({'path':str(rec/'WORKING_SOURCE_RESTORATION.json'),'identity':identity(body),'modules':out}))
