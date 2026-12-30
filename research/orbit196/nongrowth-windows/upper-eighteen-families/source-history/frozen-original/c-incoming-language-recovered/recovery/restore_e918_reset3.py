from pathlib import Path
import json,hashlib,base64,gzip,os,time
root=Path('/workspace/scratch/p196-manager599-recovery-20261229')
rec=root/'recovery/e918_reset3_630'
d=json.loads((rec/'INPUT.json.part').read_text())
def ident(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(b,p):
 q=ident(b);assert all(q[k]==p[k] for k in ('bytes','sha256','git_blob')),(q,p)
ready=[]
for m in d['modules']:
 s=m['source']['content'].encode();a=m['audit']['content'].encode()
 z=base64.b64decode(m['gzip']['base64'],validate=True);o=gzip.decompress(z)
 check(s,m['source']);check(a,m['audit']);check(z,m['gzip']);check(o,m['object'])
 ready.append((m,s,a,o))
changes=[]
def put(p,b):
 before=None;backup=None
 if p.exists() or p.is_symlink():
  old=p.read_bytes()
  if old==b:
   changes.append({'path':str(p),'action':'UNCHANGED_IDENTICAL','identity':ident(b)});return
  before=ident(old);backup=root/'attempts/e918_reset3_restore630'/p.relative_to(root)
  backup=backup.with_name(backup.name+'.'+before['sha256']+'.before')
  backup.parent.mkdir(parents=True,exist_ok=True)
  if backup.exists():assert backup.read_bytes()==old
  else:backup.write_bytes(old)
  assert backup.read_bytes()==old
 p.parent.mkdir(parents=True,exist_ok=True);t=p.with_name(p.name+'.restore630.tmp')
 t.write_bytes(b);assert t.read_bytes()==b;os.replace(t,p);assert p.read_bytes()==b
 changes.append({'path':str(p),'action':'RESTORED_EXACT_ACCEPTED_BYTES','identity':ident(b),'before':before,'backup':str(backup) if backup else None})
for m,s,a,o in ready:
 for suffix,b in [('.lean',s),('Audit.lean',a),('.olean',o)]:put(root/(m['module']+suffix),b)
rb=d['publication_receipt']['content'].encode()
assert ident(rb)['git_blob']==d['publication_receipt']['git_blob']
put(rec/'PUBLICATION_RECEIPT.json',rb)
report={'schema':'p196.e918.reset3.exact_recovery630.v1','time_unix':time.time(),'root':str(root),'source_commit':d['commit'],'status':'ALL_FOUR_ACCEPTED_SOURCE_AUDIT_OBJECT_TRIPLES_RESTORED_EXACTLY','changes':changes,'provider54_owner':'researcher639','provider54_restoration_manifest':'ae2389cf5a73d6c0414832588f85c8980273e83c','provider54_not_rehashed_or_modified_here':True,'runner_not_modified':True,'runtime_not_modified':True,'native_calls':0,'provider_rebuilds':0,'source_changes':0,'earlier_recovery_record_preserved':'cd8a19556564ca4367990951e92104875e09bf65'}
body=(json.dumps(report,indent=2)+'\n').encode();(rec/'RECOVERY_MAP.json').write_bytes(body)
print(json.dumps({'map':str(rec/'RECOVERY_MAP.json'),'identity':ident(body),'object_count':4,'native_calls':0,'runner_changed':False}))
