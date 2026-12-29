from pathlib import Path
import os,json,hashlib,subprocess,runpy,sys,time,argparse
os.environ['GIT_NO_LAZY_FETCH']='1'
os.environ['GIT_TERMINAL_PROMPT']='0'
R=Path('/tmp/p196-2fda-cp162-hosted')
D=Path('/tmp/p196-repository.nQnRwl/main-integration')
P=R/'local-shared-pool/p196-2fda-native162'
C=P/'wire';C.mkdir(parents=True,exist_ok=True)
parser=argparse.ArgumentParser();parser.add_argument('--rows-file',default='accepted-parents-through058.json');parser.add_argument('--receipt-stem',default='accepted336');parser.add_argument('--preflight-only',action='store_true');args=parser.parse_args()
rows_path=R/args.rows_file;rows=json.loads(rows_path.read_bytes());assert 0<len(rows)<=336
def pin(b):return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def trim(p):return {k:p[k] for k in ('blob','sha256','bytes')}
needed={}
def add(p):
 p=trim(p)
 if p['blob'] in needed:assert needed[p['blob']]==p
 needed[p['blob']]=p
for row in rows:
 for role in ('source','object'):
  l=row['locators'][role];kind=l['kind']
  if kind=='public_git_utf8_source_blob':add(l['pin'])
  elif kind=='literal_utf8':pass
  elif kind=='existing_archive_descriptor':
   d=json.loads(l['complete_descriptor_text'])
   for p in d['compressed_transport']['parts']:add({'blob':p.get('blob',p.get('git_blob_sha1_computed')),'sha256':p['sha256'],'bytes':p['bytes']})
  elif kind=='existing_exporter04_record_segments':
   for s in l['complete_record_locator']['segments']:add(s['part'])
  elif kind=='existing_original_encoded_record':
   if isinstance(l['packet'],dict):add(l['packet'])
   else:
    for p in l['resolved_packet']['literal_parts']:add(p['pin'])
  elif kind in ('existing_gzip_base64_literal_parts','existing_raw_base64_literal_parts'):
   for p in l['literal_parts']:add(p['pin'])
  elif kind=='existing_native_zlib_json_packet':add(l['packet'])
  else:raise AssertionError(kind)
inventory={};local_roots=[R/'local056-control',R/'local057-control',R/'local058-control',R/'attempt058-object-transports',R/'public-blob-cache']
local_roots += [Path('/tmp/p196-2fda-local'+n+'/p196-2fda-native162/wire') for n in ('056','057','058')]
for root in local_roots:
 if root.exists():
  for path in root.rglob('*'):
   if path.is_file():
    b=path.read_bytes();p=pin(b)
    if p['blob'] in needed:assert p==needed[p['blob']];inventory[p['blob']]=path
tree=subprocess.run(['git','-C',str(D),'ls-tree','-r','-z','HEAD'],check=True,capture_output=True).stdout
for entry in tree.split(b'\0'):
 if not entry:continue
 meta,path=entry.split(b'\t',1);mode,kind,sha=meta.decode().split()
 if kind=='blob' and sha in needed:
  candidate=D/os.fsdecode(path)
  if candidate.is_file():inventory.setdefault(sha,candidate)
del tree
missing=[];linked=0;cached=0;copied=0
for sha,p in needed.items():
 dest=C/sha
 if dest.exists():assert pin(dest.read_bytes())==p;cached+=1;continue
 if sha in inventory:
  src=inventory[sha];assert pin(src.read_bytes())==p
  dest.symlink_to(src);linked+=1;continue
 q=subprocess.run(['git','-C',str(D),'cat-file','blob',sha],capture_output=True)
 if q.returncode==0:
  assert pin(q.stdout)==p
  with dest.open('xb') as f:f.write(q.stdout)
  dest.chmod(0o444);copied+=1
 else:missing.append(p)
preflight={'schema':'p196.cp162.accepted336-wire-preflight.v1','status':'MISSING' if missing else 'PASSED','needed_unique_wires':len(needed),'cached':cached,'new_readonly_links':linked,'new_cached_existing_git_blobs':copied,'missing':missing,'provider_compilations':0,'provider_replays':0,'new_object_encodings':0,'donor_modified':False}
(R/(args.receipt_stem+'-wire-preflight.json')).write_text(json.dumps(preflight,indent=2)+'\n')
print(json.dumps({k:v for k,v in preflight.items() if k!='missing'}|{'missing_count':len(missing)}),flush=True)
if missing or args.preflight_only:raise SystemExit(2 if missing else 0)
os.environ['RUNNER_TEMP']=str(R/'local-shared-pool')
for k in ('GH_TOKEN','GITHUB_TOKEN'):os.environ.pop(k,None)
driver=R/'local058-control/native162_driver.py';assert pin(driver.read_bytes())['blob']=='26cba655829a0c4b45ae26cd4f9b99f78fc19b7a'
m=runpy.run_path(str(driver));receipt=R/(args.receipt_stem+'-materialization.json')
assert not receipt.exists()
state={'schema':'p196.cp162.accepted-subset.materialization.v1','status':'RUNNING','accepted_provider_pairs':len(rows),'provider_compilations':0,'provider_replays':0,'new_object_encodings':0,'new_source_decodes':0,'new_object_decodes':0,'existing_source_files':0,'existing_object_files':0,'rows':[],'input':pin(rows_path.read_bytes())}
def save():
 q=receipt.with_suffix('.tmp');q.write_text(json.dumps(state,indent=2)+'\n');q.replace(receipt)
save();seen=set()
try:
 for row in rows:
  assert all(i in seen or i in ('Std','Lean') or i.startswith('Init.') for i in row['imports']),row['module']
  rel=row['module'].replace('.','/')
  for role,sub,suffix in [('source','sources','.lean'),('object','lib','.olean')]:
   dst=P/'parents'/sub/(rel+suffix)
   if dst.exists():raw=m['exact'](dst.read_bytes(),row[role]);state['existing_'+role+'_files']+=1
   else:
    raw=m['restore'](row['locators'][role],row[role]);m['write_exact'](dst,raw,row[role])
    if row['locators'][role]['kind'] not in ('public_git_utf8_source_blob','literal_utf8'):state['new_'+role+'_decodes']+=1
   if role=='source':assert m['imports'](raw.decode())==row['imports']
  seen.add(row['module']);state['rows'].append({k:row[k] for k in ('module','source','object','imports')});save()
  if len(state['rows'])%25==0:print(json.dumps({'restored':len(state['rows']),'total':len(rows)}),flush=True)
 state['status']='PASSED'
except BaseException as e:
 state.update(status='FAILED',error=repr(e));raise
finally:save()
print(json.dumps({'status':state['status'],'pairs':len(state['rows']),'new_object_decodes':state['new_object_decodes'],'existing_objects':state['existing_object_files'],'receipt':pin(receipt.read_bytes())}),flush=True)
