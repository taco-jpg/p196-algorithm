"""Seal the static peer locally; no publication or subject action."""
from pathlib import Path
import hashlib,json
O=Path(__file__).resolve().parent;A=O.parent/'native634'
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'computed_git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(n,v):
 b=(json.dumps(v,indent=2)+'\n').encode();(O/n).write_bytes(b)
 assert (O/n).read_bytes()==b
 return pin(b)
exclude={'MANIFEST.json','LOCAL_BINDING.json','COMPLETE_PEER_MAP.json','FRESH_READBACK.json','FINAL_HANDOFF.json'}
files={p.relative_to(O).as_posix():p.read_bytes() for p in sorted(O.rglob('*')) if p.is_file() and p.name not in exclude and '__pycache__' not in p.parts}
review=json.loads(files['review.json']);validation=json.loads(files['validation.json'])
assert review['independent_validation']['checks']==validation['checks']==2935
assert len(review['complete_execution_path_findings'])==24 and all(r['passed'] for r in validation['checks_detail'])
author_binding=json.loads((A/'LOCAL_BINDING.json').read_bytes())
author_checks=[]
for r in author_binding['files']:
 b=(A/r['section']/r['path']).read_bytes();q=pin(b)
 assert q['bytes']==r['bytes'] and q['sha256']==r['sha256']
 assert q['computed_git_blob']==r.get('computed_git_blob',r.get('git_blob',q['computed_git_blob']))
 author_checks.append({'section':r['section'],'path':r['path'],**q,'exact':True})
assert len(author_checks)==109
manifest={'schema':'p196-native634-cap-peer-manifest/v1','status':review['status'],'report':pin(files['review.json']),'files':[{'path':n,**pin(b)} for n,b in files.items()],'file_count_excluding_manifest':len(files),'file_bytes_excluding_manifest':sum(map(len,files.values())),'author_map':review['author_map'],'author_binding':review['author_binding'],'native_execution':False}
write('MANIFEST.json',manifest);files['MANIFEST.json']=(O/'MANIFEST.json').read_bytes()
binding={'schema':'p196-native634-cap-peer-local-binding/v1','status':'FULL_CURRENT_LOCAL_READBACK_EXACT','local_root':str(O),'report':pin(files['review.json']),'files':[{'path':n,**pin(b)} for n,b in files.items()],'file_count':len(files),'file_bytes':sum(map(len,files.values())),'frozen_author_file_count':109,'frozen_author_bindings':author_checks,'remote_publication':False,'native_execution':False}
write('LOCAL_BINDING.json',binding);files['LOCAL_BINDING.json']=(O/'LOCAL_BINDING.json').read_bytes()
reads=[]
for n,b in files.items():
 fresh=(O/n).read_bytes();assert fresh==b
 reads.append({'path':n,**pin(fresh),'exact':True})
write('FRESH_READBACK.json',{'schema':'p196-native634-cap-peer-full-readback/v1','status':'PASS','files':reads,'file_count':len(reads),'author_files_unchanged':109,'all_exact':True})
files['FRESH_READBACK.json']=(O/'FRESH_READBACK.json').read_bytes()
mp={'schema':'p196-native634-complete-cap-peer-map/v1','status':review['status'],'file_count':len(files),'file_bytes':sum(map(len,files.values())),'files':{n:b.decode() for n,b in files.items()},'report':pin(files['review.json']),'local_binding':pin(files['LOCAL_BINDING.json']),'remote_publication':False}
mpin=write('COMPLETE_PEER_MAP.json',mp)
fresh_map=json.loads((O/'COMPLETE_PEER_MAP.json').read_bytes())
assert fresh_map==mp
for n,t in fresh_map['files'].items():assert (O/n).read_bytes()==t.encode()
print(json.dumps({'status':'SEALED_LOCAL_COMPLETE_READBACK','review':pin(files['review.json']),'binding':pin(files['LOCAL_BINDING.json']),'map':mpin,'peer_files':len(files),'peer_file_bytes':mp['file_bytes'],'author_files_unchanged':109,'independent_checks':2935,'full_execution_findings':24},indent=2))
