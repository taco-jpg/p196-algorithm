"""Read-only accepted169 byte recovery verification; never invokes Lean."""
from pathlib import Path
import argparse,hashlib,json,zipfile

MAP_SHA256='2cd0fc49fbb8e912bb4e71a6b425deb2aa2a292b6c572ded9ffc91f197c41f37'
ORIGINAL={
 'manifest.json':'c055468d173aceaaf3edcf234117d5f473f1f94c51b5af8da3a719721f85fae0',
 'kernel-replay-ok.json':'c5fce3fb0cfbd085d2b30d9d7bab522751556b93546b016a162ab0cac7aba4e7',
 'native_replay_ledger_binding.json':'7dca75bfde2104e8b42d32cbb907fbebc335a4470a4efe1350d164f61aca4c11',
 'verification.json':'94b2682ca0f97a14f6fdaca979a9c021fcdfbe84ce1abb9321a98ff171561bcc'}

def digest(src):
 h=hashlib.sha256();n=0
 while True:
  b=src.read(1048576)
  if not b:break
  h.update(b);n+=len(b)
 return h.hexdigest(),n

def file_digest(p):
 with Path(p).open('rb') as src:return digest(src)

def require(b,msg):
 if not b:raise ValueError(msg)

def verify(map_path,locations):
 require(file_digest(map_path)[0]==MAP_SHA256,'recovery map hash mismatch')
 m=json.loads(Path(map_path).read_text())
 require(set(locations)==set(m['archives']),'archive key mismatch')
 require(m['missing_components']==[],'incomplete recovery')
 require(m['proof_processes_started']==0 and m['active_lean_objects_restored'] is False and m['native_ledger_entries_created_or_modified'] is False,'unexpected proof execution, restoration, or ledger mutation claim')
 for k,p in locations.items():require(file_digest(p)==(m['archives'][k]['sha256'],m['archives'][k]['bytes']),k+' archive hash/size mismatch')
 zs={k:zipfile.ZipFile(p) for k,p in locations.items()}
 try:
  for k,z in zs.items():require(len(z.namelist())==len(set(z.namelist())),k+' duplicate members')
  zi=zs['intake169']
  for n,h in ORIGINAL.items():require(hashlib.sha256(zi.read('original/'+n)).hexdigest()==h,'original '+n+' mismatch')
  original=json.loads(zi.read('original/manifest.json'))
  require(original['module_count']==305 and original['gate_status']=='passed','original closure scope mismatch')
  require(original['github_sha']=='faa137835c6a89f9df933621c4746b46d7e8a238','original source mismatch')
  expected={f['path']:f for mod in original['modules'] for f in mod['files']}
  actual={f['path']:f for f in m['files']}
  require(len(actual)==len(m['files'])==len(expected)==915,'duplicate/missing file locator')
  require(set(actual)==set(expected),'map differs from exact original915-file manifest')
  counts={k:0 for k in ['base','history','delta137','r304','numeric','r20','delta169']}
  for n,f in actual.items():
   e=expected[n]
   require(f['sha256']==e['sha256'] and f['bytes']==e['bytes'],n+' differs from original manifest')
   require(f['archive'] in counts,'unexpected file archive')
   with zs[f['archive']].open(f['member']) as src:require(digest(src)==(e['sha256'],e['bytes']),n+' byte mismatch')
   counts[f['archive']]+=1
  require(counts=={'base':777,'history':15,'delta137':27,'r304':60,'numeric':1,'r20':2,'delta169':33},'unexpected origin split')
  require(len(zs['delta169'].namelist())==33,'delta has extra/missing entries')
  require(not any(n.endswith('.olean') for n in zs['delta169'].namelist()),'new object unexpectedly duplicated')
  require(len(m['original_metadata'])==6,'metadata inventory mismatch')
  for f in m['original_metadata']:
   require(f['archive']=='intake169','metadata provenance mismatch')
   with zi.open(f['member']) as src:require(digest(src)==(f['sha256'],f['bytes']),'original metadata mismatch')
  binding=json.loads(zi.read('original/native_replay_ledger_binding.json'))
  require(binding==m['original_binding'],'binding altered')
  require(binding['entries_created_or_modified'] is False and binding['accepted_selected_modules']==169,'binding scope mismatch')
  require(binding['source_commit']=='faa137835c6a89f9df933621c4746b46d7e8a238' and binding['run_id']=='51604659277','binding source/run mismatch')
  require(binding['ledger_sha256']==ORIGINAL['kernel-replay-ok.json'] and binding['report_sha256']==ORIGINAL['verification.json'],'binding digest mismatch')
  norm=m['numeric_source_normalization'];old_candidates=[]
  for n in zs['numeric'].namelist():
   if n.endswith('NumericCarryCuts.lean'):
    b=zs['numeric'].read(n)
    if hashlib.sha256(b).hexdigest()==norm['local_source_sha256']:old_candidates.append(b)
  require(len(old_candidates)==1,'original local helper source is ambiguous/missing')
  f=actual['lean/P196/X07AdaptiveZeros/NumericCarryCuts.lean'];new=zs[f['archive']].read(f['member']);old=old_candidates[0]
  require(old.endswith(b'\n\n') and new==old[:-1],'hosted source normalization mismatch')
  require(hashlib.sha256(new).hexdigest()==norm['hosted_source_sha256']=='42e0e92af8edd49e92437ba339eb0111bea811a635a30c9fa1576477c545d17f','wrong hosted helper source')
  return {'status':'PASS_EXACT_BYTE_RECOVERY_ONLY','closure_modules':305,'closure_files_checked':915,'original_metadata_files_checked':6,'file_origin_counts':counts,'new_object_bytes_duplicated':0,'all32_new_objects_reused_exactly':True,'numeric_source_normalization_checked':True,'original_binding':binding,'missing_components':[],'proof_processes_started':0,'active_lean_objects_restored':False,'native_ledger_entries_created_or_modified':False,'map_sha256':MAP_SHA256,'verifier_sha256':file_digest(__file__)[0],'archive_sha256':{k:m['archives'][k]['sha256'] for k in locations}}
 finally:
  for z in zs.values():z.close()

if __name__=='__main__':
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--map',required=True);p.add_argument('--archives',required=True);p.add_argument('--receipt',required=True)
 a=p.parse_args();result=verify(a.map,json.loads(Path(a.archives).read_text()))
 Path(a.receipt).write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
