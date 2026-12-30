#!/usr/bin/env python3
"""Run the literal accepted-provider decoder with an exact cached transport adapter."""
from pathlib import Path
import hashlib,json,runpy,sys,traceback
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D/'reference_code'))
import io_exact
assert io_exact.pin((D/'reference_code/io_exact.py').read_bytes())['git_blob']=='e6f525da0e6eececa0dbca19255b7ec7ca19f2af'
assert io_exact.pin((D/'reference_code/restore_providers.py').read_bytes())['git_blob']=='6676927a1cee86a1172302af5ea3d36a953a00a9'
meta_raw=(D/'input/current_artifact_metadata.json').read_bytes()
assert io_exact.pin(meta_raw)==dict(bytes=2794,sha256='79157ae96eb9d437b29c326c4f2d0b16c9f23eb19fd1ce0d798ca6f8fd71b36b',git_blob='072f1c6479686e2e00521347b0538d8f65967e25')
M=json.loads(meta_raw)
def cached_artifact(a,cache):
 assert a['id']==17973092001
 found=[x for o in M['observations'] for x in o['response']['artifacts'] if x['id']==a['id']]
 assert len(found)==1
 m=found[0]
 assert m['name']==a['name'] and m['size_in_bytes']==a['bytes'] and m['expired'] is False
 assert m['workflow_run']['id']==a['run_id'] and m['digest']=='sha256:'+a['sha256']
 path=Path(cache)/(str(a['id'])+'.zip')
 assert path.is_file() and not path.is_symlink()
 receipt=json.loads((D/'artifact_17973092001_materialization.json').read_bytes())
 assert receipt['status']=='EXACT_AUTHORIZED_ARTIFACT_MATERIALIZED' and receipt['artifact_id']==a['id']
 assert receipt['bytes']==a['bytes'] and receipt['sha256']==a['sha256'] and receipt['path']==str(path)
 h=hashlib.sha256();count=0
 with path.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):count+=len(b);h.update(b)
 assert count==a['bytes'] and h.hexdigest()==a['sha256']
 return path
def no_network(*args,**kwargs):raise RuntimeError('All selected inputs must already be cached; network forbidden in pure restore')
io_exact.artifact_zip=cached_artifact
io_exact.get=no_network
try:runpy.run_path(str(D/'reference_code/restore_providers.py'),run_name='__main__')
except BaseException:
 (D/'provider_decode_failure.txt').write_text(traceback.format_exc())
 raise

