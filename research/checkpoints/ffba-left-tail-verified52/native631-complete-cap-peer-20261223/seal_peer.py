"""Bind the completed local peer and reread every text without executing subjects."""
from pathlib import Path
import hashlib,json
O=Path(__file__).resolve().parent;P=O.parent/'native631'
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),computed_git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def write(n,v):(O/n).write_text(json.dumps(v,indent=2)+'\n')
excluded={'MANIFEST.json','LOCAL_BINDING.json','FRESH_READBACK.json','COMPLETE_PEER_MAP.json'}
files={p.relative_to(O).as_posix():p.read_bytes() for p in sorted(O.rglob('*')) if p.is_file() and p.name not in excluded and '__pycache__' not in p.parts}
rows=[dict(path=n,**pin(b)) for n,b in files.items()]
report=json.loads(files['review.json'])
manifest=dict(schema='p196-native631-cap-peer-manifest/v1',status=report['status'],files=rows,file_count=len(rows),bytes=sum(len(b) for b in files.values()),subject_author_map=report['author_map'],subject_author_binding=report['author_binding'],subject_source_unchanged=True,remote_publication=False)
write('MANIFEST.json',manifest)
files['MANIFEST.json']=(O/'MANIFEST.json').read_bytes()
binding=dict(schema='p196-native631-cap-complete-local-binding/v1',status='COMPLETE_LOCAL_READBACK_PASS',author_map=report['author_map'],author_binding=report['author_binding'],report=pin(files['review.json']),files=[dict(path=n,**pin(b)) for n,b in sorted(files.items())],exact_file_count=len(files),exact_file_bytes=sum(len(b) for b in files.values()),execution=report['execution'])
write('LOCAL_BINDING.json',binding)
for n,b in files.items():assert (O/n).read_bytes()==b
author=json.loads((P/'LOCAL_BINDING.json').read_text())
for r in author['files']:
    b=(P/r['section']/r['path']).read_bytes();q=pin(b)
    assert q['bytes']==r['bytes'] and q['sha256']==r['sha256'] and q['computed_git_blob']==r.get('computed_git_blob',r.get('git_blob'))
fresh=dict(schema='p196-native631-cap-peer-fresh-readback/v1',status='PASS',peer_files=len(files)+1,peer_payload_bytes=sum(len(b) for b in files.values()),binding=pin((O/'LOCAL_BINDING.json').read_bytes()),all_peer_files_exact=True,all96_author_files_unchanged=True,subject_executions=0,remote_reads=0)
write('FRESH_READBACK.json',fresh)
files['LOCAL_BINDING.json']=(O/'LOCAL_BINDING.json').read_bytes();files['FRESH_READBACK.json']=(O/'FRESH_READBACK.json').read_bytes()
complete=dict(schema='p196-native631-complete-cap-peer-map/v1',status=report['status'],files={n:b.decode() for n,b in sorted(files.items())},bindings=[dict(path=n,**pin(b)) for n,b in sorted(files.items())],file_count=len(files),file_bytes=sum(len(b) for b in files.values()),report=pin(files['review.json']),local_binding=pin(files['LOCAL_BINDING.json']),publication='LOCAL_ONLY_ROOT_PUBLISHES')
write('COMPLETE_PEER_MAP.json',complete)
read=json.loads((O/'COMPLETE_PEER_MAP.json').read_text())
for n,b in files.items():assert read['files'][n].encode()==b==(O/n).read_bytes()
print(json.dumps({'report':pin(files['review.json']),'binding':pin(files['LOCAL_BINDING.json']),'complete_map':pin((O/'COMPLETE_PEER_MAP.json').read_bytes()),'files':len(files),'file_bytes':sum(len(b) for b in files.values()),'checks':report['independent_validation']['checks'],'findings':len(report['complete_execution_path_findings'])},indent=2))
