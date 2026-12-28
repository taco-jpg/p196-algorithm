from pathlib import Path
import base64,hashlib,json,zlib
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'research/raw_objects'
assert not OUT.exists(), 'Exact original objects already exported; reuse their retained bytes.'
OUT.mkdir()
state=json.loads((ROOT/'publication/STATE.json').read_text())
records=[]
for m in state['root_modules']:
    r=m['native'];raw=Path(r['object']).read_bytes()
    assert len(raw)==r['object_bytes']
    assert hashlib.sha256(raw).hexdigest()==r['object_sha256']
    packed=zlib.compress(raw,9);encoded=base64.b64encode(packed).decode('ascii')
    name=r['module'].split('.')[-1];parts=[]
    for i,start in enumerate(range(0,len(encoded),120000)):
        text=encoded[start:start+120000]+'\n';path=f'{name}.part{i:03d}.zlib.b64'
        (OUT/path).write_text(text)
        b=text.encode();parts.append({'path':path,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
          'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()})
    records.append({'module':r['module'],'source_git_blob':r['source_git_blob'],
      'source_sha256':r['source_sha256'],'raw_bytes':len(raw),'raw_sha256':hashlib.sha256(raw).hexdigest(),
      'compressed_bytes':len(packed),'compressed_sha256':hashlib.sha256(packed).hexdigest(),
      'encoding':'zlib_then_base64_ordered_chunks','chunks':parts,'original_invocations':1})
manifest={'schema':'P196_ACCEPTED_ORIGINAL_OBJECT_TRANSPORT_V1','checkpoint':274,
 'status':'EXACT_ORIGINAL_COPY_ONLY','compiler_invocations':0,'objects':records}
(OUT/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'objects':len(records),'chunks':sum(len(r['chunks']) for r in records),
 'raw_bytes':sum(r['raw_bytes'] for r in records),'compressed_bytes':sum(r['compressed_bytes'] for r in records)}))
