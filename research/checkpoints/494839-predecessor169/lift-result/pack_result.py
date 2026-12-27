from pathlib import Path
import base64,gzip,hashlib,json,collections
P=Path(__file__).resolve().parent
Q=P/'custody01';Q.mkdir(exist_ok=False)
def pin(b):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(name,data):
 q=Q/name;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(data)
raw=(P/'execution01/RESULT_DATA.json').read_bytes()
assert pin(raw)=={'git_blob':'840d4399766b4cb3bf6d69eb4508495c7458546b','bytes':1248669,'sha256':'af0c2f5e68380837ce85b8ed62877678f565795f9df5e13ee9eae522c675fb25'}
result=json.loads(raw);assert result['complete'] and len(result['results'])==189
packed=gzip.compress(raw,compresslevel=9,mtime=0);encoded=base64.b64encode(packed).decode();parts=[]
for n,i in enumerate(range(0,len(encoded),48000)):
 name=f'parts/{n:03d}.b64';b=(encoded[i:i+48000]+'\n').encode();save(name,b);parts.append({'path':name,**pin(b)})
joined=''.join((Q/p['path']).read_text().strip() for p in parts)
assert gzip.decompress(base64.b64decode(joined))==raw
manifest={'schema':'p196-chosen-fourth-lift-lossless-v1','raw':pin(raw),'raw_git_blob_role':'LOGICAL_HASH_ONLY_NOT_A_PHYSICAL_GIT_LEAF','encoding':'concatenate stripped numbered parts, base64 decode, then gzip decompress','packed':pin(packed),'parts':parts,'roundtrip':'BYTE_EXACT_PASS','query_replays':0}
save('RESULT_TRANSPORT.json',(json.dumps(manifest,indent=2)+'\n').encode())
summary={k:result[k] for k in ['schema','complete','status','inputs','limits','stats','counts','elapsed_seconds','qualification','old_queries_replayed','incoming_triples_enumerated','Lean_invocations','original_root_exclusions_claimed']}
summary['raw']=pin(raw);summary['first_empty_phase_counts']=dict(sorted(collections.Counter(r['first_empty_phase'] for r in result['results']).items()));summary['native_status']='NOT_LEAN_VERIFIED';summary['proof_obligation']='Finite checked frontier closure for each saved path, plus actual same-context prefix transport. Alternative paths and alternative incoming occurrences remain unresolved.'
save('RESULT_SUMMARY.json',(json.dumps(summary,indent=2)+'\n').encode())
for rel in ['host01/STARTED.json','host01/PROCESS.json','host01/STDOUT.txt','host01/STDERR.txt','execution01/INPUT_AUTHENTICATION.json','execution01/INVOCATION_LOCK.json','run_once.py','HOST_FAILURE_RETENTION_INVERSE.json','pack_result.py']:
 save(rel,(P/rel).read_bytes())
files=[{'path':str(p.relative_to(Q)),**pin(p.read_bytes())} for p in sorted(Q.rglob('*')) if p.is_file()]
save('INDEX.json',(json.dumps({'schema':'p196-chosen-fourth-lift-custody-index-v1','files':files},indent=2)+'\n').encode())
print(json.dumps({'raw':pin(raw),'gzip_bytes':len(packed),'parts':len(parts),'files':len(files),'summary':summary['counts']}))
