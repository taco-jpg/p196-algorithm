from pathlib import Path
import base64,datetime,gzip,hashlib,io,json,os
ROOT=Path('/workspace/scratch/494839441414/root_third_column_execution')
EXPECTED={
 'transport':{'git_blob':'91d7f80747eabc29ea037e2b066aa5dc9745d914','bytes':1071953,'sha256':'21d2e58763c28fdb1eb0a2780f90ddb985cc69acff8e2778e23bbc729c08d954'},
 'gzip':{'git_blob':'d4673b6b86705d531f86335bd3a70b6902f50f7d','bytes':803962,'sha256':'8f783cfcdeb4bddcff22f7576f14b196b20ab6d037ef2781c3158c30418e1f71'},
 'raw':{'git_blob':'178c001ffe5daaee40e45d1480488d3a064fe692','bytes':7068538,'sha256':'9f8a7dbbad074858104c95614e1ba623382402606885e8e80b492ca05a4ee333'}}
def pin(data):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}
def check(kind,data):
 actual=pin(data)
 if actual!=EXPECTED[kind]:raise RuntimeError('PIN_MISMATCH '+kind+' '+json.dumps(actual))
 return actual
def put(name,data):
 p=ROOT/name
 if p.exists():
  if p.read_bytes()!=data:raise RuntimeError('CONFLICTING_EXISTING_FILE '+name)
  return 'EXISTING_EXACT'
 with p.open('xb') as f:f.write(data);f.flush();os.fsync(f.fileno())
 return 'CREATED_EXACT'
transport=(ROOT/'RESULT_DATA.json.gz.base64').read_bytes()
check('transport',transport)
compressed=base64.b64decode(transport.strip(),validate=True)
check('gzip',compressed)
with gzip.GzipFile(fileobj=io.BytesIO(compressed),mode='rb') as f:
 raw=f.read(EXPECTED['raw']['bytes']+1)
check('raw',raw)
v=json.loads(raw)
if v.get('complete') is not True or v.get('stopped') is not None:raise RuntimeError('ORIGINAL_SCOPE')
writes={'gzip':put('RESULT_DATA.json.gz',compressed),'raw':put('RESULT_DATA.json',raw)}
receipt={'schema':'P196.fresh-host-third-result-restoration.v1','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'source':pin(Path(__file__).read_bytes()),'expected_and_observed':EXPECTED,'writes':writes,
 'origin_execution_receipt':'dc55aefd405c27bfd6c20c1e628cb85bba393822',
 'original_query_replayed':False,'mathematical_function_invocations':0,'Lean_invocations':0,
 'qualification':'Exact byte restoration from the complete published base64 transport. Fresh local filesystem; this is not a new execution or an independent mathematical verification of the original result.'}
receipt_data=(json.dumps(receipt,indent=2)+'\n').encode()
put('FRESH_HOST_RESTORATION.json',receipt_data)
print(json.dumps({'receipt':pin(receipt_data),'raw':EXPECTED['raw'],'gzip':EXPECTED['gzip'],'restored':True}))
