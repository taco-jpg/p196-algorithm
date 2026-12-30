from pathlib import Path
import base64,hashlib,io,json,sys,zipfile
ROOT=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
def ident(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def same(b,want):
 got=ident(b);assert all(got[k]==want[k] for k in ['bytes','sha256','git_blob']), (got,want)
 return got
mb=(ROOT/'MANIFEST_FINAL.json').read_bytes()
assert hashlib.sha256(mb).hexdigest()=='0c5f4a346709ccba56c208a220cb61a605104c930a29d5b2ca456cfbe74a365d'
m=json.loads(mb);assert m['part_count']==23 and m['source']['bytes']==11815226
assert m['status']=='ALL_PARTS_PUBLISHED_AND_LITERAL_READ_BACK'
assert sorted(r['index'] for r in m['readbacks'])==list(range(23)) and all(r['literal_readback'] for r in m['readbacks'])
chunks=[];offset=0
for i,p in enumerate(m['parts']):
 assert p['index']==i and p['offset']==offset and p['file']==f'EXACT38_PART_{i:03}.json'
 b=(ROOT/p['file']).read_bytes();same(b,p['text']);q=json.loads(b)
 assert q['index']==i and q['count']==23 and q['offset']==offset and q['raw_bytes']==p['raw']['bytes']
 encoded=q['payload_base64'];raw=base64.b64decode(encoded,validate=True)
 assert base64.b64encode(raw).decode('ascii')==encoded
 same(raw,p['raw']);assert hashlib.sha256(raw).hexdigest()==q['raw_sha256']
 chunks.append(raw);offset+=len(raw)
raw=b''.join(chunks);whole=same(raw,{k:m['source'][k] for k in ['bytes','sha256','git_blob']})
assert offset==11815226
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 assert len(z.namelist())==121 and len(set(z.namelist()))==121 and z.testzip() is None
 inv=json.loads(z.read('EXACT38_INVENTORY.json'));assert inv['modules']==38 and len(inv['files'])==114
 for p in inv['files']:same(z.read(p['destination']),p)
 for p in inv['metadata']:same(z.read(p['path']),p)
 assert sum(p['bytes'] for p in inv['files'])==36750336
out=ROOT/'REASSEMBLED_EXACT38.zip'
with out.open('xb') as f:f.write(raw)
same(out.read_bytes(),whole)
receipt=dict(schema='p196-exact38-git-transport-reassembly-receipt-v1',status='PASS',manifest=ident(mb),parts=23,remote_literal_readbacks=23,part_files_used='Local byte-identical copies of each complete remote Git readback; all part and complete identities revalidated',canonical_base64=True,complete_zip=whole,zip_members=121,inventory_records=114,source_modules=38,payload_bytes=36750336,metadata_records=6,output=str(out),native_calls=0,original_reacquisitions=0,materializer_executed=False,R95_runtime_compatibility=False,scope='Exact selected bytes delivered. Recipient must bind materialization and runtime separately.')
(ROOT/'REASSEMBLY_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
