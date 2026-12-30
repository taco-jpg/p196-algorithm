import json,hashlib,base64,gzip,zlib,os,sys
from pathlib import Path
B=Path(__file__).resolve().parent
def ident(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def same(a,b):return all(a[k]==b[k] for k in ('bytes','sha256','git_blob'))
spec=json.loads((B/'RESTORATION_SPEC.json').read_text());short=sys.argv[1]
meta=json.loads((B/(short+'.selected.json')).read_text())
module='P196.Direct196Nongrowth.'+short
provider=next(x for x in spec['modules'] if x['module']==module)
seen=[]
for rec in meta['records']:
 expected=rec['expected'];assert expected in provider['records'] and expected['extension'] in ['olean','ilean']
 text=''.join((B/p).read_text().strip() for p in rec['transport_parts'])
 encoded=base64.b64decode(text,validate=True)
 assert base64.b64encode(encoded).decode()==text
 if rec.get('compressed_identity'):assert same(ident(encoded),rec['compressed_identity'])
 enc=rec['encoding']
 raw=gzip.decompress(encoded) if enc=='gzip+base64' else zlib.decompress(encoded) if enc in ['zlib+base64','base64+zlib'] else encoded if enc=='base64' else None
 assert raw is not None and same(ident(raw),expected)
 p=B/'providers'/Path(module.replace('.','/')+'.'+expected['extension']);p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==raw
 else:
  with p.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
 seen.append({'path':str(p),'identity':ident(p.read_bytes()),'encoding':enc,'carrier':meta['carrier'],'accepted_admission':provider['admission']})
assert len(seen)==2
source=next(x for x in provider['records'] if x['extension']=='lean')
src=B/'providers'/Path(module.replace('.','/')+'.lean');assert same(ident(src.read_bytes()),source)
report={'schema':'P196_EXACT_ACCEPTED_PROVIDER_RESTORED_248','module':module,'source':{'path':str(src),'identity':ident(src.read_bytes())},'products':seen,'native_calls':0,'provider_proof_calls':0,'proof_replay_calls':0,'carrier_payload_original_bytes_unchanged':True,'transport':'Base64 was split into bounded local text chunks; decoded compressed and raw byte identities checked before exclusive writes.'}
out=B/(short+'.restoration.json');raw=json.dumps(report,indent=2)+'\n'
with out.open('x') as f:f.write(raw)
print(json.dumps({'module':module,'status':'EXACT_ACCEPTED_BYTES_RESTORED','report':ident(raw.encode()),'native_calls':0}))
