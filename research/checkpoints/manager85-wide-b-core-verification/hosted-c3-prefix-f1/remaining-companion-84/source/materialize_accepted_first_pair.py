"""Decode only the two hash-pinned original accepted-first files; no native or network calls."""
import argparse,base64,gzip,hashlib,json
from io import BytesIO
from pathlib import Path
def main():
 p=argparse.ArgumentParser();p.add_argument('--carrier',type=Path,required=True)
 p.add_argument('--expected-carrier',required=True);p.add_argument('--expected-carrier-bytes',type=int,required=True)
 p.add_argument('--destination',type=Path,required=True);p.add_argument('--receipt',type=Path,required=True)
 a=p.parse_args()
 def need(ok,msg):
  if not ok:raise ValueError(msg)
 def sha(b):return hashlib.sha256(b).hexdigest()
 need(0<a.expected_carrier_bytes<=16777216,'Bounded exact original-pair carrier required')
 need(a.carrier.is_file() and not a.carrier.is_symlink(),'Regular original carrier required')
 with a.carrier.open('rb') as f:raw=f.read(a.expected_carrier_bytes+1)
 need(len(raw)==a.expected_carrier_bytes and sha(raw)==a.expected_carrier,'Exact original-pair carrier changed')
 c=json.loads(raw);stem='lean/P196Research82/BWideCThreeNewTerminalAncestry'
 expected={stem+'.lean':(143889,'ae70bd7d34aeb8f191bb192da6b5fd1d2c5f1486237bf589c46e6607ea6b9f32'),
           stem+'.olean':(8129992,'b0a26581b05ee70a1c00bf57fa7f27571898e6753bb917ecbf02ad4eab4c65b4')}
 need(c['schema']=='manager181-prefix84-accepted-first-original-pair-carrier-v1'
      and c['status']=='COMPLETE_CHECKED_FIRST_ORIGINAL_BYTES_NO_NEW_PROOF'
      and c['checked_acceptance_event']==8260 and c['native_calls']==0
      and len(c['files'])==2 and {r['path'] for r in c['files']}==set(expected),'Wrong exact accepted-first carrier')
 need(not a.destination.exists() and not a.destination.is_symlink() and not a.receipt.exists(),'Fresh pair destination and receipt required')
 decoded=[]
 for r in c['files']:
  n,pin=expected[r['path']]
  need(r['bytes']==n and r['sha256']==pin and r['encoding']=='gzip+base64','Original first pair binding changed')
  b=base64.b64decode(r['content'],validate=True)
  need(len(b)==r['encoded_bytes'] and sha(b)==r['encoded_sha256'],'Compressed original bytes changed')
  with gzip.GzipFile(fileobj=BytesIO(b),mode='rb') as f:
   data=f.read(n+1);need(len(data)==n and f.read(1)==b'','Bounded original decompression differs')
  need(sha(data)==pin,'Decoded original source/object changed');decoded.append((r['path'],data))
 a.destination.mkdir(parents=True);rows=[]
 for name,b in decoded:
  path=a.destination/name;path.parent.mkdir(parents=True,exist_ok=True)
  with path.open('xb') as f:f.write(b)
  need(path.read_bytes()==b,'Original pair destination readback differs')
  rows.append({'path':name,'bytes':len(b),'sha256':sha(b)})
 out={'schema':'manager181-prefix84-original-first-pair-materialization-v1',
      'status':'EXACT_ORIGINAL_FIRST_PAIR_MATERIALIZED_NO_NATIVE','files':rows,
      'carrier_bytes':len(raw),'carrier_sha256':sha(raw),'destination':str(a.destination.resolve()),
      'checked_acceptance_event':8260,'native_calls':0,'new_proof_acceptance':False}
 body=(json.dumps(out,sort_keys=True,indent=2)+'\n').encode();a.receipt.parent.mkdir(parents=True,exist_ok=True)
 with a.receipt.open('xb') as f:f.write(body)
 print(json.dumps({'status':out['status'],'bytes':len(body),'sha256':sha(body),'receipt':str(a.receipt)},sort_keys=True),flush=True)
 return 0
if __name__=='__main__':raise SystemExit(main())
