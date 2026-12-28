#!/usr/bin/env python3
"""Encode only the newly closed GrowingZero object, once; no decoder is called."""
from pathlib import Path
import base64,gzip,hashlib,json
B=Path(__file__).resolve().parent
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(p,x):
 with p.open('x') as f:json.dump(x,f,indent=2);f.write('\n')
def main():
 r=json.loads((B/'attempt002/result.json').read_bytes());assert r['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT'
 intent=B/'reports/new-object-encoding-intent.json';save(intent,{'status':'ENCODING_STARTED','source':r['source'],'object':r['object'],'successful_encodings_before':0,'decoder_calls':0})
 raw=(B/'attempt002/candidate.olean').read_bytes();assert pin(raw)==r['object']
 packed=gzip.compress(raw,compresslevel=9,mtime=0);text=base64.b64encode(packed)+b'\n'
 (B/'transports').mkdir(exist_ok=True)
 target=B/'transports/growing-zero-object.gzip.b64'
 with target.open('xb') as f:f.write(text)
 target.chmod(0o444)
 assert target.read_bytes()==text and pin((B/'attempt002/candidate.olean').read_bytes())==r['object']
 receipt={'schema':'p196.orbit.growing-zero.new-object-encoding-receipt.v1','status':'PASS_ENCODED_NEW_OBJECT_ONCE','source':r['source'],'raw_object':r['object'],'physical_transport':pin(text),'compressed_bytes':len(packed),'encoding':'base64(gzip(raw,compresslevel=9,mtime=0))+LF','successful_encoding_operations':1,'object_decode_operations':0,'parent_objects_encoded':0,'native_result':pin((B/'attempt002/result.json').read_bytes()),'encoder':pin(Path(__file__).read_bytes()),'physical_publication':'PENDING'}
 save(B/'reports/new-object-encoding-receipt.json',receipt);print(json.dumps(receipt))
if __name__=='__main__':main()
