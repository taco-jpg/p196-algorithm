#!/usr/bin/env python3
"""One-time transport encoding of the newly completed gate021 object only."""
from pathlib import Path
import base64,gzip,hashlib,json,os
BASE=Path('/workspace/scratch/p196-manager365-native-recovery/recovered158-construction')
GATE=BASE/'gates/gate021'
OUT=BASE/'cp158-nine-sixteen-continuation/transport'
EXPECTED_GATE={'blob':'f78ea4f5fa96750423027a5663d86ddcaef17130','sha256':'fce34e22575f6928e8ba265dc4abfb177bf9ca848dc91640d4bf6b9b134c75f5','bytes':13083}
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(b)
 p.chmod(0o444)
 assert p.read_bytes()==b
 return pin(b)
def save(name,x):return put(OUT/name,(json.dumps(x,indent=2)+'\n').encode())
def main():
 gate_raw=(GATE/'result.json').read_bytes()
 assert pin(gate_raw)==EXPECTED_GATE
 gate=json.loads(gate_raw)
 assert gate['status']=='PASSED' and gate['audited_public_theorems']==22
 assert not OUT.exists()
 OUT.mkdir(parents=True)
 obj=GATE/(gate['module'].split('.')[-1]+'.olean')
 intent={'schema':'p196.construction.new-object.encoding-intent.v1','module':gate['module'],'object':gate['object'],'native_gate':EXPECTED_GATE,'source':gate['source'],'object_path':str(obj),'codec':'gzip9-mtime0+base64-with-final-LF','attempt':1,'parent_objects_encoded':0,'prior_object_transports_reencoded':0}
 ip=save('encoding-intent.json',intent)
 raw=obj.read_bytes()
 assert pin(raw)==gate['object']
 packed=gzip.compress(raw,compresslevel=9,mtime=0)
 text=base64.b64encode(packed).decode('ascii')+'\n'
 parts=[];limit=1500000
 for i,start in enumerate(range(0,len(text),limit)):
  b=text[start:start+limit].encode('ascii')
  name='object.part-%04d.b64'%i
  parts.append({'index':i,'offset':start,'filename':name,**put(OUT/name,b)})
 manifest={'schema':'p196.construction.gate021.opaque-object-transport.v1','module':gate['module'],'source':gate['source'],'object':gate['object'],'native_gate':EXPECTED_GATE,'codec':'gzip9-mtime0+base64-with-final-LF','compressed':pin(packed),'encoded_text':pin(text.encode('ascii')),'parts':parts,'encoding_intent':ip,'raw_encodings':1,'parent_codecs':0,'raw_object_decodes':0,'publication':'PENDING_AT_CREATION'}
 mp=save('manifest.json',manifest)
 receipt={'schema':'p196.construction.new-object.encoding-receipt.v1','status':'COMPLETE','module':gate['module'],'native_gate':EXPECTED_GATE,'object':gate['object'],'encoding_intent':ip,'manifest':mp,'parts':parts,'raw_encodings':1,'parent_codecs':0,'raw_object_decodes':0}
 rp=save('receipt.json',receipt)
 print(json.dumps({'manifest':mp,'receipt':rp,'parts':parts,'raw_encodings':1,'raw_object_decodes':0}),flush=True)
if __name__=='__main__':main()
