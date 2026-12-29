#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,gzip,base64
B=Path('/dev/shm/p196_2fda_native149/recovered155-orbit-growing-nine-profiles')
D=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-growing-nine-profiles155')
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def js(x):return (json.dumps(x,indent=2)+'\n').encode()
def write(p,b):
 if p.exists():assert p.read_bytes()==b,p
 else:p.write_bytes(b)
 return pin(b)
native=json.loads((B/'attempt002/result.json').read_text())
assert native['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT'
assert native['same_object_unchanged'] and native['inputs_unchanged']
intent=D/'object-encode-start.json'
assert not intent.exists(),'New candidate encoding already started; reuse or resolve its existing output.'
obj=(B/'attempt002/candidate.olean').read_bytes();assert pin(obj)==native['object']
write(intent,js({'schema':'Orbit.GrowingNineProfiles.OnceOnlyEncodingIntent.v1','source':native['source'],'raw_object':native['object'],'new_object_encodings':1,'old_objects_encoded':0,'decodes':0}))
compressed=gzip.compress(obj,compresslevel=9,mtime=0);text=base64.b64encode(compressed).decode()+'\n'
raw=text.encode();logical=pin(raw);parts=[]
if len(raw)<=1800000:
 p=D/'new-object.gzip.b64';write(p,raw);parts=[{'path':p.name,**logical,'format':'ASCII_BASE64_WITH_FINAL_LF'}]
else:
 for i,start in enumerate(range(0,len(text),1200000)):
  p=D/('new-object-part-'+str(i)+'.json');part=js({'offset':start,'text':text[start:start+1200000]})
  parts.append({'path':p.name,**write(p,part),'format':'JSON_LITERAL_STRING','offset':start,'characters':len(text[start:start+1200000])})
manifest={'schema':'Orbit.GrowingNineProfiles.OnceOnlyObjectTransport.v1','status':'ENCODED_ONCE_NEW_OBJECT_ONLY','module':native['module'],'source':native['source'],'raw_object':native['object'],'native_gate':pin((B/'attempt002/result.json').read_bytes()),'codec':'gzip(level=9,mtime=0) then base64 ASCII plus LF','compressed_bytes':len(compressed),'logical_encoded_text':logical,'literal_parts':parts,'logical_transport_only':len(raw)>1800000,'encode_invocations':1,'decode_invocations':0,'prior_object_codec_invocations':0}
write(D/'object-transport-manifest.json',js(manifest))
for attempt,names in [('attempt001',['plan.json','result.json','strict.json','strict.log']),('attempt002',['plan.json','result.json','strict.json','strict.log','official-replay.json','official-replay.log','imported-axioms.json','imported-axioms.log','ImportedAudit.lean'])]:
 for n in names:
  write(D/(attempt+'-'+n),(B/attempt/n).read_bytes())
print(json.dumps({'transport':pin(js(manifest)),'object':native['object'],'gate':pin((B/'attempt002/result.json').read_bytes()),'parts':parts}))
