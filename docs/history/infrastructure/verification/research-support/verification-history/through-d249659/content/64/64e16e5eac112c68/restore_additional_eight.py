#!/usr/bin/env python3
"""Decode eight existing accepted object carriers into the selected132 store."""
from pathlib import Path
import base64,hashlib,json,re,zlib
D=Path(__file__).resolve().parent
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def exact(b,p):assert pin(b)==normal(p)
def blob(p):
 b=(D/'blobs'/normal(p)['git_blob']).read_bytes();exact(b,p);return b
def write(p,b):
 assert not p.is_symlink() and all(not q.is_symlink() for q in p.parents)
 if p.exists():assert p.read_bytes()==b
 else:
  p.parent.mkdir(parents=True,exist_ok=True)
  with p.open('xb') as f:f.write(b)
def unpack(b,size,wbits):
 d=zlib.decompressobj(wbits);out=d.decompress(b,size+1)
 assert len(out)==size and d.eof and not d.unconsumed_tail and not d.unused_data
 return out
raw=(D/'input/current132_availability.json').read_bytes()
exact(raw,dict(bytes=77882,sha256='7ceb8b37c059cc5193a424e70aaba033f9a45184020a3a45c02193ee542481bb',git_blob='15bcb611df2406339b48fe85561909c5f1fa5cf8'))
I=json.loads(raw);Praw=(D/'input/selected132.json').read_bytes();P=json.loads(Praw)
exact(Praw,I['selected_provider_table'])
B=json.loads((D/'provider_intake124/input/providers.json').read_bytes())
assert len(P['providers'])==132 and len(B['providers'])==124
assert set(P['providers'])-set(B['providers'])=={x['module'] for x in I['additions']}
for n,b in B['providers'].items():assert P['providers'][n]==b
rows=[]
for a in I['additions']:
 n=a['module'];assert a['selected_record']==P['providers'][n]
 source=blob(a['source']);r=a['object_route'];layer={}
 if r['kind']=='physical_git_encoded_blob':
  assert r['codec']=='GZIP_BASE64_LITERAL_ONE_TERMINAL_LF'
  encoded=blob(r['pin']);assert encoded.endswith(b'\n') and encoded.count(b'\n')==1
  compressed=base64.b64decode(encoded[:-1],validate=True);wbits=31
  layer=dict(codec=r['codec'],carrier=normal(r['pin']),encoded=pin(encoded),compressed=pin(compressed))
 elif r['kind']=='physical_git_json_carrier':
  j=json.loads(blob(r['pin']));assert j['schema']==r['schema'] and j['encoding']==r['encoding'] and j['module']==n
  assert normal(j['raw'])==normal(a['object'])
  encoded=j['data'].encode('ascii');exact(encoded,j['encoded'])
  compressed=base64.b64decode(encoded,validate=True);exact(compressed,j['compressed']);wbits=15
  layer=dict(codec=r['encoding'],carrier=normal(r['pin']),encoded=pin(encoded),compressed=pin(compressed))
 else:
  assert r['kind']=='physical_git_descriptor_and_encoded_parts'
  j=json.loads(blob(r['descriptor']))
  assert j['schema']=='p196.original-object-carrier.v1' and j['module']==n and j['codec']==r['codec'] and normal(j['raw'])==normal(a['object'])
  assert j['parts']==r['parts']
  encoded=b''.join(b''.join(blob(p).split()) for p in r['parts'])
  compressed=base64.b64decode(encoded,validate=True);wbits=15
  layer=dict(codec=r['codec'],descriptor=normal(r['descriptor']),parts=r['parts'],observed_encoded=pin(encoded),observed_compressed=pin(compressed),missing_original_intermediate_pins_not_invented=True)
 obj=unpack(compressed,a['object']['bytes'],wbits);exact(obj,a['object'])
 assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',source.decode(),re.M)==a['imports']
 sp=D/'providers/sources'/Path(n.replace('.','/')+'.lean');op=D/'providers/lib'/Path(n.replace('.','/')+'.olean')
 write(sp,source);write(op,obj);exact(sp.read_bytes(),a['source']);exact(op.read_bytes(),a['object'])
 rows.append(dict(module=n,source=dict(path=str(sp),**pin(source)),object=dict(path=str(op),**pin(obj)),transport=layer,original_authority=a['authority'],qualification=a['qualification']))
assert len(rows)==8
full=[]
for n in P['topological_order']:
 row=P['providers'][n];sp=D/'providers/sources'/Path(n.replace('.','/')+'.lean');op=D/'providers/lib'/Path(n.replace('.','/')+'.olean')
 exact(sp.read_bytes(),row['source']);exact(op.read_bytes(),row['object'])
 full.append(dict(module=n,source=dict(path=str(sp),**pin(sp.read_bytes())),object=dict(path=str(op),**pin(op.read_bytes())),imports=row['imports']))
assert len(full)==132
assert len(list((D/'providers/sources').rglob('*.lean')))==len(list((D/'providers/lib').rglob('*.olean')))==132
out=dict(schema='p196.root126.selected132-byte-restoration.v1',status='RESTORED_EXACT132_NO_PROOF_EXECUTION',provider_table=pin(Praw),availability_inventory=pin(raw),base124_result=pin((D/'provider_intake124/input/hosted_provider_restoration.json').read_bytes()),providers=full,additional_eight=rows,original_qualifications_preserved=True,original8810='HOST_LOSS_UNKNOWN_NOT_ACCESSED',v3='NOT_RUN',accepted_provider_builds=0,accepted_provider_replays=0,native_actions=0)
write(D/'restored132_result.json',(json.dumps(out,indent=2)+'\n').encode())
print(json.dumps({'status':out['status'],'provider_count':len(full),'native_actions':0}))

