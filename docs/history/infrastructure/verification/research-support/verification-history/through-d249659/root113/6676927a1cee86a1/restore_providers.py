#!/usr/bin/env python3
"""Decode only existing accepted source/object carriers; never build or replay a provider."""
from pathlib import Path
import base64,gzip,hashlib,io,json,re,stat,zipfile,zlib
from io_exact import artifact_zip,blob,exact,normal,pin,relative,write_new
D=Path(__file__).resolve().parent;p=json.loads((D/'activation_policy.json').read_bytes())
W=Path(p['workspace']);H=Path(p['custody_root']);cache=H/'blobs';dest=H/'providers'
raw=(D/'provider_custody_inventory.json').read_bytes();exact(raw,p['provider_inventory'])
I=json.loads(raw);P=json.loads((W/'input/providers.json').read_bytes())
exact((W/'input/providers.json').read_bytes(),I['selected_ledger'])
assert len(I['providers'])==I['provider_count']==124 and I['missing_physical_routes']==[]
assert I['topological_order']==P['topological_order']
assert all(x['selected_record']==P['providers'][n] for n,x in I['providers'].items())
assert I['limits']==P['limits'] and I['runtime']==P['runtime'] and I['allowed_axioms']==P['allowed_axioms']
assert not dest.exists();dest.mkdir(mode=0o700)
physical=[]
for row in I['physical_git_inputs']:
 b=blob(row['pin'],cache);physical.append(dict(pin=pin(b),roles=row['roles']))
zips={}
for key,a in I['archives'].items():
 if a['kind']=='github_actions_artifact_zip':
  spec=dict(id=a['artifact_id'],run_id=a['run_id'],name=a['name'],bytes=a['bytes'],sha256=a['sha256'])
  zips[key]=zipfile.ZipFile(artifact_zip(spec,H/'artifacts'))
 else:
  assert a['kind']=='complete_accepted_zip'
  blob(a['descriptor'],cache);blob(a['acceptance_index'],cache)
  encoded=b''.join(b''.join(blob(x['pin'],cache).split()) for x in a['parts'])
  data=base64.b64decode(encoded,validate=True);exact(data,a['archive'])
  path=H/'artifacts'/(key+'.accepted.zip');write_new(path,data);zips[key]=zipfile.ZipFile(path)
 for z in [zips[key]]:
  names=[m.filename for m in z.infolist()];assert len(names)==len(set(names))
def member(z,t,raw_pin):
 names=z.namelist();name=t['member']
 if name not in names:
  name=t.get('alternate_member');assert name and name in names,'Exact recorded archive member unavailable'
 relative(name);info=z.getinfo(name);assert not info.is_dir() and not stat.S_ISLNK(info.external_attr>>16) and info.file_size==raw_pin['bytes']
 b=z.read(info);exact(b,raw_pin);return b,dict(archive=t['archive'],observed_member=name,zip_crc=info.CRC)
def unpack(data,wbits,size):
 if wbits==31:
  with gzip.GzipFile(fileobj=io.BytesIO(data)) as f:
   out=f.read(size+1);assert len(out)==size and f.read(1)==b''
  return out
 d=zlib.decompressobj(wbits);out=d.decompress(data,size+1)
 assert len(out)==size and d.eof and not d.unused_data and not d.unconsumed_tail,'Exact compressed member differs'
 return out
def historical(t,selected,source_pin):
 chunks=[blob(x,cache) for x in t['physical']];codec=t['codec'];embedded=None
 if codec=='json-zlib-base64-file':
  assert len(chunks)==1;j=json.loads(chunks[0]);embedded=j['files'][t['member']]
  assert embedded['encoding']=='zlib+base64' and embedded['bytes']==selected['bytes'] and embedded['sha256']==selected['sha256']
  encoded=embedded['data'].encode('ascii');compressed=base64.b64decode(encoded,validate=True);wbits=15
 elif codec=='json-zlib-base64-payload':
  assert len(chunks)==1;j=json.loads(chunks[0])
  assert j['schema']=='p196.native-olean-transport.v1' and j['compression']=='zlib' and j['encoding']=='base64'
  assert normal(j['raw'])==normal(selected) and normal(j['source'])==normal(source_pin)
  encoded=j['payload'].encode('ascii');exact(encoded,j['encoded'])
  compressed=base64.b64decode(encoded,validate=True);exact(compressed,j['compressed']);wbits=15
 else:
  assert codec in ('base64-gzip','concat-base64-gzip')
  if codec=='base64-gzip':assert len(chunks)==1
  encoded=b''.join(b''.join(x.split()) for x in chunks)
  compressed=base64.b64decode(encoded,validate=True);wbits=31
 if t.get('encoded') is not None:exact(encoded,t['encoded'])
 if t.get('encoded_sha256') is not None:assert hashlib.sha256(encoded).hexdigest()==t['encoded_sha256']
 if t.get('encoded_bytes') is not None:assert len(encoded)==t['encoded_bytes']
 if t.get('compressed') is not None:exact(compressed,t['compressed'])
 b=unpack(compressed,wbits,selected['bytes']);exact(b,selected)
 return b,dict(codec=codec,physical=t['physical'],observed_encoded=pin(encoded),observed_compressed=pin(compressed),missing_original_intermediate_pins_not_invented=True)
rows=[]
try:
 for n in I['topological_order']:
  row=I['providers'][n];observed={}
  for kind in ('source','object'):
   t=row[kind+'_transport'];wanted=row['raw_'+kind];assert normal(wanted)==normal(P['providers'][n][kind])
   if t['kind']=='git_utf8_blob':
    b=blob(t['physical'],cache);layer=dict(physical=t['physical'])
   elif t['kind'] in ('actions_artifact_member','accepted_zip_member'):b,layer=member(zips[t['archive']],t,wanted)
   else:
    assert t['kind']=='historical_encoded_object' and kind=='object'
    b,layer=historical(t,wanted,row['raw_source'])
   exact(b,wanted)
   rel=('sources/' if kind=='source' else 'lib/')+n.replace('.','/')+('.lean' if kind=='source' else '.olean')
   write_new(dest/rel,b);exact((dest/rel).read_bytes(),wanted)
   if kind=='source':assert re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',b.decode(),re.M)==row['imports']
   observed[kind]=dict(path=str(dest/rel),raw=pin(b),actual_transport=layer)
  rows.append(dict(module=n,source=observed['source'],object=observed['object'],imports=row['imports'],original_authority=row['original_authority']))
finally:
 for z in zips.values():z.close()
assert len(rows)==124 and len(list((dest/'sources').rglob('*.lean')))==len(list((dest/'lib').rglob('*.olean')))==124
result=dict(schema='p196.two-independent.actual-provider-restoration.v1',status='RESTORED_EXACT124_WITH_NO_PROOF_EXECUTION',inventory=pin(raw),providers=rows,physical_git_inputs=physical,original_qualifications=I['qualifications'],original8810_status='HOST_LOSS_UNKNOWN_NOT_ACCESSED',accepted_provider_compilations=0,accepted_provider_replays=0,native_actions=0)
(W/'input/hosted_provider_restoration.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'providers':len(rows),'native_actions':0}))
