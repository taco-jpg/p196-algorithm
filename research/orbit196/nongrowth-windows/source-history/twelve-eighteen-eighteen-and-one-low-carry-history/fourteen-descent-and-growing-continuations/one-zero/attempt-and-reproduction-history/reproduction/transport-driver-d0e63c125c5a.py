#!/usr/bin/env python3
"""Exactly-once opaque transports for two newly compiled owned objects."""
from pathlib import Path
import base64,hashlib,json

BASE=Path(__file__).resolve().parent
OUT=BASE/'opaque-transport001'
CHUNK=1500000
ROLES=[('correlation','gate003/result.json'),('continuation','gate004/result.json')]
def pin(raw):
 return {'blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
def write_json(p,obj):
 raw=(json.dumps(obj,indent=2)+'\n').encode();p.write_bytes(raw);p.chmod(0o444);return pin(raw)
def main():
 assert not OUT.exists(),'Transport directory exists: inspect exact state; never re-encode automatically.'
 OUT.mkdir()
 all_rows=[]
 for role,gatepath in ROLES:
  gate_raw=(BASE/gatepath).read_bytes();gate=json.loads(gate_raw)
  assert gate['status']=='PASSED' and gate['same_object_unchanged'] and gate['input_objects_unchanged']
  module=gate['module'];obj=BASE/'lib'/Path(module.replace('.','/')).with_suffix('.olean')
  raw=obj.read_bytes();assert pin(raw)==gate['object']
  rowdir=OUT/role;rowdir.mkdir()
  intent={'schema':'p196.owned-native-object.encode-intent.v1','owner':'/root/construction','role':role,'module':module,'object':gate['object'],'source':gate['source'],'native_gate':pin(gate_raw),'state':'ENCODE_ONCE_STARTED','object_decodes':0,'compiler_or_checker_invocations':0}
  write_json(rowdir/'intent.json',intent)
  encoded=base64.b64encode(raw)
  parts=[]
  for i,start in enumerate(range(0,len(encoded),CHUNK)):
   part=encoded[start:start+CHUNK];name=f'part{i:03}.b64.txt';p=rowdir/name
   with p.open('xb') as f:f.write(part)
   p.chmod(0o444)
   parts.append({'ordinal':i,'offset':start,'length':len(part),'path':str(p.relative_to(BASE)),'pin':pin(part)})
  assert sum(x['length'] for x in parts)==len(encoded)
  assert pin(obj.read_bytes())==gate['object']
  manifest={**intent,'state':'ENCODE_ONCE_COMPLETE','encoding_calls':1,'encoding':'base64-as-UTF8','chunk_byte_limit':CHUNK,'logical_encoded_text':pin(encoded),'logical_text_standalone_publication':False,'parts':parts,'source_object_unchanged':True,'raw_window_scope':'Only this fresh owned object; no accepted original payload was reopened or decoded.'}
  mp=write_json(rowdir/'manifest.json',manifest)
  all_rows.append({'role':role,'module':module,'manifest':mp,'manifest_path':str((rowdir/'manifest.json').relative_to(BASE)),'object':gate['object'],'native_gate':pin(gate_raw),'source':gate['source'],'part_count':len(parts)})
  del encoded,raw
 index={'schema':'p196.outer-one-zero.two-owned-objects.transport-index.v1','owner':'/root/construction','objects':all_rows,'encoding_calls':2,'object_decodes':0,'new_proof_invocations':0,'bounded_physical_text_only':True,'canonical_adoption':'ROOT_SEPARATE'}
 write_json(OUT/'index.json',index)
 print(json.dumps(index),flush=True)
if __name__=='__main__':main()
