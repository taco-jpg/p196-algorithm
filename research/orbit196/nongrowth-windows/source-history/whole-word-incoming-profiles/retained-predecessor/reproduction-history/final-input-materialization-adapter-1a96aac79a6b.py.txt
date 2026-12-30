#!/usr/bin/env python3
"""Materialize four exact existing import pairs in a new recovered workspace.
No parent proof is compiled or replayed. Two new transport materializations
reuse published opaque packets; original verification windows stay closed.
"""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,re,shutil,time
B=Path(__file__).resolve().parent
C=json.loads((B/'reports/import-closure.json').read_text())
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def checked(b,p):
 assert pin(b)==p,(pin(b),p)
 return b
def save(p,x):
 with p.open('x') as f:json.dump(x,f,indent=2);f.write('\n')
def sha_file(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for chunk in iter(lambda:f.read(1048576),b''):h.update(chunk)
 return h.hexdigest()
def main():
 intent=B/'reports/restoration-intent001.json'
 save(intent,{'status':'STARTED_FRESH_FOUR_PAIR_RESTORATION','candidate_processes':0,'parent_rebuilds':0,'parent_replays':0,'original_raw_windows_reopened':False})
 records=[];decodes=0
 packets={
  'P196.Actual196OneGrowthFirstHitNine':('nine6-object.gzip.b64',{'blob':'555e469e42cdcca9e53fe1618912a19f5f8ee210','sha256':'497b83272f4eca011097a070c181e4f77cee077aeb9b9e4e3d1e6804918d9495','bytes':496305}),
  'P196.Actual196OneGrowthFirstHitWord':('word7-object.gzip.b64',{'blob':'2f6d0bcb8f41a467d426d3347e0f8c081471ecb2','sha256':'d48e810226868d986725da5d1e0279696719efd3cfcb4a3990ad7e48c8d988ff','bytes':583089})
 }
 durable=Path('/workspace/scratch/p196-manager365-native-recovery/exact38')
 for index,row in enumerate(C['rows']):
  name=row['module'];rel=name.replace('.','/')
  source=Path(row['source_path']);obj=Path(row['object_path'])
  source.parent.mkdir(parents=True,exist_ok=True);obj.parent.mkdir(parents=True,exist_ok=True)
  if index<2:
   origin_s=durable/'sources'/(rel+'.lean');origin_o=durable/'objects'/(rel+'.olean')
   sb=checked(origin_s.read_bytes(),row['source']);ob=checked(origin_o.read_bytes(),row['object'])
   assert not source.exists() and not obj.exists()
   source.write_bytes(sb);obj.write_bytes(ob)
   origin={'method':'COPY_EXACT_SURVIVING_DURABLE_PAIR','source':str(origin_s),'object':str(origin_o)}
  else:
   checked(source.read_bytes(),row['source']);packet_name,packet_pin=packets[name]
   text=checked((B/'transports'/packet_name).read_bytes(),packet_pin)
   assert text.endswith(b'\n') and not obj.exists()
   compressed=base64.b64decode(text[:-1],validate=True)
   with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as f:
    ob=f.read(row['object']['bytes']+1)
    assert len(ob)==row['object']['bytes'] and f.read(1)==b''
   checked(ob,row['object']);obj.write_bytes(ob);decodes+=1
   origin={'method':'FRESH_MATERIALIZATION_OF_EXISTING_PUBLISHED_OPAQUE_OBJECT','transport':packet_pin,'decoded_once_this_recovery':True}
  source.chmod(0o444);obj.chmod(0o444)
  checked(source.read_bytes(),row['source']);checked(obj.read_bytes(),row['object'])
  assert re.findall(r'^import\s+([A-Za-z0-9_.]+)\s*$',source.read_text(),re.M)==row['imports']
  records.append({'module':name,'source':row['source'],'object':row['object'],'source_path':str(source),'object_path':str(obj),'origin':origin})
 for key in ('compiler','checker'):
  assert sha_file(Path(C[key]['path']))==C[key]['sha256']
 checked((B/'sources/P196/Actual196OneGrowthFirstHitPreimage.lean').read_bytes(),C['candidate_source'])
 report={'schema':'p196.orbit.preimage.recovered153-materialization.v1','status':'PASS_EXACT_EXISTING_FOUR_PAIRS_NO_NEW_PARENT_PROOF','closure':pin((B/'reports/import-closure.json').read_bytes()),'source':C['candidate_source'],'driver':pin((B/'run_gate.py').read_bytes()),'adapter':pin(Path(__file__).read_bytes()),'rows':records,'pairs':len(records),'members':2*len(records),'source_bytes':sum(r['source']['bytes'] for r in records),'object_bytes':sum(r['object']['bytes'] for r in records),'new_recovery_transport_materializations':decodes,'old_exporter_decodes':0,'parent_rebuilds':0,'parent_replays':0,'candidate_proof_invocations':0,'original_raw_verification_windows_reopened':False,'compiler':C['compiler'],'checker':C['checker'],'runtime_hashes_checked':True,'candidate_status':'UNEXECUTED'}
 save(B/'reports/restoration-result001.json',report)
 print(json.dumps({k:report[k] for k in ('status','pairs','members','source_bytes','object_bytes','new_recovery_transport_materializations','candidate_proof_invocations')}),flush=True)
if __name__=='__main__':main()
