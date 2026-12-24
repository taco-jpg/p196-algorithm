#!/usr/bin/env python3
"""Package exact accepted missing bytes. No native execution."""
import argparse,base64,gzip,hashlib,io,tarfile
from common import *
def main():
 p=argparse.ArgumentParser();p.add_argument('--output',type=Path,required=True);a=p.parse_args()
 out=a.output;assert not out.exists();out.mkdir(parents=True)
 rows=read_json(CONTROL/'input_inventory.json')['missing_publication_files']
 assert len(rows)==18 and sum(x['bytes'] for x in rows)==12623815
 payload={};entries=[]
 for i,pin in enumerate(rows):
  source=checked(pin);raw=source.read_bytes();checked(pin);name=source.name
  if name.endswith('.lean'):name+='.txt'
  if name.endswith('.olean'):name+='.bin'
  member='files/'+str(i).zfill(3)+'/'+name;payload[member]=raw
  entries.append({'member':member,**{k:pin[k] for k in ['path','sha256','bytes']}})
 maps={}
 for rel in ['trace_binding/dependencies/saved_trace_access_reuse.json','complete_interface/dependencies/global_owner_reuse.json','complete_interface/dependencies/rup_sequence_reuse.json']:maps[rel]=info(BASE/rel)
 manifest={'schema':'p196-root23-hosted-supplemental-inputs-v1','status':'EXISTING_ACCEPTED_BYTES_AND_SOURCE_REVIEWS_ONLY','files':entries,'input_inventory_sha256':sha(CONTROL/'input_inventory.json'),'accepted_provenance_maps':maps,'new_compilations':0,'new_replays':0,'target_acceptances':0,'scope':'Eight already accepted owner source/object pairs and two source-only reviews; original captured receipts remain in pinned checkpoints.'}
 payload['INPUTS.json']=json_bytes(manifest)
 archive=out/'complete-interface-supplemental-inputs.tar.gz'
 with archive.open('xb') as f:
  with gzip.GzipFile(fileobj=f,mode='wb',filename='',mtime=0,compresslevel=9) as gz:
   with tarfile.open(fileobj=gz,mode='w',format=tarfile.PAX_FORMAT) as tar:
    for name,raw in sorted(payload.items()):
     m=tarfile.TarInfo(name);m.size=len(raw);m.mode=0o644;m.uid=m.gid=m.mtime=0;m.uname=m.gname='';tar.addfile(m,io.BytesIO(raw))
 with tarfile.open(archive) as tar:
  assert sorted(tar.getnames())==sorted(payload)
  for m in tar:assert m.isfile() and tar.extractfile(m).read()==payload[m.name]
 for pin in rows:checked(pin)
 (out/'INPUTS.json').write_bytes(payload['INPUTS.json'])
 raw=archive.read_bytes();b64=out/(archive.name+'.b64');b64.write_bytes(base64.b64encode(raw))
 transfer={'archive_path':str(archive),'archive_bytes':len(raw),'archive_sha256':sha(archive),'archive_git_blob_sha':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'base64_path':str(b64),'base64_chars':b64.stat().st_size,'manifest_path':str(out/'INPUTS.json'),'manifest_sha256':sha(out/'INPUTS.json'),'files':len(entries),'tar_members':len(payload),'input_bytes':sum(x['bytes'] for x in rows),'verification':'ALL_MEMBERS_EXACT_AND_ORIGINAL_BYTES_STABLE','new_native_calls':0}
 save(out/'transfer.json',transfer);print(json.dumps(transfer,sort_keys=True))
if __name__=='__main__':main()
