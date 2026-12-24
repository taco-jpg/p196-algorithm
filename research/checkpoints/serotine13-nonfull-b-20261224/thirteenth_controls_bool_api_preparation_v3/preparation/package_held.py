from pathlib import Path
import gzip,hashlib,io,json,tarfile
R=Path('/workspace/scratch/4b38b451f007');base=R/'nonfull_b_thirteenth_controls_bool_api_v3';gate=base/'gate';ci=base/'ci'
old=R/'nonfull_b_thirteenth_controls_provenance_release_v2'
sha=lambda b:hashlib.sha256(b).hexdigest()
p=json.loads((gate/'pins.json').read_text());assert p['preparation_hold'] is True
r=json.loads((ci/'source_preflight/receipt.json').read_text())
assert r['status']=='SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and r['native_processes_started']==0 and r['pins_sha256']==sha((gate/'pins.json').read_bytes())
files=[]
for name in sorted(list(p['prepared_files'])+['pins.json']):
 raw=(gate/name).read_bytes()
 if name!='pins.json':assert sha(raw)==p['prepared_files'][name]
 files.append(dict(path=name,bytes=len(raw),sha256=sha(raw)))
manifest=dict(schema='p196-r13-thirteenth-controls-bool-api-packet-v3',scope=p['scope'],status='PREPARED_NATIVE_PENDING',files=files)
raw_manifest=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode();(ci/'MANIFEST.json').write_bytes(raw_manifest)
out=io.BytesIO()
with gzip.GzipFile(fileobj=out,mode='wb',mtime=0,filename='') as gz:
 with tarfile.open(fileobj=gz,mode='w') as tar:
  for row in files+[dict(path='MANIFEST.json')]:
   raw=raw_manifest if row['path']=='MANIFEST.json' else (gate/row['path']).read_bytes()
   info=tarfile.TarInfo(row['path']);info.size=len(raw);info.mode=0o644;info.mtime=0;info.uid=info.gid=0;info.uname=info.gname='';tar.addfile(info,io.BytesIO(raw))
archive=out.getvalue();(ci/'packet.tar.gz').write_bytes(archive)
old_record=json.loads((old/'ci/release_binding.json').read_text())
workflow=(old/'ci/serotine13-thirteenth-controls-provenance.yml').read_text()
for before,after in [('Serotine13 thirteenth controls provenance','Serotine13 thirteenth controls Bool API'),('thirteenth-controls-provenance','thirteenth-controls-bool-api'),('thirteenth_controls_provenance_v2','thirteenth_controls_bool_api_v3'),(old_record['archive_sha256'],sha(archive)),(old_record['manifest_sha256'],sha(raw_manifest)),('archive.stat().st_size == '+str(old_record['archive_bytes']),'archive.stat().st_size == '+str(len(archive)))]:
 assert before in workflow,before;workflow=workflow.replace(before,after)
(ci/'serotine13-thirteenth-controls-bool-api.yml.txt').write_text(workflow)
record=dict(status='HELD_TWO_PROOF_FRAGMENT_REPAIRS_NATIVE_PENDING',scope=[13,54],archive_bytes=len(archive),archive_sha256=sha(archive),manifest_sha256=sha(raw_manifest),members=len(files)+1,prepared_files=len(p['prepared_files']),pins_sha256=sha((gate/'pins.json').read_bytes()),runner_sha256=sha((gate/'runner.py').read_bytes()),workflow_sha256=sha(workflow.encode()),current_accepted_closure=[91,61,0],new_native_processes=0,ref_mutations=0)
(ci/'package_receipt.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record))
