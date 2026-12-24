from pathlib import Path
import gzip,hashlib,io,json,tarfile
R=Path('/workspace/scratch/4b38b451f007')
base=R/'nonfull_b_thirteenth_controls_provenance_v2';gate=base/'gate';ci=base/'ci'
old=R/'nonfull_b_thirteenth_controls_release_v1'
sha=lambda b:hashlib.sha256(b).hexdigest()
p=json.loads((gate/'pins.json').read_text())
assert p['preparation_hold'] is True and len(p['modules'])==13
receipt=json.loads((ci/'source_preflight/receipt.json').read_text())
assert receipt['status']=='SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and receipt['native_processes_started']==0
assert receipt['pins_sha256']==sha((gate/'pins.json').read_bytes())
files=[]
for name in sorted(list(p['prepared_files'])+['pins.json']):
 b=(gate/name).read_bytes()
 if name!='pins.json':assert sha(b)==p['prepared_files'][name]
 files.append(dict(path=name,bytes=len(b),sha256=sha(b)))
manifest=dict(schema='p196-r13-thirteenth-controls-provenance-packet-v2',scope=p['scope'],status='PREPARED_NATIVE_PENDING',files=files)
raw=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode()
(ci/'MANIFEST.json').write_bytes(raw)
out=io.BytesIO()
with gzip.GzipFile(fileobj=out,mode='wb',mtime=0,filename='') as gz:
 with tarfile.open(fileobj=gz,mode='w') as t:
  for row in files+[dict(path='MANIFEST.json')]:
   b=raw if row['path']=='MANIFEST.json' else (gate/row['path']).read_bytes()
   info=tarfile.TarInfo(row['path']);info.size=len(b);info.mode=0o644;info.mtime=0;info.uid=info.gid=0;info.uname=info.gname='';t.addfile(info,io.BytesIO(b))
archive=out.getvalue();(ci/'packet.tar.gz').write_bytes(archive)
wf=(old/'ci/serotine13-thirteenth-controls.yml').read_text()
changes=[('Serotine13 thirteenth controls','Serotine13 thirteenth controls provenance'),
('thirteenth-controls','thirteenth-controls-provenance'),
('thirteenth_controls_hosted_v1','thirteenth_controls_provenance_v2'),
('5d23e88a3de3929aee55fc5bdb45dd1c4e2eafc3419fc3d161fab25f8f9d6bfe',sha(archive)),
('4e9bb100b239a56a1a2e5d516d27ee54b47254f912827f722fc86cb10a6dc7fd',sha(raw)),
('archive.stat().st_size == 130594','archive.stat().st_size == '+str(len(archive)))]
for a,b in changes:assert a in wf,a;wf=wf.replace(a,b)
(ci/'serotine13-thirteenth-controls-provenance.yml.txt').write_text(wf)
record=dict(status='HELD_PROVENANCE_ONLY_REPAIR_NATIVE_PENDING',archive_bytes=len(archive),archive_sha256=sha(archive),manifest_sha256=sha(raw),members=len(files)+1,prepared_files=len(p['prepared_files']),pins_sha256=sha((gate/'pins.json').read_bytes()),runner_sha256=sha((gate/'runner.py').read_bytes()),objects_helper_sha256=sha((gate/'accepted_objects.py').read_bytes()),research_helper_sha256=sha((gate/'accepted_research.py').read_bytes()),workflow_sha256=sha(wf.encode()),scope=[13,54],current_accepted_closure=[91,61,0],provenance_only_rows=2,new_native_processes=0,ref_mutations=0)
(ci/'package_receipt.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
