from pathlib import Path
import gzip,hashlib,io,json,tarfile
R=Path('/workspace/scratch/4b38b451f007');base=R/'nonfull_b_thirteenth_controls_hosted_v1';gate=base/'gate';ci=base/'ci'
sha=lambda b:hashlib.sha256(b).hexdigest()
p=json.loads((gate/'pins.json').read_text())
assert p['preparation_hold'] and p['module_count']==13
files=[]
for name in sorted(list(p['prepared_files'])+['pins.json']):
 b=(gate/name).read_bytes()
 if name!='pins.json':assert sha(b)==p['prepared_files'][name]
 files.append(dict(path=name,bytes=len(b),sha256=sha(b)))
manifest=dict(schema='p196-r13-thirteenth-controls-held-v1',scope=p['scope'],status='HELD_COMPLETE_BINDINGS_NATIVE_PENDING',files=files)
raw_manifest=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode();(ci/'MANIFEST.json').write_bytes(raw_manifest)
out=io.BytesIO()
with gzip.GzipFile(fileobj=out,mode='wb',mtime=0,filename='') as gz:
 with tarfile.open(fileobj=gz,mode='w') as t:
  for row in files+[dict(path='MANIFEST.json')]:
   b=raw_manifest if row['path']=='MANIFEST.json' else (gate/row['path']).read_bytes()
   info=tarfile.TarInfo(row['path']);info.size=len(b);info.mode=0o644;info.mtime=0;info.uid=info.gid=0;info.uname=info.gname='';t.addfile(info,io.BytesIO(b))
archive=out.getvalue();(ci/'packet.tar.gz').write_bytes(archive)
oldbase=R/'nonfull_b_twelfth_boundary_final_release_v3/ci'
old=json.loads((oldbase/'release_binding.json').read_text())
wf=(oldbase/'serotine13-twelfth-boundary-final.yml').read_text()
changes=[('Serotine13 twelfth boundary final','Serotine13 thirteenth controls'),
('twelfth-boundary-final','thirteenth-controls'),
('twelfth_boundary_final_v3','thirteenth_controls_hosted_v1'),
('Verify three remaining modules 和 18 public endpoints','Verify thirteen new modules 和 54 public endpoints'),
(old['archive_sha256'],sha(archive)),(old['manifest_sha256'],sha(raw_manifest)),
('archive.stat().st_size == '+str(old['archive_bytes']),'archive.stat().st_size == '+str(len(archive)))]
for a,b in changes:assert a in wf;wf=wf.replace(a,b)
(ci/'serotine13-thirteenth-controls.yml.txt').write_text(wf)
receipt=dict(archive_bytes=len(archive),archive_sha256=sha(archive),manifest_sha256=sha(raw_manifest),members=len(files)+1,pins_sha256=sha((gate/'pins.json').read_bytes()),runner_sha256=sha((gate/'runner.py').read_bytes()),workflow_sha256=sha(wf.encode()),scope=[13,54],native_processes_started=0,ref_mutations=0)
(ci/'package_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
