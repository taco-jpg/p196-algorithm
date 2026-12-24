from pathlib import Path
import argparse,copy,gzip,hashlib,io,json,shutil,tarfile
parser=argparse.ArgumentParser()
parser.add_argument('--review',required=True)
parser.add_argument('--review-sha256',required=True)
parser.add_argument('--held-commit',required=True)
args=parser.parse_args()
R=Path('/workspace/scratch/4b38b451f007')
held=R/'nonfull_b_thirteenth_controls_canonical_residue_v4_complete'
base=R/'nonfull_b_thirteenth_controls_canonical_residue_release_v4_complete'
assert not base.exists(), 'preserve any previous release without overwrite'
review=Path(args.review);review_raw=review.read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(review_raw)==args.review_sha256
gate=base/'gate';ci=base/'ci';gate.mkdir(parents=True);ci.mkdir()
oldpins=json.loads((held/'gate/pins.json').read_text())
assert oldpins['preparation_hold'] is True
for name,identity in oldpins['prepared_files'].items():
 raw=(held/'gate'/name).read_bytes();assert sha(raw)==identity
 dest=gate/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
p=copy.deepcopy(oldpins);p['preparation_hold']=False
assert [k for k in p if p[k]!=oldpins[k]]==['preparation_hold']
(gate/'pins.json').write_text(json.dumps(p,indent=2,sort_keys=True)+'\n')
files=[]
for name in sorted(list(p['prepared_files'])+['pins.json']):
 raw=(gate/name).read_bytes()
 files.append(dict(path=name,bytes=len(raw),sha256=sha(raw)))
manifest=dict(schema='p196-r13-thirteenth-controls-canonical-residue-packet-v4',scope=p['scope'],status='PREPARED_NATIVE_PENDING',files=files)
manifest_raw=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode()
(ci/'MANIFEST.json').write_bytes(manifest_raw)
out=io.BytesIO()
with gzip.GzipFile(fileobj=out,mode='wb',mtime=0,filename='') as gz:
 with tarfile.open(fileobj=gz,mode='w') as tar:
  for row in files+[dict(path='MANIFEST.json')]:
   raw=manifest_raw if row['path']=='MANIFEST.json' else (gate/row['path']).read_bytes()
   info=tarfile.TarInfo(row['path']);info.size=len(raw);info.mode=0o644;info.mtime=0;info.uid=info.gid=0;info.uname=info.gname='';tar.addfile(info,io.BytesIO(raw))
archive=out.getvalue();(ci/'packet.tar.gz').write_bytes(archive)
oldrecord=json.loads((held/'ci/package_receipt.json').read_text())
workflow=(held/'ci/serotine13-thirteenth-controls-canonical-residue.yml.txt').read_text()
for before,after in [(oldrecord['archive_sha256'],sha(archive)),(oldrecord['manifest_sha256'],sha(manifest_raw)),('archive.stat().st_size == '+str(oldrecord['archive_bytes']),'archive.stat().st_size == '+str(len(archive)))]:
 assert before in workflow
 workflow=workflow.replace(before,after)
(ci/'serotine13-thirteenth-controls-canonical-residue.yml').write_text(workflow)
(ci/'root_controller_review.json').write_bytes(review_raw)
held_readback=json.loads((held/'ci/publication_readback.json').read_text())
assert held_readback['commit']==args.held_commit
shutil.copyfile(held/'ci/publication_readback.json',ci/'held_publication_readback.json')
record=dict(status='RELEASE_BINDING_ONLY_NATIVE_PENDING',held_commit=args.held_commit,held_pins_sha256=sha((held/'gate/pins.json').read_bytes()),released_pins_sha256=sha((gate/'pins.json').read_bytes()),changed_pins_fields=['preparation_hold'],prepared_files_unchanged=len(p['prepared_files']),archive_bytes=len(archive),archive_sha256=sha(archive),manifest_sha256=sha(manifest_raw),members=len(files)+1,runner_sha256=sha((gate/'runner.py').read_bytes()),research_helper_sha256=sha((gate/'accepted_research.py').read_bytes()),objects_helper_sha256=sha((gate/'accepted_objects.py').read_bytes()),workflow_sha256=sha(workflow.encode()),root_controller_review_sha256=sha(review_raw),scope=[12,50],current_accepted_closure=[91,62,0],provenance_only_rows=2,new_native_processes=0,ref_mutations=0)
(ci/'release_binding.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
