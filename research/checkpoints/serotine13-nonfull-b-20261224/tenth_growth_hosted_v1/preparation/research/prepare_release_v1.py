from pathlib import Path
import hashlib,json,shutil,tarfile,gzip,io
r=Path('/workspace/scratch/4b38b451f007')
old=r/'nonfull_b_tenth_growth_hosted_v1'
oldci=r/'nonfull_b_tenth_growth_ci_v1'
release=r/'nonfull_b_tenth_growth_release_v1'
g=release/'gate';c=release/'ci'
assert not release.exists()
g.mkdir(parents=True);c.mkdir()
sha=lambda b:hashlib.sha256(b).hexdigest()
p=json.loads((old/'pins.json').read_text())
oldpins=(old/'pins.json').read_bytes()
for n in p['prepared_files']:
 dst=g/n;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(old/n,dst)
readme=(g/'README.md').read_text()
readme=readme.replace('# Held tenth-growth obstruction gate','# Reviewed tenth-growth obstruction gate')
readme=readme.replace('This packet is held. No workflow/ref action or local native process is authorized by its creation.', 'This packet is ready for coordinated hosted execution. The coordinator alone activates the workflow/ref; no local native process has run.')
(g/'README.md').write_text(readme)
p['preparation_hold']=False
p['prepared_files']={n:sha((g/n).read_bytes()) for n in sorted(p['prepared_files'])}
(g/'pins.json').write_text(json.dumps(p,indent=2,sort_keys=True)+'\n')
files=sorted(set(p['prepared_files'])|{'pins.json'})
manifest={'schema':'p196-r13-tenth-growth-packet-v1','status':'READY_FOR_COORDINATED_EXECUTION_NO_NATIVE','module_count':3,'audit_count':6,
 'files':[{'path':n,'bytes':(g/n).stat().st_size,'sha256':sha((g/n).read_bytes())} for n in files]}
(g/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
archive=c/'packet.tar.gz'
with archive.open('wb') as out:
 with gzip.GzipFile(filename='',fileobj=out,mode='wb',mtime=0) as gz:
  with tarfile.open(fileobj=gz,mode='w') as tar:
   for n in files+['MANIFEST.json']:
    b=(g/n).read_bytes();ti=tarfile.TarInfo(n);ti.size=len(b);ti.mode=0o644;ti.mtime=0;tar.addfile(ti,io.BytesIO(b))
held=json.loads((oldci/'preparation_receipt.json').read_text())
w=(oldci/'serotine13-tenth-growth-obstruction.yml.txt').read_text()
w=w.replace(held['archive']['sha256'],sha(archive.read_bytes())).replace(held['manifest_sha256'],sha((g/'MANIFEST.json').read_bytes())).replace('== '+str(held['archive']['bytes'])+',','== '+str(archive.stat().st_size)+',')
(c/'serotine13-tenth-growth-obstruction.yml').write_text(w)
pre=c/'preparation';pre.mkdir()
for n in ['intake.json','runner.py.diff','preparation_receipt.json','generic_independent_source_review.json','actual_consumer_independent_source_review.json','control_review.json','packet-held-v1.tar.gz']:
 shutil.copyfile(oldci/n,pre/n)
shutil.copyfile(oldci/'serotine13-tenth-growth-obstruction.yml.txt',pre/'held_workflow.yml.txt')
shutil.copyfile(oldci/'source_preflight/receipt.json',pre/'held_source_preflight.json')
shutil.copyfile(old/'pins.json',pre/'held_pins.json')
delta={'status':'REVIEWED_SCOPE_RELEASE_COPY_NO_NATIVE','native_processes':0,'held_pins_sha256':sha(oldpins),
 'release_pins_sha256':sha((g/'pins.json').read_bytes()),'proof_sources_unchanged':True,'new_module_count':3,'new_public_endpoints':6,
 'controller_sha256':sha((g/'runner.py').read_bytes()),'same_controller':(g/'runner.py').read_bytes()==(old/'runner.py').read_bytes(),
 'expected_changes':['preparation_hold true to false','README held to coordinated execution','manifest/archive/workflow exact new digests'],
 'root_ref_mutation_required':True,'ref_mutations_performed':0}
(pre/'release_delta.json').write_text(json.dumps(delta,indent=2)+'\n')
receipt={'status':'RELEASE_COPY_PREPARED_NO_NATIVE','files':len(files)+1,'archive_bytes':archive.stat().st_size,
 'archive_sha256':sha(archive.read_bytes()),'manifest_sha256':sha((g/'MANIFEST.json').read_bytes()),
 'workflow_sha256':sha(w.encode()),'pins_sha256':sha((g/'pins.json').read_bytes()),'runner_sha256':sha((g/'runner.py').read_bytes()),
 'controller_review_sha256':sha((pre/'control_review.json').read_bytes()),'native_processes':0,'ref_mutations':0}
(c/'release_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
