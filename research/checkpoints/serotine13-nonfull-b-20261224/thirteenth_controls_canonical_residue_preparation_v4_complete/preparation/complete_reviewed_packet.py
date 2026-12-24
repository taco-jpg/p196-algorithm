from pathlib import Path
import json,hashlib,shutil,gzip,tarfile,io
R=Path.cwd();old=R/'nonfull_b_thirteenth_controls_canonical_residue_v4';b=R/'nonfull_b_thirteenth_controls_canonical_residue_v4_complete';g=b/'gate';ci=b/'ci'
assert not b.exists();g.mkdir(parents=True);ci.mkdir()
p=json.loads((old/'gate/pins.json').read_text());before=json.loads((old/'gate/pins.json').read_text());sha=lambda d:hashlib.sha256(d).hexdigest()
added={}
for rel in ['prior_restoration_failure/pins.json','prior_native_failure/pins.json','latest_partial_failure/pins.json']:
 assert rel not in p['prepared_files'];added[rel]=sha((old/'gate'/rel).read_bytes());p['prepared_files'][rel]=added[rel]
assert len(p['prepared_files'])==114
for name,identity in p['prepared_files'].items():
 raw=(old/'gate'/name).read_bytes();assert sha(raw)==identity;dest=g/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
(g/'pins.json').write_text(json.dumps(p,indent=2,sort_keys=True)+'\n')
shutil.copytree(old/'ci/source_reviews',ci/'source_reviews')
for name in ['root_controller_source_review.json','runner.py.diff','accepted_research.py.diff','controller_delta.json','publication_readback.json','audit_next_actual_run.py']:
 shutil.copyfile(old/'ci'/name,ci/('original_'+name if name in ['root_controller_source_review.json','publication_readback.json'] else name))
failed=ci/'original_release_preflight_failure';failed.mkdir()
rel=R/'nonfull_b_thirteenth_controls_canonical_residue_release_v4/ci'
for name in ['source_preflight_execution.json','source_preflight.stdout','source_preflight.stderr','release_binding.json']:
 shutil.copyfile(rel/name,failed/name)
shutil.copyfile(rel/'source_preflight/receipt.json',failed/'receipt.json')
files=[]
for name in sorted(list(p['prepared_files'])+['pins.json']):
 raw=(g/name).read_bytes();files.append({'path':name,'bytes':len(raw),'sha256':sha(raw)})
manifest={'schema':'p196-r13-thirteenth-controls-canonical-residue-packet-v4','scope':p['scope'],'status':'PREPARED_NATIVE_PENDING','files':files}
mr=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode();(ci/'MANIFEST.json').write_bytes(mr)
out=io.BytesIO()
with gzip.GzipFile(fileobj=out,mode='wb',mtime=0,filename='') as gz:
 with tarfile.open(fileobj=gz,mode='w') as t:
  for row in files+[{'path':'MANIFEST.json'}]:
   raw=mr if row['path']=='MANIFEST.json' else (g/row['path']).read_bytes();info=tarfile.TarInfo(row['path']);info.size=len(raw);info.mode=0o644;info.mtime=0;info.uid=info.gid=0;info.uname=info.gname='';t.addfile(info,io.BytesIO(raw))
a=out.getvalue();(ci/'packet.tar.gz').write_bytes(a)
oldrec=json.loads((old/'ci/package_receipt.json').read_text());w=(old/'ci/serotine13-thirteenth-controls-canonical-residue.yml.txt').read_text()
for x,y in [(oldrec['archive_sha256'],sha(a)),(oldrec['manifest_sha256'],sha(mr)),('archive.stat().st_size == '+str(oldrec['archive_bytes']),'archive.stat().st_size == '+str(len(a)))]:assert x in w;w=w.replace(x,y)
(ci/'serotine13-thirteenth-controls-canonical-residue.yml.txt').write_text(w)
record={'status':'HELD_EXACT_HISTORICAL_INPUT_COMPLETENESS_REPAIR','original_held_commit':'a7a947a0d0d0b704cf88d4387cb128a4aac98228','changed_pins_fields':['prepared_files'],'added_exact_files':added,'all_other_pins_fields_identical':all(p[k]==before[k] for k in p if k!='prepared_files'),'unchanged_original_prepared_files':111,'prepared_files':114,'members':116,'scope':[12,50],'current_accepted_closure':[91,62,0],'pins_sha256':sha((g/'pins.json').read_bytes()),'runner_sha256':sha((g/'runner.py').read_bytes()),'archive_bytes':len(a),'archive_sha256':sha(a),'manifest_sha256':sha(mr),'workflow_sha256':sha(w.encode()),'new_native_processes':0,'ref_mutations':0}
(ci/'package_receipt.json').write_text(json.dumps(record,indent=2)+'\n')
(ci/'input_completeness_repair.json').write_text(json.dumps(record,indent=2)+'\n')
packet=ci/'materialized_packet';packet.mkdir()
with tarfile.open(ci/'packet.tar.gz') as t:
 members=t.getmembers();assert len(members)==116 and len({m.name for m in members})==116
 for m in members:
  path=Path(m.name);assert m.isfile() and not path.is_absolute() and '..' not in path.parts
  dest=packet/path;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(t.extractfile(m).read())
for row in manifest['files']:
 raw=(packet/row['path']).read_bytes();assert len(raw)==row['bytes'] and sha(raw)==row['sha256']
print(json.dumps(record))
