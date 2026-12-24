import ast, copy, difflib, hashlib, io, json, stat, sys, zipfile
from pathlib import Path, PurePosixPath
cfg=json.load(sys.stdin)
def sha(b): return hashlib.sha256(b).hexdigest()
def pin(b): return {'bytes':len(b),'sha256':sha(b)}
def gitblob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def js(v): return (json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
def safe(n):
 p=PurePosixPath(n)
 assert n and not p.is_absolute() and '..' not in p.parts and str(p)==n and '\\' not in n
def pack(v):
 out=io.BytesIO()
 with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for n,b in sorted(v.items()):
   i=zipfile.ZipInfo(n,date_time=(2026,12,24,0,0,0)); i.create_system=3
   i.external_attr=(stat.S_IFREG|0o644)<<16; i.compress_type=zipfile.ZIP_DEFLATED
   z.writestr(i,b,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
 return out.getvalue()
root=Path(cfg['candidate_path'])
artifact=Path(cfg['original_artifact_path'])
raw=artifact.read_bytes()
assert pin(raw)=={'bytes':29929623,'sha256':cfg['original_artifact_sha256']}
gate='home/runner/work/p196-algorithm/p196-algorithm/research/checkpoints/serotine74-one-nine-joint16-20261224/gate/'
expanded='home/runner/work/_temp/r74-joint16-packet/'
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 infos=z.infolist()
 assert len(infos)==len({i.filename for i in infos})==385
 outer={i.filename:z.read(i) for i in infos}
 rows=[{'path':i.filename,**pin(outer[i.filename]),'compressed_bytes':i.compress_size,'crc32':i.CRC} for i in infos]
for n in outer: safe(n)
om=outer[gate+'packet-manifest.json']; old=json.loads(om)
assert sha(om)=='386d085b555fb84da54c63b015737d733a4dd8d9a411b0a74a7a74300a2b1fff'
assert old['scope']=={'new_modules':4,'endpoints':16,'accepted_dependencies':19}
chunks=[]
for k,p in enumerate(old['parts']):
 b=outer[gate+p['path']]
 assert p['index']==k and pin(b)=={x:p[x] for x in ('bytes','sha256')} and gitblob(b)==p['git_blob']
 chunks.append(b)
ob=b''.join(chunks)
assert len(chunks)==6 and pin(ob)=={x:old['archive'][x] for x in ('bytes','sha256')}
assert sha(ob)=='bdf4624c8c54807a388929648df6daec343acd808e4072b5d02aa8df06f17568'
with zipfile.ZipFile(io.BytesIO(ob)) as z:
 names=z.namelist()
 assert len(names)==len(set(names))==350 and set(names)==set(old['members'])
 payload={n:z.read(n) for n in names}
for n,b in payload.items():
 safe(n); assert pin(b)==old['members'][n] and outer[expanded+n]==b
if cfg.get('mode')!='write':
 assert pack(payload)==ob, 'Original deterministic source ZIP reproduction differs'
else:
 assert cfg['expected_summary']['original_zip_reproduced_byte_identical'] is True
intake=artifact.parent.parent/'manager79-handoff/joint16_failure_intake'
baseline_bytes=(intake/'original_mathematical_input_baseline.json').read_bytes()
assert pin(baseline_bytes)=={'bytes':51010,'sha256':'979a582603bc075b631f45f01f9c5c2f089414ebd541cd7d50e3e628775acd9d'}
baseline=json.loads(baseline_bytes)
oc=json.loads(payload['controller/gate_contract.json'])
assert sha(payload['controller/gate_contract.json'])=='584375ae32111744b60158af1b9c5702a9097d3fa7ef9b8efe9ab2cf7076ff3e'
assert sha(payload['controller/run_joint16.py'])=='fda4e3dfebe444c4825c3079a0c6b1335c8d2c175572d74d4c759ae0147d059c'
v=dict(payload)
v['controller/run_joint16.py']=cfg['proposed_controller'].encode()
v['controller/gate_contract.json']=cfg['proposed_contract'].encode()
assert sha(v['controller/run_joint16.py'])==cfg['proposed_controller_sha256']
assert sha(v['controller/gate_contract.json'])==cfg['proposed_contract_sha256']
c=json.loads(v['controller/gate_contract.json'])
changed=[n for n in sorted(v) if v[n]!=payload[n]]
assert changed==['controller/gate_contract.json','controller/run_joint16.py']
patch=''.join(''.join(difflib.unified_diff(payload[n].decode().splitlines(keepends=True),v[n].decode().splitlines(keepends=True),fromfile='a/'+n,tofile='b/'+n)) for n in ['controller/run_joint16.py','controller/gate_contract.json']).encode()
assert sha(patch)==cfg['patch_sha256'] and patch==(intake/'runtime_inventory_repair.patch').read_bytes()
ec=copy.deepcopy(oc); ec['runner_sha256']=cfg['proposed_controller_sha256']
ec['runtime']['implicit_parent_directories']=['runtime/checker','runtime/system-libraries','runtime/system-libraries/usr','runtime/system-libraries/usr/lib','runtime/system-libraries/usr/lib/x86_64-linux-gnu','runtime/toolchain']
assert c==ec
for n,b in v.items():
 if n.endswith('.py'): ast.parse(b.decode(),filename=n)
assert sum(n.startswith('work/') and n.endswith('.olean') for n in v)==19
assert sum(n.startswith('work/') and n.endswith('.lean') for n in v)==25
work=[n for n in v if n.startswith('work/')]
assert len(work)==44 and all(v[n]==payload[n] for n in work)
assert sha(v['controller/run_joint16.py'])==c['runner_sha256']
assert sha(v['transport/consumer_runtime_hydrate.py'])=='801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'
for inp in c['inputs'].values(): assert pin(v[inp['path']])=={x:inp[x] for x in ('bytes','sha256')}
for n,p in c['receipt_pins'].items(): assert pin(v[n])==p
assert len(c['receipt_pins'])==52
a=c['audit']; assert pin(v[a['path']])=={x:a[x] for x in ('bytes','sha256')}
targets=json.loads(v['target-inventory.json'])['targets']
assert len(targets)==4
for t in targets:
 assert pin(v[t['path']])=={'bytes':t['bytes'],'sha256':t['source_sha256']}
 assert 'work/'+t['module'].replace('.','/')+'.olean' not in v
for d in baseline['dependencies']:
 for kind in ['source','object']:
  inp=d[kind]; assert pin(v[inp['path']])=={x:inp[x] for x in ('bytes','sha256')}
assert len(baseline['dependencies'])==19
assert c['endpoints']==oc['endpoints'] and len(c['endpoints'])==16
assert v['joint16-applied-audit-contract-review.json']==payload['joint16-applied-audit-contract-review.json']
assert c['toolchain']=='leanprover/lean4:v4.19.0'
assert c['allowed_axioms']==['propext','Classical.choice','Quot.sound']
assert c['strict_flags']==['-j1','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
blob=pack(v); partsize=65535*30
pub={'joint16-packet.zip':blob}; parts=[]
for k,start in enumerate(range(0,len(blob),partsize)):
 b=blob[start:start+partsize]; n=f'parts/joint16-input.part{k:02d}'; pub[n]=b
 parts.append({'index':k,'path':n,**pin(b),'git_blob':gitblob(b)})
assert len(parts)==6
manifest={'schema':'r74-joint16-packet-v1','scope':{'new_modules':4,'endpoints':16,'accepted_dependencies':19},'archive':{'path':'joint16-packet.zip',**pin(blob)},'contract_sha256':sha(v['controller/gate_contract.json']),'parts':parts,'member_count':350,'members':{n:pin(b) for n,b in sorted(v.items())},'native_acceptance':'PENDING_ACTUAL_HOSTED_EXECUTION'}
mb=js(manifest); pub['packet-manifest.json']=mb; pub['bootstrap.py']=v['transport/bootstrap.py']
template=v['transport/research-r74-incoming1000-cores.yml.template'].decode()
assert template.count('PACKET_MANIFEST_SHA256')==1
ow=cfg['original_workflow'].encode()
assert pin(ow)==json.loads(outer[gate+'publication-binding.json'])['workflow']
assert gitblob(ow)=='0c16252e76d35e57a2c807296ab8104daa67f88c'
assert template.replace('PACKET_MANIFEST_SHA256',sha(om)).encode()==ow
wf=template.replace('PACKET_MANIFEST_SHA256',sha(mb)).encode()
assert ow.replace(sha(om).encode(),sha(mb).encode())==wf
pub['research-r74-incoming1000-cores.yml']=wf
binding={'status':'FROZEN_INPUT_PACKET_NOT_NATIVE_ACCEPTANCE','manifest':pin(mb),'archive':pin(blob),'workflow':pin(wf),'bootstrap':pin(pub['bootstrap.py']),'members':350,'parts':parts,'expanded_bytes':sum(map(len,v.values())),'new_source_modules':4,'intended_endpoints':16,'original_dependency_pairs':19,'native_processes_during_packaging':0}
pub['publication-binding.json']=js(binding)
extras={n.removeprefix(gate):b for n,b in outer.items() if n.startswith(gate) and n.removeprefix(gate) not in pub}
pub.update(extras)
original385=js({'schema':'manager79.joint16.original_actual_artifact_members.v1','artifact_id':17802428575,'artifact_bytes':len(raw),'artifact_sha256':sha(raw),'member_count':385,'members':rows})
assert sha(original385)=='a9fcdcc54a50ebdbb70decd8e1060370e9ec5998f122ceae5b01e28fd7b46d93'
joblog=(intake/'original_job159720841686.log').read_bytes()
assert pin(joblog)=={'bytes':23388,'sha256':'d47c240a983a0c13de1cd4f616260721c84ab749b90d221877e3227cc6dc8bfd'}
assert cfg['source_commit'].encode() in joblog
prov={'original_artifact_385_member_manifest.json':original385,'original_mathematical_input_baseline.json':baseline_bytes,'original_job159720841686.log':joblog,'original_packet_manifest.json':om,'original_publication_binding.json':outer[gate+'publication-binding.json'],'original_frozen_workflow.yml':ow,'runtime_inventory_repair.patch':patch}
for n in ['runtime_inventory_repair.md','runtime_inventory_static_finding.json','runtime_inventory_static_validation.json']: prov[n]=(intake/n).read_bytes()
small=[]
for n,b in outer.items():
 if not n.startswith(gate) and not n.startswith(expanded):
  dest='original_actual/'+n; prov[dest]=b
  small.append({'original_zip_member':n,'candidate_provenance_path':dest,**pin(b)})
mapping=[]
repo='research/checkpoints/serotine74-one-nine-joint16-20261224/gate/'
for n,b in sorted(pub.items()):
 if n=='joint16-packet.zip': continue
 iswf=n=='research-r74-incoming1000-cores.yml'
 before=ow if iswf else outer[gate+n]
 mapping.append({'candidate_path':'publication/'+n,'repository_path':('.github/workflows/'+n if iswf else repo+n),'changed':b!=before,'before':pin(before),'after':pin(b),'git_blob_after':gitblob(b)})
record={'schema':'manager79.joint16.same_gate_continuation.v1','review_date':'2026-12-24','status':'LOCAL_REVIEWABLE_CANDIDATE_NO_PUBLICATION_NO_NATIVE_ACCEPTANCE','source_commit':cfg['source_commit'],'original_run':51670314911,'original_job':159720841686,'original_artifact':{'path':str(artifact),'id':17802428575,**pin(raw),'members':385},'original_source_packet':{**pin(ob),'members':350},'candidate_source_packet':{**pin(blob),'members':350,'expanded_bytes':sum(map(len,v.values()))},'reviewed_patch':pin(patch),'changed_inner_members':[{'path':n,'before':pin(payload[n]),'after':pin(v[n])} for n in changed],'unchanged_inner_member_count':348,'unchanged_inner_members':{n:pin(b) for n,b in sorted(payload.items()) if n not in changed},'mathematical_identity_validation':{'targets':baseline['targets'],'target_count':4,'strict_audit':baseline['strict_audit'],'strict_audit_bytes_unchanged':True,'applied_type_review_receipt_unchanged':True,'dependency_pairs':baseline['dependencies'],'dependency_pair_count':19,'work_member_count':44,'all_work_member_bytes_unchanged':True,'receipt_pins_count':52,'all_receipt_pin_bytes_unchanged':True,'baseline_json':pin(baseline_bytes),'acceptance_claim':'Fresh byte identity only. Original dependency receipts preserved; target compilation and replay remain pending.'},'contract_changes':['runner_sha256','runtime.implicit_parent_directories'],'original_runtime_contract_retained':oc['runtime'],'toolchain':c['toolchain'],'strict_flags':c['strict_flags'],'allowed_axioms':c['allowed_axioms'],'transport':{'original_builder':pin(payload['transport/build_packet.py']),'original_bootstrap':pin(payload['transport/bootstrap.py']),'original_template':pin(payload['transport/research-r74-incoming1000-cores.yml.template']),'builder_bootstrap_template_bytes_unchanged':True,'original_frozen_workflow':pin(ow),'original_frozen_workflow_git_blob':gitblob(ow),'workflow_change':'Exactly one expected-manifest SHA256 replacement; every other workflow byte unchanged.','part_size':partsize,'parts':parts,'manifest':pin(mb),'workflow':pin(wf),'publication_binding':pin(pub['publication-binding.json']),'original_zip_byte_reproduction':True,'reconstruction_seed':'Exact existing 350-member source ZIP from six archived parts. Missing earlier 312-member seed ZIP is not reconstructed.','missing_earlier_seed_identity':{'path':'joint19-standalone-reuse.zip','members':312,'sha256':'65019e2ee86e0d529750b301880c3d13ea08f4658a5548d12a015a7b7d3456ed'},'packing_algorithm':'Unchanged deterministic sorted ZIP_DEFLATED level9; 2026-12-24 timestamp; Unix regular0644; six 1966050-byte transport parts.'},'publication_mapping':mapping,'changed_repository_paths':[m['repository_path'] for m in mapping if m['changed']],'original_evidence':{'original_385_member_manifest':pin(original385),'original_joblog':pin(joblog),'small_original_members':small,'full_artifact_retained_at':str(artifact)},'historical_review_qualification':'All inherited source-preparation, readiness, transport, and publication reviews remain exact original historical bytes. They do not independently review the repaired controller or grant current execution custody.','custody':cfg['custody'],'native_processes_started':0,'controller_executions':0,'runtime_hydrations':0,'remote_mutations':0,'original_buildscript_main_executions':0,'local_reconstruction_method':'Data-only in-memory source packet verification, two-member patch, identical deterministic transport packing. No gate logic executed.','local_packaging_validation':{'original_manifest_all350_verified':True,'outer_expanded_packet_all350_equal':True,'new_member_set_exactly350':True,'exact_reviewed_patch_reproduced':True,'all_python_sources_parse':True,'all_19_objects_preserved':True,'new_target_objects_absent':True,'all_52_receipt_pins_valid':True,'only_two_inner_members_changed':True,'workflow_only_manifest_hash_changed':True},'limitations':['No native compilation, replay, or intended-type elaboration was performed.','Runtime mismatch is a static derivation from original manifest and hydrator evidence; no fresh runtime tree was materialized.','Original build script retains its earlier 312-member seed requirement. Recovery uses the exact existing 350-member output with the identical packing algorithm.']}
rb=js(record); prov['continuation_reconstruction_record.json']=rb
prov['custody_transfer_parent_report.json']=js(cfg['custody'])
files=dict(v)
files.update({'publication/'+n:b for n,b in pub.items()})
files.update({'continuation_provenance/'+n:b for n,b in prov.items()})
for n in files: safe(n)
summary={'candidate_path':str(root),'original_zip_reproduced_byte_identical':True,'changed_inner_members':record['changed_inner_members'],'unchanged_inner_member_count':348,'candidate_archive':pin(blob),'manifest':pin(mb),'workflow':pin(wf),'publication_binding':pin(pub['publication-binding.json']),'parts':parts,'changed_repository_paths':record['changed_repository_paths'],'original_gate_extra_files_unchanged':len(extras),'original_small_evidence_members':len(small),'candidate_file_count_before_readme_and_inventory':len(files),'native_processes_started':0,'runtime_hydrations':0,'original385_manifest':pin(original385),'reconstruction_record':pin(rb)}
if cfg.get('mode')=='write':
 assert summary==cfg['expected_summary'],'Prepared hashes changed before write'
 assert not root.exists(),'Candidate directory already exists'
 root.mkdir(parents=True)
 for n,b in sorted(files.items()):
  p=root/n; p.parent.mkdir(parents=True,exist_ok=True)
  with p.open('xb') as stream: stream.write(b)
 inventory={n:pin(b) for n,b in sorted(files.items())}
 for n,p in inventory.items(): assert pin((root/n).read_bytes())==p
 assert pin(artifact.read_bytes())==pin(raw)
 print(json.dumps({'summary':summary,'write_status':'PASS_ALL_CANDIDATE_FILE_BYTES_VERIFIED','written_file_inventory':inventory},sort_keys=True))
else:
 critical={'publication/packet-manifest.json':mb.decode(),'publication/research-r74-incoming1000-cores.yml':wf.decode(),'publication/publication-binding.json':pub['publication-binding.json'].decode(),'continuation_provenance/continuation_reconstruction_record.json':rb.decode(),'continuation_provenance/custody_transfer_parent_report.json':prov['custody_transfer_parent_report.json'].decode()}
 print(json.dumps({'summary':summary,'critical_texts':critical},sort_keys=True))
