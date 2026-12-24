import copy,difflib,hashlib,io,json,stat,sys,zipfile
from pathlib import Path
mode=sys.argv[1] if len(sys.argv)>1 else 'prepare'
expected=json.loads(sys.argv[2]) if mode=='write' else None
base=Path('/workspace/scratch/9f9f0ea55a78/manager79-handoff')
prior=base/'joint16_continuation_candidate_20261224'
repair=base/'joint16_residual_repair_b23bd'
candidate=repair/'candidate'
producer=repair/'producer_checkpoint'
COMMIT='b23bd732e13464c85a37c9d12f0e2690cb7abf54'
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def sha(b):return hashlib.sha256(b).hexdigest()
def blobsha(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def js(v,sort=False):return (json.dumps(v,indent=2,sort_keys=sort)+'\n').encode()
def pack(v):
 out=io.BytesIO()
 with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for n,b in sorted(v.items()):
   i=zipfile.ZipInfo(n,date_time=(2026,12,24,0,0,0));i.create_system=3;i.external_attr=(stat.S_IFREG|0o644)<<16;i.compress_type=zipfile.ZIP_DEFLATED
   z.writestr(i,b,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
 return out.getvalue()
old_blob=(prior/'publication/joint16-packet.zip').read_bytes()
assert pin(old_blob)=={'bytes':10123427,'sha256':'0a27cd0d867108ca5a2e1d58f0a1c67c4a1948db10dbb712f4f49701fbbb7066'}
old_mb=(prior/'publication/packet-manifest.json').read_bytes();old_manifest=json.loads(old_mb)
assert sha(old_mb)=='ab7a84b3ec4cf0ef13e48d27af8eb16e3d9aea51db8254f63c7619537d52601b'
with zipfile.ZipFile(io.BytesIO(old_blob)) as z:
 names=z.namelist();assert len(names)==len(set(names))==350 and set(names)==set(old_manifest['members'])
 old={n:z.read(n) for n in names}
sourcepath='work/P196/Actual196NongrowthAdjacency/OneNineResidual.lean'
newsource=(producer/'sources/OneNineResidual.lean.txt').read_bytes()
assert pin(newsource)=={'bytes':9787,'sha256':'3caaf7c06202780b24764feb4121c582393d43a5d8cdf10fae6a2076f5eff572'}
assert old[sourcepath]==(producer/'attempts/ci51676578847/OneNineResidual.b1a07cb7.lean.txt').read_bytes()
sourcepatch=''.join(difflib.unified_diff(old[sourcepath].decode().splitlines(keepends=True),newsource.decode().splitlines(keepends=True),fromfile='OneNineResidual.b1a07cb7.lean.txt',tofile='OneNineResidual.lean.txt')).encode()
assert sourcepatch==(producer/'attempts/ci51676578847/proof-only-repair.patch').read_bytes()
v=dict(old);v[sourcepath]=newsource
targets=json.loads(old['target-inventory.json'])
assert js(targets)==old['target-inventory.json']
rt=targets['targets'][1];assert rt['module']=='P196.Actual196NongrowthAdjacency.OneNineResidual' and rt['author']==25
rt['source_sha256']=sha(newsource);rt['bytes']=len(newsource);rt['source_commit']=COMMIT
v['target-inventory.json']=js(targets)
oc=json.loads(old['controller/gate_contract.json']);assert js(oc)==old['controller/gate_contract.json']
c=copy.deepcopy(oc);c['inputs']['target_inventory'].update(pin(v['target-inventory.json']))
v['controller/gate_contract.json']=js(c)
changed=sorted(n for n in v if v[n]!=old[n])
assert changed==['controller/gate_contract.json','target-inventory.json',sourcepath]
assert len(v)==350
assert sha(v['controller/run_joint16.py'])=='e5ebba8224e22e3eca9723338fd32232e4340a6acaa2d17167869b8ea0fc34d9'
assert c['runner_sha256']==oc['runner_sha256'] and c['audit']==oc['audit'] and c['receipt_pins']==oc['receipt_pins']
assert len(c['receipt_pins'])==52
for n,p in c['receipt_pins'].items():assert pin(v[n])==p and v[n]==old[n]
for p in c['inputs'].values():assert pin(v[p['path']])=={k:p[k] for k in ('bytes','sha256')}
assert sha(v['work/audits/ImportedJointStrictAudit.lean'])=='3a340ae1c24da05455dcbaceec8fb522236cb6047de8ef92fc01905e8b3e85d0'
assert sha(v['joint16-applied-audit-contract-review.json'])=='f6b0c3fc9fdf6306251f1d4d210cfc12dc14906dbf769a4549076f4f11c8ddf1'
assert v['dependency-inventory.json']==old['dependency-inventory.json']
work={n:b for n,b in v.items() if n.startswith('work/')}
assert len(work)==44 and sum(n.endswith('.olean') for n in work)==19 and sum(n.endswith('.lean') for n in work)==25
for t in targets['targets']:
 assert pin(v[t['path']])=={'bytes':t['bytes'],'sha256':t['source_sha256']}
 for ext in ['.olean','.ilean','.c','.trace','.olean.hash','.c.hash']:
  assert 'work/'+t['module'].replace('.','/')+ext not in v
archive=pack(v);parts=[];pub={'joint16-packet.zip':archive}
for i,start in enumerate(range(0,len(archive),1966050)):
 b=archive[start:start+1966050];n=f'parts/joint16-input.part{i:02d}';pub[n]=b
 parts.append({'index':i,'path':n,**pin(b),'git_blob':blobsha(b)})
assert len(parts)==6
m={'schema':'r74-joint16-packet-v1','scope':{'new_modules':4,'endpoints':16,'accepted_dependencies':19},'archive':{'path':'joint16-packet.zip',**pin(archive)},'contract_sha256':sha(v['controller/gate_contract.json']),'parts':parts,'member_count':350,'members':{n:pin(b) for n,b in sorted(v.items())},'native_acceptance':'PENDING_ACTUAL_HOSTED_EXECUTION'}
mb=js(m,True);pub['packet-manifest.json']=mb;pub['bootstrap.py']=v['transport/bootstrap.py']
template=v['transport/research-r74-incoming1000-cores.yml.template'].decode();assert template.count('PACKET_MANIFEST_SHA256')==1
oldwf=(prior/'publication/research-r74-incoming1000-cores.yml').read_bytes()
assert template.replace('PACKET_MANIFEST_SHA256',sha(old_mb)).encode()==oldwf
wf=template.replace('PACKET_MANIFEST_SHA256',sha(mb)).encode();pub['research-r74-incoming1000-cores.yml']=wf
assert oldwf.replace(sha(old_mb).encode(),sha(mb).encode())==wf
binding={'status':'FROZEN_INPUT_PACKET_NOT_NATIVE_ACCEPTANCE','manifest':pin(mb),'archive':pin(archive),'workflow':pin(wf),'bootstrap':pin(pub['bootstrap.py']),'members':350,'parts':parts,'expanded_bytes':sum(map(len,v.values())),'new_source_modules':4,'intended_endpoints':16,'original_dependency_pairs':19,'native_processes_during_packaging':0}
pub['publication-binding.json']=js(binding,True)
oldpub={p.relative_to(prior/'publication').as_posix():p.read_bytes() for p in (prior/'publication').rglob('*') if p.is_file()}
assert len(oldpub)==21
pub.update({n:b for n,b in oldpub.items() if n not in pub})
assert pub['source/OneNineResidual.lean']==old[sourcepath]
pub['source/OneNineResidual.lean']=newsource
assert set(pub)==set(oldpub)
mapping=[];gate='research/checkpoints/serotine74-one-nine-joint16-20261224/gate/'
for n,b in sorted(pub.items()):
 if n=='joint16-packet.zip':continue
 dest='.github/workflows/'+n if n=='research-r74-incoming1000-cores.yml' else gate+n
 mapping.append({'local_relative_path':'candidate/publication/'+n,'repository_path':dest,'changed':b!=oldpub[n],'before':{**pin(oldpub[n]),'git_blob_sha1':blobsha(oldpub[n])},'after':{**pin(b),'git_blob_sha1':blobsha(b)}})
changed_repo=[r for r in mapping if r['changed']]
assert len(changed_repo)==10
r18=(producer/'review-r18-native-repair.json').read_bytes();repair_receipt=(producer/'attempts/ci51676578847/repair.json').read_bytes()
types=old['joint16-applied-audit-contract-review.json']
source_binding={'schema':'manager79.joint16.current_residual_source_binding.v1','status':'SOURCE_ONLY_REPAIR_NATIVE_PENDING','base_commit':COMMIT,'direct_parent':'0b570d3f0f32db36529aa39947265d6365c5acfd','current_source':{'path':sourcepath,**pin(newsource),'producer_repository_path':'research/checkpoints/serotine25-one-nine-ancestry-20261224/residual/sources/OneNineResidual.lean.txt','author':25},'previous_failed_source':pin(old[sourcepath]),'original_actual_failure':{'run':51676578847,'job':159741498417,'artifact':17805500750,'source_commit':'0b570d3f0f32db36529aa39947265d6365c5acfd','compile2_log_sha256':'a1c4787d2b1a959232805df914d2774d42f3131ff70b304a3ac226ed113e6921'},'producer_repair_receipt':pin(repair_receipt),'r18_private_proof_review':{'status':'SOURCE_API_PASS_NATIVE_PENDING',**pin(r18),'event':4419},'unchanged_full16_audit':pin(v['work/audits/ImportedJointStrictAudit.lean']),'unchanged_original_type_review':pin(types),'historical_type_review_qualification':'Original type-review bytes retain their historical b1a07 source identity. New private-proof source binding is supplied by producer repair/R18 review; all public headers and the full16 applied audit remain unchanged. Historical receipts are not rewritten or relabeled as a fresh native acceptance.','current_inventory_changes':['Residual source_sha256','Residual bytes','Residual source_commit'],'current_contract_change':'inputs.target_inventory.sha256 only; inventory byte length remains fixed','native_acceptance':False}
sb=js(source_binding,True)
reason={'controller/gate_contract.json':'Current target-inventory SHA binding only; runner, runtime, strict flags, scopes, audit and52 receipt pins unchanged','target-inventory.json':'Only Residual source_sha256,bytes,source_commit now bind3caaf7c0 atb23bd','work/P196/Actual196NongrowthAdjacency/OneNineResidual.lean':'Exact author25 private-proof replacement with prior R18 source/API review'}
record={'schema':'manager79.joint16.fixed_gate_residual_transport.v1','status':'PREPARED_FOR_INDEPENDENT_CHANGED_SCOPE_REVIEW_NATIVE_PENDING','base_commit':COMMIT,'direct_parent':'0b570d3f0f32db36529aa39947265d6365c5acfd','candidate_directory':str(candidate),'old_source_packet':pin(old_blob),'new_source_packet':pin(archive),'member_count':350,'unchanged_inner_members':347,'changed_inner_members':[{'path':n,'reason':reason[n],'before':pin(old[n]),'after':pin(v[n])} for n in changed],'source_binding_receipt':pin(sb),'controller_unchanged':pin(v['controller/run_joint16.py']),'old52_receipt_files_and_pins_unchanged':True,'accepted_dependency_pairs_unchanged':19,'target_sources_changed':1,'public_endpoint_count_unchanged':16,'audit_and_type_review_bytes_unchanged':True,'native_stage_vector':['compile-1','compile-2','compile-3','compile-4','replay-1','replay-2','replay-3','replay-4','imported-type-axiom-audit'],'native_process_count':9,'partial_object_admission_implemented':False,'initial_work_objects':19,'previous_head_object_policy':{'status':'HISTORICAL_COMPILATION_ONLY_NOT_GATE_INPUT','original_object_sha256':'9e8dc03de81f3fb1d121697f319c562736ec9858348843a6c42c0c0a74a09d21','original_receipt_sha256':'4c9846f72a7cec8ef8d361cb88f193f20de13c542c5faac192bec003e4709a4d','local_intake_directory':str(base/'joint16_run51676578847'),'root_decision':'Retain fixed9-process gate; one0.857s repeated compilation avoids changing object-admission assertions; original19 accepted dependencies remain unrecompiled.'},'transport':{'archive':pin(archive),'manifest':pin(mb),'workflow':pin(wf),'binding':pin(pub['publication-binding.json']),'bootstrap':pin(pub['bootstrap.py']),'builder':pin(v['transport/build_packet.py']),'parts':parts,'expanded_bytes':sum(map(len,v.values())),'same_deterministic_packing_algorithm':True,'workflow_only_manifest_sha_changed':True,'source_copy_matches_current_source':True},'publication_mapping':mapping,'changed_existing_repository_paths':[r['repository_path'] for r in changed_repo],'unchanged_original_receipt_pins':c['receipt_pins'],'local_native_invocations':0,'remote_mutations':0,'runtime_hydrations':0}
rb=js(record,True)
files={'candidate/'+n:b for n,b in v.items()}
files.update({'candidate/publication/'+n:b for n,b in pub.items()})
files.update({'current-source-binding.json':sb,'transport-reconstruction.json':rb})
summary={'root':str(repair),'candidate':str(candidate),'base_commit':COMMIT,'new_source':pin(newsource),'old_source':pin(old[sourcepath]),'source_zip':pin(archive),'manifest':pin(mb),'workflow':pin(wf),'publication_binding':pin(pub['publication-binding.json']),'controller':pin(v['controller/run_joint16.py']),'contract':pin(v['controller/gate_contract.json']),'target_inventory':pin(v['target-inventory.json']),'parts':parts,'changed_inner_members':record['changed_inner_members'],'changed_existing_repository_paths':record['changed_existing_repository_paths'],'source_binding':pin(sb),'reconstruction_record':pin(rb),'candidate_files':371,'total_files_to_write':len(files),'native_process_count_preserved':9,'native_invocations':0}
if mode=='write':
 assert summary==expected
 assert not candidate.exists()
 for n,b in sorted(files.items()):
  p=repair/n;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists()
  with p.open('xb') as f:f.write(b)
  assert p.read_bytes()==b
 print(json.dumps({'status':'WRITTEN_EXACT_FIXED_GATE_CANDIDATE','summary':summary,'files':{n:pin(b) for n,b in sorted(files.items())}}))
else:
 critical={'candidate/'+n:v[n].decode() for n in changed}
 critical.update({'candidate/publication/packet-manifest.json':mb.decode(),'candidate/publication/research-r74-incoming1000-cores.yml':wf.decode(),'candidate/publication/publication-binding.json':pub['publication-binding.json'].decode(),'current-source-binding.json':sb.decode(),'transport-reconstruction.json':rb.decode()})
 print(json.dumps({'summary':summary,'critical_texts':critical}))
