from pathlib import Path
import json,hashlib,zipfile,stat,datetime,re
N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
G=N/'history/e8-native-0005'
OUT=N/'stage_publications/native5-targets59-64-v1'
PRIOR=N/'stage_publications/native5-accepted-prefix-v1'
FIRST,STOP=59,65
PARENT_COMMIT='89a6956fc4b844ce67b638e48712ed6e62073747'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
mb=(G/'execution.json').read_bytes();master=json.loads(mb)
if master['status']!='running':
 print(json.dumps({'status':'BATCH_ALREADY_TERMINAL_NO_SNAPSHOT','master_status':master['status'],'master_sha256':sha(mb),'completed_targets':len(master['completed_targets'])}));raise SystemExit(0)
plan_raw=(G/'source_pins.json').read_bytes();plan=json.loads(plan_raw);order=plan['target_order'];prefix=[]
for name in order:
 t=master['targets'].get(name)
 if not t or t['status']!='passed' or t.get('stage')!='complete':break
 prefix.append(name)
assert len(prefix)>=STOP
assert master['source_commit']=='c153291826596a789e898857bd65e7c9c6b800a0'
assert master['source_tree']=='fa21c836f72378cec6f75f2b865c5fce25fd74be'
assert master['reused_source_object_pairs']==169
prior_raw=(PRIOR/'SNAPSHOT.json').read_bytes();prior=json.loads(prior_raw)
prior_pub_raw=(PRIOR/'publication.json').read_bytes();prior_pub=json.loads(prior_pub_raw)
assert prior['selected_target_count']==59 and prior['selected_retained_range']==[64,3840]
assert prior_pub['archive_sha256']=='8b3aeccdffdea2889dd1b2e8bdbbf41e54b4408da00b0e5ebd6e6b4d8126a3ea'
assert sha((PRIOR/'accepted_targets0-58.zip').read_bytes())==prior_pub['archive_sha256']
assert prior['native_source_commit']==master['source_commit'] and prior['native_source_tree']==master['source_tree']
for old in prior['targets']:
 j=old['index'];name=order[j];t=master['targets'][name]
 assert old['module']==name and t['status']=='passed' and t['stage']=='complete'
 assert old['source_sha256']==t['source_sha256'] and old['object_sha256']==t['object_sha256']
 assert old['receipt_sha256']==sha((G/f'target-{j}.json').read_bytes())
names=['source_pins.json','native_context.json','accepted_input_source_pins.json','accepted_input_intake_receipt.json','accepted_input_modules.json','gate_controller.py','gate_utility.py','intake_source.py']
targets=[]
allowed={'propext','Classical.choice','Quot.sound'}
for j in range(FIRST,STOP):
 name=order[j];t=json.loads((G/f'target-{j}.json').read_bytes())
 assert t==master['targets'][name] and t['module']==name and t['status']=='passed' and t['stage']=='complete'
 assert name in master['completed_targets'] and name not in master['verified_import_bindings']
 for k in ['build','replay','endpoint_audit']:assert t[k]['status']=='passed' and t[k]['exit_code']==0 and not t[k]['wall_timeout']
 for k in ['source_unchanged','object_unchanged','object_unchanged_after_replay','strict_object_and_replayed_object_identical']:assert t[k] is True
 assert '-DwarningAsError=true' in t['build']['command']
 assert t['build_axioms']==t['axioms'] and set(t['axioms'])==set(t['endpoints'])
 assert all(set(a)<=allowed for a in t['axioms'].values())
 mod=name.replace('.','/')
 names.extend([f'target-{j}.json',f'strict-build-{j}.json',f'strict-build-{j}.log',f'official-same-object-replay-{j}.json',f'official-same-object-replay-{j}.log',f'audit-imported-endpoints-{j}.json',f'audit-imported-endpoints-{j}.log',f'AuditTarget{j}.lean','payload/sources/'+mod+'.lean','payload/lib/'+mod+'.olean'])
 targets.append((j,t))
payload={name:(G/name).read_bytes() for name in names}
payload['execution_at_snapshot.json']=mb
freeze=N/'source-freezes/e8-native-0005'
for p in sorted(freeze.iterdir()):
 if p.is_file():payload['source_freeze/'+p.name]=p.read_bytes()
assert blob(payload['source_pins.json'])=='2b22dcbf6b87a282557917dfad59abf78a5cc3a7'
assert len(payload['source_pins.json'])==144011 and sha(payload['source_pins.json'])=='b7b1657c765a64043931fd15ca4845fe99bd886b242b45168e423b48d5faf388'
assert sha(payload['native_context.json'])=='65787e592f13fab0e337954a27f6608d9aafc9ceb4c1262c6c6321d0198c6370'
bundle=payload['source_freeze/e8-native-0005.bundle']
assert len(bundle)==209700 and blob(bundle)=='46dd9c4b8a6e06a1eaf6576ad87bd5d33b34595f'
ctx=json.loads(payload['native_context.json']);assert sha(bundle)==ctx['source_bundle_sha256']=='0cee58d0604f5756b122ae0dd8df44d27d7c73cfe1e71951b721ce42957599a4'
assert payload['native_context.json']==payload['source_freeze/context.json']
inputs=json.loads(payload['accepted_input_modules.json']);assert len(inputs)==169
assert sha(payload['accepted_input_modules.json'])=='eb0df4bbfa2f1c6bffdcc14cda1b42e2351f3ea0201847fc43963a37c9f89f03'
assert sha(payload['accepted_input_intake_receipt.json'])=='eccf177c4e1c16458dfafdffc667783afe49f554e7b62ebad7de5dd13bdf8600'
assert inputs['P196.NeutralNineCap.DepthTwoProduction.Retained000000Count000064']['source_sha256']=='605f563f2a53b2abe567972de7a020d9bbe9e45a974f0097707d25471062df03'
assert inputs['P196.NeutralNineCap.DepthTwoProduction.Source000000Count000064']['source_sha256']=='3399079ce9b0e5cfba190a9d72ce595e6088b73eccb423091477ae4f16a1ffd5'
manifest={name:{'bytes':len(b),'sha256':sha(b)} for name,b in payload.items()}
summaries=[]
for j,t in targets:
 mod=t['module'].replace('.','/')
 assert manifest['payload/sources/'+mod+'.lean']['sha256']==t['source_sha256']
 assert manifest['payload/lib/'+mod+'.olean']['sha256']==t['object_sha256']
 for k in ['build','replay','endpoint_audit']:
  assert manifest[Path(t[k]['log']).name]['sha256']==t[k]['log_sha256']
  assert json.loads(payload[t[k]['name']+'.json'])==t[k]
 ep=t['endpoints'];assert len(ep)==1 and ep[0]==t['module'][5:]+'.valid'
 if j<64:
  start=64*(j+1);count=60 if start==4096 else 64;kind='retained'
  expected=f'P196.NeutralNineCap.DepthTwoProduction.Retained{start:06d}Count{count:06d}'
 else:
  start,count,kind=1088,64,'source'
  expected='P196.NeutralNineCap.DepthTwoProduction.Source001088Count000064'
 assert t['module']==expected
 summaries.append({'index':j,'module':t['module'],'kind':kind,'start':start,'count':count,'source_sha256':t['source_sha256'],'object_sha256':t['object_sha256'],'receipt_sha256':manifest[f'target-{j}.json']['sha256'],'endpoints':ep,'axioms':t['axioms'],'exits':{k:t[k]['exit_code'] for k in ['build','replay','endpoint_audit']},'seconds':{k:t[k]['seconds'] for k in ['build','replay','endpoint_audit']}})
assert [(t['start'],t['count']) for t in summaries if t['kind']=='retained']==[(3840,64),(3904,64),(3968,64),(4032,64),(4096,60)]
reference={'commit':PARENT_COMMIT,'report_prefix':'reports/research/EightPrefixCertificateNative/e8-native-0005/accepted-targets0-58','snapshot_sha256':sha(prior_raw),'publication_sha256':sha(prior_pub_raw),'archive_sha256':prior_pub['archive_sha256'],'archive_bytes':prior_pub['archive_bytes'],'archive_git_blob':'33224ceb5753d0bbb0d512d7ecca0449f4fe9462','included_target_indices':[0,58],'recopied_target_payloads':0}
summary={'schema':'e8-native-completed-targets-delta-v1','status':'ACCEPTED_TARGET_DELTA_BATCH_WAS_RUNNING','native_run_id':'e8-native-0005','native_source_commit':master['source_commit'],'native_source_tree':master['source_tree'],'native_context_sha256':sha(payload['native_context.json']),'native_context_git_blob':blob(payload['native_context.json']),'source_plan_sha256':sha(payload['source_pins.json']),'source_plan_git_blob':blob(payload['source_pins.json']),'source_bundle_sha256':sha(bundle),'source_bundle_bytes':len(bundle),'source_bundle_git_blob':blob(bundle),'snapshot_observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'original_master_sha256':sha(mb),'original_master_status':master['status'],'original_master_proof_gate_status':master['proof_gate_status'],'original_completed_prefix_count':len(prefix),'selected_target_indices':list(range(FIRST,STOP)),'selected_target_count':len(targets),'selected_audited_endpoint_count':sum(len(t['endpoints']) for _,t in targets),'targets':summaries,'previous_snapshot':reference,'original_input_pairs':169,'selected_retained_range':[3840,4156],'combined_retained_leaf_coverage':[0,4156],'combined_retained_leaf_count':65,'full_retained_inverse_typed_assembly':'UNCOMPILED_NOT_ASSERTED','selected_source_ranges':[[1088,1152]],'prior_native4_source_ranges':[[0,64]],'combined_selected_source_indices':128,'full_source_domain':219488,'later_source_calibration':'NOT_SELECTED_OR_ASSUMED','not_a_completed_intake':True,'full_batch_status':'NOT_ASSERTED','HeadRigid7':'NOT_ASSERTED','P196':'UNDECIDED','scope':'Only original passed targets59..64 are included. Targets0..58 remain in the referenced earlier snapshot. Full4156 retained leaf coverage is now preserved, while typed inverse assembly remains uncompiled. Only128 separate source indices are preserved across native4 and this delta. Original running master/context/plan remain unchanged; this is not a terminal batch or intake packet.'}
payload['SNAPSHOT.json']=(json.dumps(summary,indent=2)+'\n').encode()
manifest['SNAPSHOT.json']={'bytes':len(payload['SNAPSHOT.json']),'sha256':sha(payload['SNAPSHOT.json'])}
payload['FILES.json']=(json.dumps(manifest,indent=2)+'\n').encode()
OUT.mkdir(parents=True,exist_ok=False);zp=OUT/'accepted_targets59-64.zip'
with zipfile.ZipFile(zp,'x',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for name,b in sorted(payload.items()):
  i=zipfile.ZipInfo(name,(2026,12,23,0,0,0));i.create_system=3;i.external_attr=(stat.S_IFREG|0o644)<<16;i.compress_type=zipfile.ZIP_DEFLATED;z.writestr(i,b)
with zipfile.ZipFile(zp) as z:
 assert len(z.namelist())==len(payload)
 for name,b in payload.items():assert z.read(name)==b
for name in names:assert (G/name).read_bytes()==payload[name]
for p in sorted(freeze.iterdir()):
 if p.is_file():assert p.read_bytes()==payload['source_freeze/'+p.name]
for name in ['SNAPSHOT.json','FILES.json']:(OUT/name).write_bytes(payload[name])
publication={**summary,'archive_bytes':zp.stat().st_size,'archive_sha256':sha(zp.read_bytes()),'archive_filename':zp.name,'archive_path':str(zp),'archive_members':len(payload),'reference_snapshot_script_sha256':'d34345bf05c2939990355f51149a6db39e949723b27f018c4e82f8fb033abe1c','snapshot_script_sha256':sha(Path(__file__).read_bytes()),'new_proof_calls':0,'new_intake_calls':0,'graph_queries':0,'root_checkout_mutations':0}
(OUT/'publication.json').write_text(json.dumps(publication,indent=2)+'\n')
print(json.dumps({k:v for k,v in publication.items() if k!='targets'}))
