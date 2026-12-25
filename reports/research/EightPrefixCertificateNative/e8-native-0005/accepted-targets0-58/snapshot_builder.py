from pathlib import Path
import json,hashlib,zipfile,stat,datetime
N=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native')
G=N/'history/e8-native-0005'
OUT=N/'stage_publications/native5-accepted-prefix-v1'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
mb=(G/'execution.json').read_bytes();master=json.loads(mb)
if master['status']!='running':
 print(json.dumps({'status':'BATCH_ALREADY_TERMINAL_NO_SNAPSHOT','master_status':master['status'],'master_sha256':sha(mb),'completed_targets':len(master['completed_targets'])}));raise SystemExit(0)
plan=json.loads((G/'source_pins.json').read_bytes());order=plan['target_order'];prefix=[]
for name in order:
 t=master['targets'].get(name)
 if not t or t['status']!='passed' or t.get('stage')!='complete':break
 prefix.append(name)
count=min(len(prefix),64);assert count>=59
assert master['source_commit']=='c153291826596a789e898857bd65e7c9c6b800a0'
assert master['source_tree']=='fa21c836f72378cec6f75f2b865c5fce25fd74be'
assert master['reused_source_object_pairs']==169
names=['source_pins.json','native_context.json','accepted_input_source_pins.json','accepted_input_intake_receipt.json','accepted_input_modules.json','gate_controller.py','gate_utility.py','intake_source.py']
targets=[]
for j,name in enumerate(prefix[:count]):
 t=json.loads((G/f'target-{j}.json').read_bytes());assert t==master['targets'][name]
 assert t['module']==name and t['status']=='passed' and t['stage']=='complete'
 assert 'Retained' in name and name not in master['verified_import_bindings']
 for k in ['build','replay','endpoint_audit']:assert t[k]['status']=='passed' and t[k]['exit_code']==0 and not t[k]['wall_timeout']
 for k in ['source_unchanged','object_unchanged','object_unchanged_after_replay','strict_object_and_replayed_object_identical']:assert t[k] is True
 assert '-DwarningAsError=true' in t['build']['command']
 mod=name.replace('.','/')
 names.extend([f'target-{j}.json',f'strict-build-{j}.json',f'strict-build-{j}.log',f'official-same-object-replay-{j}.json',f'official-same-object-replay-{j}.log',f'audit-imported-endpoints-{j}.json',f'audit-imported-endpoints-{j}.log',f'AuditTarget{j}.lean','payload/sources/'+mod+'.lean','payload/lib/'+mod+'.olean'])
 targets.append(t)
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
ctx=json.loads(payload['native_context.json']);assert sha(bundle)==ctx['source_bundle_sha256']
assert payload['native_context.json']==payload['source_freeze/context.json']
assert len(json.loads(payload['accepted_input_modules.json']))==169
assert sha(payload['accepted_input_modules.json'])=='eb0df4bbfa2f1c6bffdcc14cda1b42e2351f3ea0201847fc43963a37c9f89f03'
assert sha(payload['accepted_input_intake_receipt.json'])=='eccf177c4e1c16458dfafdffc667783afe49f554e7b62ebad7de5dd13bdf8600'
manifest={name:{'bytes':len(b),'sha256':sha(b)} for name,b in payload.items()}
summaries=[]
for j,t in enumerate(targets):
 mod=t['module'].replace('.','/');assert manifest['payload/sources/'+mod+'.lean']['sha256']==t['source_sha256'];assert manifest['payload/lib/'+mod+'.olean']['sha256']==t['object_sha256']
 for k in ['build','replay','endpoint_audit']:
  assert manifest[Path(t[k]['log']).name]['sha256']==t[k]['log_sha256']
  stage=json.loads(payload[t[k]['name']+'.json']);assert stage==t[k]
 ep=t['endpoints'];assert len(ep)==1 and ep[0]==t['module'][5:]+'.valid'
 start=64*(j+1);length=60 if start==4096 else 64
 assert t['module']==f'P196.NeutralNineCap.DepthTwoProduction.Retained{start:06d}Count{length:06d}'
 summaries.append({'index':j,'module':t['module'],'start':start,'count':length,'source_sha256':t['source_sha256'],'object_sha256':t['object_sha256'],'receipt_sha256':manifest[f'target-{j}.json']['sha256'],'endpoints':ep,'axioms':t['axioms'],'exits':{k:t[k]['exit_code'] for k in ['build','replay','endpoint_audit']},'seconds':{k:t[k]['seconds'] for k in ['build','replay','endpoint_audit']}})
end=summaries[-1]['start']+summaries[-1]['count']
summary={'schema':'e8-native-completed-targets-snapshot-v1','status':'ACCEPTED_RETAINED_PREFIX_SNAPSHOT_BATCH_WAS_RUNNING','native_run_id':'e8-native-0005','native_source_commit':master['source_commit'],'native_source_tree':master['source_tree'],'native_context_sha256':sha(payload['native_context.json']),'native_context_git_blob':blob(payload['native_context.json']),'source_plan_sha256':sha(payload['source_pins.json']),'source_plan_git_blob':blob(payload['source_pins.json']),'source_bundle_sha256':sha(bundle),'source_bundle_bytes':len(bundle),'source_bundle_git_blob':blob(bundle),'snapshot_observed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'original_master_sha256':sha(mb),'original_master_status':master['status'],'original_master_proof_gate_status':master['proof_gate_status'],'original_completed_prefix_count':len(prefix),'selected_target_count':count,'selected_audited_endpoint_count':sum(len(t['endpoints']) for t in targets),'targets':summaries,'original_input_pairs':169,'accepted_selected_pairs_arithmetic':169+count,'selected_retained_range':[64,end],'prior_accepted_retained_range':[0,64],'combined_retained_leaf_coverage':[0,end],'not_a_completed_intake':True,'full_retained_inverse_typed_assembly':'PENDING_NOT_ASSERTED','source_calibration':'NOT_SELECTED_OR_ASSUMED','full_batch_status':'NOT_ASSERTED','P196':'UNDECIDED','scope':'Original exact selected target sources/objects plus all three completed proof stages. Original running master/context/plan remain unchanged. This is an accepted-prefix snapshot, not a terminal full-batch transport or accepted-intake packet. No selected original target was rerun.'}
payload['SNAPSHOT.json']=(json.dumps(summary,indent=2)+'\n').encode();manifest['SNAPSHOT.json']={'bytes':len(payload['SNAPSHOT.json']),'sha256':sha(payload['SNAPSHOT.json'])}
payload['FILES.json']=(json.dumps(manifest,indent=2)+'\n').encode()
OUT.mkdir(parents=True,exist_ok=False);zp=OUT/f'accepted_targets0-{count-1}.zip'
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
publication={**summary,'archive_bytes':zp.stat().st_size,'archive_sha256':sha(zp.read_bytes()),'archive_filename':zp.name,'archive_path':str(zp),'archive_members':len(payload),'reference_script_sha256':'a5b740e52334077837cb620402394e698bd2e6c495c58fac2c806c55421d4db6','snapshot_script_sha256':sha(Path(__file__).read_bytes()),'new_proof_calls':0,'new_intake_calls':0,'graph_queries':0,'root_checkout_mutations':0}
(OUT/'publication.json').write_text(json.dumps(publication,indent=2)+'\n')
print(json.dumps({k:v for k,v in publication.items() if k!='targets'}))
