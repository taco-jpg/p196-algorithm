from pathlib import Path
import hashlib,json,zipfile
r=Path('/tmp/p196_publication_right6_batch03_accepted');a=r/'artifact'
h=lambda b:hashlib.sha256(b).hexdigest()
read=lambda p:json.loads(p.read_text())
save=lambda p,x:p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
e=read(r/'EXPECTED.json');spec=e['inputs']
archive=r/'P196_RIGHT6_Batch03_Accepted_51670634810.zip';zipdata=archive.read_bytes()
assert h(zipdata)==e['artifact']['sha256'] and len(zipdata)==e['artifact']['bytes']
inventory={}
with zipfile.ZipFile(archive) as z:
 names=z.namelist()
 assert len(names)==len(set(names)) and z.testzip() is None
 for name in names:
  p=Path(name);assert not p.is_absolute() and '..' not in p.parts
  data=z.read(name);dst=a/p;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data)
  assert dst.read_bytes()==data,name
  inventory[name]={'sha256':h(data),'bytes':len(data)}
save(r/'member_inventory.json',inventory)
rep=read(a/'verification.json');wrap=read(a/'wrapper_receipt.json');ic=read(a/'input_check.json')
assert h((a/'inputs.json').read_bytes())==e['inputs_sha256']
assert read(a/'inputs.json')==spec
assert ic['status']=='INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION'
assert ic['modules']==spec['source_closure'] and ic['policy_sha256']==spec['unchanged_policy_sha256']
assert ic['accepted_dependency_objects_checked']==len(spec['accepted_dependency_objects'])==41
assert ic['head']==e['head'] and ic['base']==spec['base']
assert len(spec['source_closure'])==166
assert {n for n in inventory if n.startswith('source/') and n.endswith('.lean')}=={'source/'+x['path'] for x in spec['source_closure'].values()}
for module,x in spec['source_closure'].items():
 assert inventory['source/'+x['path']]['sha256']==x['sha256'],module
 assert rep['source_modules_sha256'][module]==x['sha256'],module
for path,want in spec['file_sha256'].items():
 candidate=Path(path).name
 if candidate in inventory:assert inventory[candidate]['sha256']==want,path
assert wrap==e['observed_wrapper']
assert wrap['status']=='PASS' and wrap['exit_code']==0 and rep['status']=='passed'
assert rep['source_commit']==e['head']
assert rep['verification_script_sha256']==spec['unchanged_policy_sha256']['tools/verify.py']==wrap['official_verifier_sha256']
assert rep['verification_support_sha256']['lean_source.py']==spec['unchanged_policy_sha256']['tools/lean_source.py']
assert rep['toolchain']=='leanprover/lean4:v4.19.0'
assert wrap['official_report_sha256']==h((a/'verification.json').read_bytes())
assert wrap['log_sha256']==h((a/'verification.log').read_bytes())
assert wrap['cpu_affinity']==[0]
assert wrap['virtual_memory_limit_bytes']==8589934592
assert wrap['per_process_cpu_limit_seconds']==1200
assert wrap['per_native_process_wall_limit_seconds']==1210
assert wrap['whole_gate_wall_limit_seconds']==19500
assert wrap['command'][2:4]==['--changed',spec['base']]
targets=spec['target_modules']
assert len(targets)==16 and set(rep['requested_build_modules'])==set(targets)
assert set(wrap['objects'])==set(targets)
assert {n for n in inventory if n.endswith('.olean')}=={'objects/'+m.replace('.','/')+'.olean' for m in targets}
for module in targets:
 obj=wrap['objects'][module];data=(a/'objects'/Path(*module.split('.'))).with_suffix('.olean').read_bytes()
 assert obj['object_exists'] and len(data)==obj['object_bytes'] and len(data)>0
 assert h(data)==obj['object_sha256']
 assert obj['source_sha256']==spec['source_closure'][module]['sha256']
for phase in ['rules','build','kernel_replay','axioms']:assert rep['phases'][phase]['status']=='passed',phase
kr=rep['phases']['kernel_replay']
assert kr['requested_replay_count']==kr['module_count']==16
assert kr['accepted_unchanged_count']==kr['incomplete_count']==0
assert set(kr['accepted_module_keys'])==set(targets)
assert rep['requested_audit_projects']==['NeutralNineRightWidthSixLeafBatch03']
audits={k:rep['endpoint_audits'][k] for k in rep['requested_audit_projects']}
observed=audits['NeutralNineRightWidthSixLeafBatch03']['observed_axioms']
expected={'NeutralNineRightWidthSix.chunk'+str(i).zfill(3)+'_rejected' for i in spec['selected_chunk_indexes']}
assert set(observed)==expected and all(axioms==[] for axioms in observed.values())
assert rep['phases']['axioms']['endpoint_entries_checked']==16
selected=spec['selected_chunk_indexes'];prior=spec['previously_accepted_excluded']
assert len(selected)==16 and len(prior)==18 and not set(selected)&set(prior)
assert spec['selected_frozen_rows']==512
assert spec['Data40_selected_for_reverification'] is False and spec['Closed_selected_for_reverification'] is False
assert spec['old_accepted_leaves_selected'] is False
job=read(r/'original_evidence/job_status.json')['jobs'][0]
assert job['id']==e['job'] and job['status']=='completed'
steps={s['name']:s for s in job['steps']}
for name in ['Verify exact inputs with unchanged official contribution gate','Run repository tooling regression tests','Preserve authentic build and replay progress']:
 assert steps[name]['conclusion']=='success',name
raw=(r/'original_evidence/job.log').read_text()
assert e['artifact']['sha256'] in raw and wrap['official_report_sha256'] in raw and wrap['log_sha256'] in raw
assert job['conclusion']=='failure' and e['later_failure_marker'] in raw
artifact=dict(e['artifact'],members=len(inventory));objects=wrap['objects']
intake={'schema':'p196-right6-leaf-batch03-actual-byte-intake-v1','status':'PASS','reviewer':'13b/publication_audit','artifact':artifact,'every_original_member_and_extracted_byte_verified':True,'source_closure_count':166,'unchanged_accepted_parent_count':150,'targets':targets,'objects':objects,'report_sha256':h((a/'verification.json').read_bytes()),'log_sha256':h((a/'verification.log').read_bytes()),'wrapper_sha256':h((a/'wrapper_receipt.json').read_bytes()),'raw_job_sha256':h((r/'original_evidence/job.log').read_bytes()),'inventory_sha256':h((r/'member_inventory.json').read_bytes()),'input_sha256':h((a/'inputs.json').read_bytes()),'phases':rep['phases'],'endpoint_audits':audits,'prelaunch_peer_sha256':e['prelaunch_peer_sha256'],'accepted_dependency_object_guard_count':41,'source_delta':'none','whole_workflow_pass':False,'later_failure':e['later_failure'],'actions':{'compiler':0,'checker':0,'query':0,'production':0}}
save(r/'ACTUAL_BYTE_INTAKE.json',intake)
manifest={'schema':'p196-right6-leaf-batch03-final-manifest-v1','status':'PASS_ACTUAL_STRICT_GATE_AND_COMPLETE_ORIGINAL_BYTE_INTAKE','head':rep['source_commit'],'base':spec['base'],'run_id':e['run'],'job_id':e['job'],'seconds':wrap['seconds'],'artifact':artifact,'source_closure':spec['source_closure'],'source_closure_count':166,'new_sources':spec['new_lean_sources'],'objects':objects,'actual_byte_intake_sha256':h((r/'ACTUAL_BYTE_INTAKE.json').read_bytes()),'verification':{'report_sha256':intake['report_sha256'],'log_sha256':intake['log_sha256'],'wrapper_sha256':intake['wrapper_sha256'],'raw_job_sha256':intake['raw_job_sha256'],'phases':rep['phases'],'endpoint_audits':audits,'toolchain':rep['toolchain'],'compiler_version':rep['compiler_version'],'official_verifier_sha256':wrap['official_verifier_sha256']},'prelaunch_peer_sha256':e['prelaunch_peer_sha256'],'accepted_dependency_objects':spec['accepted_dependency_objects'],'selected_chunk_indexes':selected,'selected_frozen_rows':512,'previously_accepted_excluded':prior,'cumulative_accepted_chunk_count':34,'cumulative_accepted_frozen_rows':1082,'remaining_chunk_count':454,'remaining_frozen_rows':14528,'source_delta':'none','scope':e['scope'],'whole_workflow_pass':False,'later_workflow_failure':e['later_failure'],'no_accepted_Data40_or_Closed_target_reverification':True,'query_or_production_actions':0,'P196_verdict':'UNRESOLVED'}
save(r/'FINAL_MANIFEST.json',manifest)
print(json.dumps({'status':'PASS','path':str(r),'manifest_sha256':h((r/'FINAL_MANIFEST.json').read_bytes()),'intake_sha256':h((r/'ACTUAL_BYTE_INTAKE.json').read_bytes()),'seconds':wrap['seconds'],'members':len(inventory),'sources':166,'objects':len(objects),'fresh_replays':16,'axiom_free_endpoints':16,'cumulative_rows':1082}))
