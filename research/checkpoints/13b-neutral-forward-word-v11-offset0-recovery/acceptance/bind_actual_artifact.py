from pathlib import Path
import json, hashlib, zipfile, re
p=Path('/tmp/p196_publication_forward144A_accepted')
o=p/'original'; f=p/'frozen'
H=lambda b:hashlib.sha256(b).hexdigest()
def J(q):return json.loads(q.read_text())
def save(name,d):
 b=(json.dumps(d,indent=2,ensure_ascii=False)+'\n').encode();(f/name).write_bytes(b)
 return {'path':str(f/name),'sha256':H(b),'bytes':len(b)}
zbytes=(p/'packet.zip').read_bytes()
assert len(zbytes)==607318 and H(zbytes)=='375eb262adc36b0966d6ff43f559c22b022167c36c9014cbe42badff76f17186'
members={}
with zipfile.ZipFile(p/'packet.zip') as z:
 names=z.namelist();assert len(names)==len(set(names))==136
 for n in names:
  pp=Path(n);assert not pp.is_absolute() and '..' not in pp.parts and not n.endswith('/')
  b=z.read(n);assert (o/n).read_bytes()==b
  members[n]={'sha256':H(b),'bytes':len(b)}
spec=J(o/'inputs.json'); pre=J(o/'input_check.json'); report=J(o/'verification.json'); wrap=J(o/'wrapper_receipt.json')
parent=J(f/'PARENT_INPUTS.json'); registry=J(f/'registry.json'); review=J(f/'SOURCE_PRELAUNCH_REVIEW.json')
assert H((o/'inputs.json').read_bytes())=='6ff3ac725551adac5e40db3a4048d53375c1905cf55e0ea4486408121fc79ef1'
assert H((f/'SOURCE_PRELAUNCH_REVIEW.json').read_bytes())=='ca56e4d71d78607676ceb8adaae37e7bcb73ec69604886e9619b15e5226ab2f7'
assert H((f/'registry.json').read_bytes())=='d11da3d6208681f401297ba59eb0e5e88a99502fa6bb4677b71eca1ea932c29e'
assert wrap['status']=='PASS' and wrap['exit_code']==0 and report['status']=='passed' and not report['errors']
assert spec['base']==report['base']==pre['base']=='ffd14e1a64fa9354de4db46e38bd6a98b1fcf1ba'
assert report['source_commit']==pre['head']=='7bcf0d0b4c13399691809a66ffe03548686e5706'
for phase in ['rules','build','kernel_replay','axioms']:
 assert report['phases'][phase]['status']=='passed'
assert wrap['official_report_sha256']==H((o/'verification.json').read_bytes())
assert wrap['log_sha256']==H((o/'verification.log').read_bytes())
assert wrap['official_verifier_sha256']==report['verification_script_sha256']==spec['unchanged_policy_sha256']['tools/verify.py']
assert wrap['virtual_memory_limit_bytes']==8589934592 and wrap['per_process_cpu_limit_seconds']==1200 and wrap['per_native_process_wall_limit_seconds']==1210
assert pre['policy_sha256']==spec['unchanged_policy_sha256']
assert pre['status']=='INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION'
closure=spec['source_closure'];targets=spec['target_modules']
assert len(closure)==116 and pre['module_count']==116 and pre['modules']==closure
assert len(targets)==8 and set(targets)==set(wrap['objects'])==set(report['requested_build_modules'])
sources={};inherited=0
for m,pin in closure.items():
 b=(o/'source'/pin['path']).read_bytes()
 assert H(b)==pin['sha256']==report['source_modules_sha256'][m]
 assert spec['file_sha256'][pin['path']]==pin['sha256']
 sources[m]={'path':pin['path'],'sha256':pin['sha256'],'bytes':len(b)}
 if m not in targets:
  assert parent['source_closure'][m]==pin
  inherited+=1
assert inherited==108
assert set(x.relative_to(o/'source').as_posix() for x in (o/'source').rglob('*.lean'))==set(x['path'] for x in closure.values())
project=registry['NeutralNineForwardWordV11Box0']
assert set(project['modules'])==set(targets)
aud=report['endpoint_audits']['NeutralNineForwardWordV11Box0']
assert set(project['endpoints'])==set(aud['requested'])==set(aud['observed_axioms']) and len(aud['observed_axioms'])==8
for endpoint,axioms in aud['observed_axioms'].items():
 if '.checked_part' in endpoint:assert axioms==[]
 else:assert axioms==['propext','Quot.sound']
 assert set(axioms)<=set(report['allowed_axioms'])
replay=report['phases']['kernel_replay']
assert replay['requested_replay_count']==replay['module_count']==8
assert replay['accepted_unchanged_count']==replay['incomplete_count']==0 and not replay['errors']
assert set(replay['accepted_module_keys'])==set(targets)
pairs={}
for m,v in wrap['objects'].items():
 op='objects/'+m.replace('.','/')+'.olean';b=(o/op).read_bytes()
 assert v['object_exists'] and len(b)>0 and len(b)==v['object_bytes'] and H(b)==v['object_sha256']
 assert v['source_sha256']==sources[m]['sha256']
 pairs[m]={**sources[m],'object_path':op,'object_sha256':H(b),'object_bytes':len(b),'replay_acceptance_key':replay['accepted_module_keys'][m]}
assert H((o/'ORIGINAL_INPUT.json').read_bytes())=='a02fa371bd1cdab2dd6f6ef98177fe1bf4ae2f9387f7dff6cb705a742a7dd24c'
assert H((o/'ORIGINAL_COMPUTATIONAL_RESULT.json').read_bytes())=='608a90316b9f08c89e910e25482802b175d8ccda9d6d41c9c26122c2fbfee3b8'
raw=(f/'raw_job.log').read_text()
assert H((f/'raw_job.log').read_bytes())=='f4a77f2e1fa6592fd38ed37d76abe2c6f9f03dcfb27aa0c745f10093ea65296c'
assert 'audit_checkpoints.py' in raw and 'No such file or directory' in raw
receipts={n:members[n] for n in ['inputs.json','input_check.json','verification.json','verification.log','wrapper_receipt.json','native_process_watchdog.json','check_inputs.py','run_verification.py','WORKFLOW.pending.yml','ORIGINAL_INPUT.json','ORIGINAL_COMPUTATIONAL_RESULT.json']}
inv=save('SOURCE_INVENTORY.json',sources)
intake=save('ACTUAL_BYTE_INTAKE.json',{
 'status':'ORIGINAL_ARTIFACT_SOURCE_OBJECT_AND_OFFICIAL_RECEIPT_BYTES_VERIFIED',
 'artifact_id':17791494783,'run_id':51645438188,'job_id':159638100650,
 'zip_sha256':H(zbytes),'zip_bytes':len(zbytes),'local_packet':str(p/'packet.zip'),
 'member_count':len(members),'members':members,'source_closure_count':116,
 'inherited_source_pins_unchanged':108,'source_object_pairs':pairs,
 'four_official_phases':'PASS','fresh_official_replays':8,'incomplete_replays':0,
 'observed_axioms':aud['observed_axioms'],'raw_job_sha256':H((f/'raw_job.log').read_bytes()),
 'compiler_repeated':False,'checker_repeated':False,'exploratory_query_repeated':False,
 'production_state_modified':False,'P196_verdict':'UNRESOLVED'})
manifest=save('FINAL_MANIFEST.json',{
 'schema':1,'status':'COMPILE_REPLAY_PASS_PENDING_FINAL_INDEPENDENT_REVIEW',
 'scope':'Exact 144-word neutral LEFT20 phase-zero box [8,17,10,x,12,y,12] ++ 9^13, x=6..17, y=7..18; original228 physical return.',
 'source_commit':report['source_commit'],'accepted_parent':spec['base'],'run_id':51645438188,'job_id':159638100650,
 'seconds':wrap['seconds'],'targets':pairs,'source_closure_count':116,'source_inventory':inv,
 'inherited_source_pins_unchanged':108,'registered_endpoints':project['endpoints'],
 'observed_axioms':aud['observed_axioms'],'official_phases':report['phases'],'receipts':receipts,
 'artifact':{'id':17791494783,'bytes':len(zbytes),'sha256':H(zbytes),'members':136,'local_path':str(p/'packet.zip')},
 'actual_byte_intake':intake,'source_prelaunch_review_sha256':H((f/'SOURCE_PRELAUNCH_REVIEW.json').read_bytes()),
 'registry_sha256':H((f/'registry.json').read_bytes()),'raw_job_sha256':H((f/'raw_job.log').read_bytes()),
 'unchanged_policy_sha256':spec['unchanged_policy_sha256'],'query_repeat_forbidden':True,
 'workflow_status':'FAILURE_AFTER_STRICT_MATH_PASS','post_gate_failure':'Missing historical tools/audit_checkpoints.py; catalog, references and tooling had passed.',
 'production_state_modified':False,'P196_verdict':'UNRESOLVED'})
print(json.dumps({'manifest':manifest,'intake':intake,'source_inventory':inv,'pairs':pairs,'observed_axioms':aud['observed_axioms']}))
