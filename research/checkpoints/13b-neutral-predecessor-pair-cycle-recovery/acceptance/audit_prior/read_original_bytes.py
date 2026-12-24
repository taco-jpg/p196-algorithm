import hashlib,json,pathlib,zipfile,re
p=pathlib.Path('/tmp/p196_publication_paircycle_accepted')
a=p/'artifact'; out=pathlib.Path('/tmp/p196_audit_prior_paircycle')
expected=json.loads((out/'expected.json').read_text())
def h(b): return hashlib.sha256(b).hexdigest()
def record(path):
 b=path.read_bytes(); return {'sha256':h(b),'bytes':len(b)}
def write(path,obj):
 s=json.dumps(obj,ensure_ascii=False,indent=2)+'\n'; path.write_text(s); return record(path)
zpath=p/'P196_Neutral_Predecessor_PairCycle_Original_51679990208.zip'
zpin=record(zpath)
assert zpin=={'sha256':expected['zip_sha256'],'bytes':expected['zip_bytes']}
inventory={}
with zipfile.ZipFile(zpath) as z:
 names=[n for n in z.namelist() if not n.endswith('/')]
 assert len(names)==expected['payloads']==len(set(names))
 for n in names:
  assert not pathlib.PurePosixPath(n).is_absolute() and '..' not in pathlib.PurePosixPath(n).parts
  b=z.read(n); assert b==(a/n).read_bytes(),n
  inventory[n]={'sha256':h(b),'bytes':len(b)}
assert inventory==json.loads((p/'ACTUAL_MEMBER_CHECKS.json').read_text())
assert set(inventory)=={str(x.relative_to(a)) for x in a.rglob('*') if x.is_file()}
I=json.loads((a/'inputs.json').read_text())
IC=json.loads((a/'input_check.json').read_text())
R=json.loads((a/'verification.json').read_text())
W=json.loads((a/'wrapper_receipt.json').read_text())
assert record(a/'inputs.json')['sha256']==expected['inputs_sha256']
assert I['source_closure']==expected['source_closure']
assert I['unchanged_policy_sha256']==expected['policy']==IC['policy_sha256']
assert IC['status']=='INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION'
assert IC['modules']==I['source_closure'] and IC['module_count']==123
assert R['status']=='passed' and not R['errors']
assert R['source_commit']==IC['head']==expected['source_commit']
assert R['base']==IC['base']==I['base']
assert R['verification_script_sha256']==expected['policy']['tools/verify.py']==W['official_verifier_sha256']
assert R['verification_support_sha256']['lean_source.py']==expected['policy']['tools/lean_source.py']
assert record(a/'verification.json')['sha256']==W['official_report_sha256']
assert record(a/'verification.log')['sha256']==W['log_sha256']
assert W['status']=='PASS' and W['exit_code']==0
assert W['virtual_memory_limit_bytes']==8589934592
assert W['per_process_cpu_limit_seconds']==1200 and W['per_native_process_wall_limit_seconds']==1210
assert W['cpu_affinity']==[0] and W['whole_gate_wall_limit_seconds']==19500
sourcepins={}
for m,v in I['source_closure'].items():
 path=a/'source'/v['path']; pin=record(path)
 assert pin['sha256']==v['sha256']==IC['modules'][m]['sha256']==R['source_modules_sha256'][m],m
 sourcepins[m]={'path':v['path'],**pin}
assert len(sourcepins)==123
assert len([n for n in inventory if n.startswith('source/')])==123
recovery='research/checkpoints/13b-neutral-predecessor-pair-cycle-recovery/'
for name in ['check_inputs.py','run_verification.py','WORKFLOW.pending.yml','accepted_predecessor_proof_bundle.json','TEMPLATE_DELTA.json','ACTUAL_SOURCE_READBACK.json','SOURCE_PROVENANCE.json']:
 assert record(a/name)['sha256']==I['file_sha256'][recovery+name]
registry={}
for path,sha in expected['registries'].items():
 f=p/'original_evidence'/pathlib.Path(path).name
 assert record(f)['sha256']==sha==I['file_sha256'][path]
 registry.update(json.loads(f.read_text()))
assert record(p/'original_evidence/prelaunch_peer.json')['sha256']==expected['prelaunch_peer_sha256']
targets=I['target_modules']
assert set(targets)==set(R['requested_build_modules'])==set(W['objects'])
ph=R['phases']
assert all(ph[k]['status']=='passed' and not ph[k].get('errors',[]) for k in ['rules','build','kernel_replay','axioms'])
assert ph['build']['selected_module_count']==2 and ph['build']['returncode']==0
kr=ph['kernel_replay']
assert kr['module_count']==kr['requested_replay_count']==2
assert kr['accepted_unchanged_count']==kr['incomplete_count']==0 and kr['batch_size']==1
assert set(kr['accepted_module_keys'])==set(targets)
assert ph['axioms']['endpoint_entries_checked']==5
objects={}
for m,v in W['objects'].items():
 pin=record(a/'objects'/pathlib.Path(m.replace('.','/')+'.olean'))
 assert pin['sha256']==v['object_sha256'] and pin['bytes']==v['object_bytes'] and pin['bytes']>0
 assert v['object_exists'] is True and v['source_sha256']==sourcepins[m]['sha256']
 objects[m]={**pin,'source_sha256':v['source_sha256'],'replay_key':kr['accepted_module_keys'][m]}
assert objects['P196.NeutralNineBoundaryClock.PredecessorTrace.PairCycle']['sha256']==expected['pair_object_sha256']
assert objects['P196.NeutralNineBoundaryClock.PredecessorTrace.PairCycle']['source_sha256']==expected['pair_source_sha256']
assert objects['P196.NeutralNineBoundaryClock.PredecessorTrace.Positive']['source_sha256']=='9adc7122031eb0749f399c672cd43acb39c0a78d6d69bd46504a2240fe760327'
assert objects['P196.NeutralNineBoundaryClock.PredecessorTrace.Positive']['sha256']=='457f7b19db5540d2b27b2c9005c584eb564cdb6e7441d4a512b5bf9b3dbc3a89'
audits={}
log=(a/'verification.log').read_text()
for proj,x in R['endpoint_audits'].items():
 assert set(x['requested'])==set(registry[proj]['endpoints'])==set(x['observed_axioms'])
 for endpoint,axs in x['observed_axioms'].items():
  assert set(axs)<=set(R['allowed_axioms'])
  match=re.search(re.escape("'"+endpoint+"' depends on axioms: [")+r"([^\]]*)\]",log)
  assert match,endpoint
  visible=[s.strip() for s in match.group(1).split(',') if s.strip()]
  assert visible==axs
  audits[endpoint]={'axioms':axs,'official_report':True,'original_gate_log':True}
assert len(audits)==5
J=json.loads((p/'original_evidence/job_status.json').read_text())['jobs']
assert len(J)==1
j=J[0]
assert j['id']==159752827793 and j['run_id']==51679990208 and j['status']=='completed'
steps={s['name']:s['conclusion'] for s in j['steps']}
assert steps['Verify exact inputs with unchanged official contribution gate']=='success'
assert steps['Run repository tooling regression tests']=='success'
assert steps['Run unchanged repository maintenance checks']=='failure'
assert steps['Preserve exact source, successful or incomplete gate evidence']=='success'
assert steps['Preserve authentic build and replay progress']=='success'
joblog=(p/'original_evidence/job.log').read_text()
assert expected['zip_sha256'] in joblog and 'Artifact ID 17806552131' in joblog
assert "tools/audit_checkpoints.py': [Errno 2]" in joblog
assert 'Cache saved with key:' in joblog
evidence={str(f.relative_to(p)):record(f) for f in [a/'inputs.json',a/'input_check.json',a/'verification.json',a/'verification.log',a/'wrapper_receipt.json',a/'native_process_watchdog.json',p/'original_evidence/job.log',p/'original_evidence/job_status.json',p/'original_evidence/prelaunch_peer.json',p/'original_evidence/NeutralNinePredecessorPairCycle.json',p/'original_evidence/NeutralNinePositivePredecessor.json',p/'ACTUAL_MEMBER_CHECKS.json']}
memberpin=write(p/'member_inventory.json',inventory)
intake={
 'schema':'p196-pair-cycle-original-byte-intake-v1','status':'PASS_ACTUAL_ORIGINAL_BYTES',
 'reviewer':'audit_prior','source_commit':expected['source_commit'],'run_id':51679990208,'job_id':159752827793,
 'artifact':{'id':17806552131,'zip_file':zpath.name,**zpin,'payloads':139},
 'all_original_and_extracted_payloads_byte_equal':True,'member_inventory':memberpin,
 'source_count':123,'source_pins':sourcepins,'objects':objects,'endpoint_audits':audits,
 'official_phases':ph,'evidence':evidence,'seconds':W['seconds'],
 'protected_policy_binding':{'input_check_hashes':IC['policy_sha256'],'verifier_source_sha256':R['verification_script_sha256'],'meaning':'Verifier source identity; no separate checker binary digest is claimed.'},
 'unchanged_sources':'121 accepted base sources and one exact accepted Positive recovery; PairCycle is the only new theorem source.',
 'workflow':{'conclusion':j['conclusion'],'steps':steps,'later_failure':'Missing tools/audit_checkpoints.py after actual official gate and tooling PASS. No rollback of the accepted mathematical evidence.'},
 'limits':{'wrapper_native_attempt_status':W['native_attempt_status'],'interpretation':'This inherited prelaunch label is preserved verbatim; current actual completion is given by original report, wrapper exit0, objects and job steps.'},
 'executed_by_reviewer':{'byte_and_metadata_read':True,'download':False,'compiler':False,'replay':False,'query':False,'model':False,'helper':False},
 'P196_verdict':'UNRESOLVED'}
ip=write(p/'ACTUAL_BYTE_INTAKE.json',intake)
manifest={
 'schema':'p196-pair-cycle-final-manifest-v1','status':'ACTUAL_STRICT_MATHEMATICAL_PASS',
 'source_commit':expected['source_commit'],'prepared_candidate':expected['candidate'],
 'run_id':51679990208,'job_id':159752827793,'artifact':intake['artifact'],
 'intake':{'path':'ACTUAL_BYTE_INTAKE.json',**ip},'member_inventory':{'path':'member_inventory.json',**memberpin},
 'original_evidence':evidence,'source_count':123,'source_pins':sourcepins,'objects':objects,
 'new_source_count':1,'accepted_source_recovery_count':1,'fresh_replay_count':2,
 'endpoint_audit_count':5,'new_endpoint_audit_count':3,'endpoint_audits':audits,
 'official_phases':ph,'seconds':W['seconds'],'toolchain':R['toolchain'],'compiler_version':R['compiler_version'],
 'source_semantic_peer':{'commit':expected['semantic_peer_ref'],'sha256':expected['source_peer_sha256']},
 'prelaunch_peer':{'commit':expected['prelaunch_peer_ref'],'path':recovery+'reviews/audit_prior_prelaunch_review.json','sha256':expected['prelaunch_peer_sha256']},
 'scope':'Necessary cycle on the SAME actual boundary/predecessor pair, width20 and explicit odd carry preservation. Every edge includes genuine227-to0; no projected-cycle converse or P196 verdict.',
 'software_scope':'No helper or runtime control was executed or accepted by this theorem gate.',
 'workflow':intake['workflow'],'protected_policy_binding':intake['protected_policy_binding'],
 'P196_verdict':'UNRESOLVED'}
mp=write(p/'FINAL_MANIFEST.json',manifest)
peer={
 'schema':'p196-pair-cycle-final-independent-semantic-binding-v1','status':'PASS_ACCEPTED_UNCHANGED_SOURCE_AND_ORIGINAL_BYTE_BINDING',
 'reviewer':'audit_prior','source_commit':expected['source_commit'],
 'manifest':{'path':'FINAL_MANIFEST.json',**mp},'intake':{'path':'ACTUAL_BYTE_INTAKE.json',**ip},
 'original_semantic_peer_sha256':expected['source_peer_sha256'],'prelaunch_peer_sha256':expected['prelaunch_peer_sha256'],
 'source_sha256':expected['pair_source_sha256'],'object':objects['P196.NeutralNineBoundaryClock.PredecessorTrace.PairCycle'],
 'source_delta':'NONE: actual source is byte-identical to source-semantic peer a94f and prelaunch63179.',
 'semantic_findings':[
  'The supplied refined boundary S is unchanged; a single N from accepted extend_actual_trace supplies both ends of every edge.',
  'Good retains refined boundary, good predecessor and pinned predecessor. Edge retains accepted refined boundary, predecessor, positive, entering and leaving relations.',
  'True prefix inlet and optional predecessor, including run19 None and cropped entry/exit cases, are retained with each accepted endpoint premise.',
  'Original physical LeftCaps228, width20 at all228 phases and actual odd carry preservation remain explicit. No period76 row equality is assumed.',
  'The literal next function is (t+1)%228; closing_edge returns to the identical phase0 boundary and predecessor pair.',
  'This is a necessary projected paired cycle; no cap witness, converse, census or global P196 result is asserted.'
 ],
 'actual_gate':{'status':'passed','seconds':W['seconds'],'fresh_replays':2,'inventories':audits},
 'byte_binding':{'zip':zpin,'payloads':139,'source_pins':123,'nonempty_objects':2,'all_original_extracted_payloads_equal':True},
 'separate_workflow_failure':intake['workflow']['later_failure'],
 'software_not_promoted':'The helper remains separately source-reviewed; no software-control or production claim follows from this mathematical gate.',
 'executed_by_reviewer':intake['executed_by_reviewer'],'P196_verdict':'UNRESOLVED'}
pp=write(p/'audit_prior_final_semantic_binding.json',peer)
print(json.dumps({'status':'PASS','manifest':mp,'intake':ip,'peer':pp,'member_inventory':memberpin,'sources':123,'objects':2,'axioms':5,'payloads':139,'source_commit':expected['source_commit']}))
