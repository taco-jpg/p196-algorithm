from pathlib import Path
import hashlib,json,re
R=Path(__file__).resolve().parent;O=R/'original36_acceptance';O.mkdir(exist_ok=True)
E=R/'original36_receipts';S=Path('/workspace/scratch/ffba608bf883/provenance/completion36_assembly/frozen')
P=R/'original35_acceptance/accepted501_core.json'
sha=lambda b:hashlib.sha256(b).hexdigest()
j=lambda p:json.loads(p.read_text())
checks=[]
def ck(n,v):
 checks.append({'check':n,'pass':bool(v)});assert v,n
prior=j(P);manifest=j(S/'manifest.json');gate=j(E/'new_target_gate/receipt.json');intake=j(E/'intake.json')
ck('prior501_core',sha(P.read_bytes())=='794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77' and len(prior['pairs'])==501)
ck('original36_gate_pin',sha((E/'new_target_gate/receipt.json').read_bytes())=='089ed8565bcc1be7507d16f4af4c8c7661e47c16afd892f6550922797ddacd94')
ck('requested24_order',[t['module'] for t in gate['targets']]==[t['module'] for t in manifest['targets']]==gate['requested_new_modules'])
ck('no_prior_proof_replay',gate['accepted_dependency_compilations_in_this_gate']==gate['accepted_dependency_replays']==intake['accepted_source_compilations']==intake['accepted_object_replays']==0)
ck('exact_prior_count',gate['accepted_object_pairs_unchanged']==intake['reused_pair_count']==501)
ck('intake_bound',sha((E/'intake.json').read_bytes())==gate['intake_receipt_sha256'])

ck('exact_manifest',sha((S/'manifest.json').read_bytes())=='c915228876238c015b08070cddf8be8d94e4ff508a6ba71c5df2699a2ab81e94')
ck('prepare_plan_agrees',j(E/'prepare_status.json')['plan_sha256']==gate['plan_sha256']=='542ea8012006e042b3aa2bd6c01b4fd47b7997b3c7435c67569208e5e961d2d7')
ck('actual_native_head',j(R/'completion36_terminal_run.json')['head_sha']=='e93ebf8f64f29fc8703b26f482e685a881cb9adc' and j(R/'completion36_terminal_run.json')['id']==51818078399 and j(R/'completion36_terminal_run.json')['run_attempt']==1)
ck('whole_native_failure',j(R/'completion36_terminal_run.json')['conclusion']=='failure' and gate['status']=='FAILED_INDIVIDUAL_RESULTS_PRESERVED')
ck('original_artifact_metadata',any(a['id']==17860712870 and a['size_in_bytes']==153528871 and a['digest']=='sha256:c4db6749790229c5ad5781f816f1c6cd2e630cf7046b4861e15560def4a7cca1' for a in j(R/'completion36_terminal_artifacts.json')['artifacts']))
ck('original_log_sha',sha((R/'original36_job160198367334.log').read_bytes())=='c92a2fedc9f749a353778432f5d3dbeaeb101bd3f7bdbd92b2f1645f66ea0189')

allowed={'propext','Classical.choice','Quot.sound'};accepted={x['module'] for x in prior['pairs']};added=[];details=[];failed=[];blocked=[];audits=0
base='/home/runner/work/_temp/p196_exact501_completion36/'
for t,m in zip(gate['targets'],manifest['targets']):
 n=t['module'];b=(S/m['source_path']).read_bytes()
 ck(n+':source',sha(b)==m['source_sha256']==t['source_sha256'] and len(b)==m['source_utf8_bytes'])
 ck(n+':endpoints',t['endpoints']==m['endpoints'])
 missing=[x for x in m['imports'] if x.startswith('P196.') and x not in accepted]
 if t['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS':
  ck(n+':blocked_exact',t['missing_imports']==missing and bool(missing) and 'builder_receipt' not in t and not t.get('object_sha256'));blocked.append(n);continue
 ck(n+':imports_available',not missing)
 rel=t['builder_receipt'].removeprefix(base);ck(n+':receipt_relative',rel!=t['builder_receipt'])
 rb=(E/rel).read_bytes();v=json.loads(rb)
 ck(n+':receipt_sha',sha(rb)==t['builder_receipt_sha256'])
 ck(n+':receipt_source',v['module']==n and v['source_sha256']==t['source_sha256'] and v['source_unchanged'] is True)
 ck(n+':tools',v['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and v['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
 if t['status']=='FAILED_NOT_ACCEPTED':
  ck(n+':failed_unaccepted',v['passed'] is False and v['steps'][0]['exit_code']!=0 and not t.get('object_sha256'));failed.append(n);continue
 ck(n+':pass_status',t['status']=='PASSED' and v['passed'] is True and v['axiom_audit_passed'] is True)
 ck(n+':same_object',v['olean_sha256']==t['object_sha256'] and re.fullmatch('[0-9a-f]{64}',t['object_sha256']))
 ck(n+':strict_stages',[s['name'] for s in v['steps']]==['compile','official_kernel_replay'] and all(s['exit_code']==0 for s in v['steps']) and '-j1' in v['steps'][0]['command'] and v['steps'][1]['command'][-1]==n)
 ck(n+':fresh_import_audit',t['imported_endpoint_audit']['exit_code']==0 and t['imported_endpoint_audit']['error_class'] is None)
 ck(n+':all_endpoint_keys',set(v['axioms'])==set(t['imported_endpoint_axioms'])==set(m['endpoints']))
 for ep in m['endpoints']:
  ck(n+':axioms:'+ep,set(v['axioms'][ep])==set(t['imported_endpoint_axioms'][ep]) and set(v['axioms'][ep])<=allowed)
 audits+=len(m['endpoints']);accepted.add(n)
 added.append({'imports':m['imports'],'module':n,'object_sha256':t['object_sha256'],'source_sha256':t['source_sha256']})
 details.append({'module':n,'source_sha256':t['source_sha256'],'object_sha256':t['object_sha256'],'builder_receipt_sha256':t['builder_receipt_sha256'],'endpoints':t['endpoints'],'imported_endpoint_axioms':t['imported_endpoint_axioms']})
ck('individual_total5_13',len(added)==gate['new_objects_checked']==5 and audits==gate['endpoint_audits_checked']==13)
ck('failure_and_blocked_partition',failed==gate['failed_modules'] and len(failed)==2 and blocked==gate['blocked_modules'] and len(blocked)==17)
core={'schema':'p196-exact506-core-from-original36/v1','previous_accepted_count':501,'previous_core_sha256':sha(P.read_bytes()),'individual_passes':5,'individual_endpoint_audits':13,'whole_original_gate_passed':False,'original_gate_receipt_sha256':sha((E/'new_target_gate/receipt.json').read_bytes()),'original_artifact':17860712870,'original_artifact_sha256':'c4db6749790229c5ad5781f816f1c6cd2e630cf7046b4861e15560def4a7cca1','pairs':prior['pairs']+added}
ck('exact506_no_duplicate',len(core['pairs'])==len({x['module'] for x in core['pairs']})==506 and core['pairs'][:501]==prior['pairs'])
(O/'accepted506_core.json').write_text(json.dumps(core,indent=2)+'\n')
(O/'accepted_new5.json').write_text(json.dumps(details,indent=2)+'\n')
(O/'checks.json').write_text(json.dumps(checks,indent=2)+'\n')
report={'schema':'p196-original36-root-individual-acceptance/v1','status':'PASS_INDIVIDUAL5_AND13_IMPORTED_AUDITS_WHOLE_GATE_FAILED','original_run':51818078399,'original_job':160198367334,'attempt':1,'head':'e93ebf8f64f29fc8703b26f482e685a881cb9adc','original_log_sha256':'c92a2fedc9f749a353778432f5d3dbeaeb101bd3f7bdbd92b2f1645f66ea0189','original_gate_sha256':core['original_gate_receipt_sha256'],'checks':len(checks),'passed_modules':5,'endpoint_audits':13,'failed_modules':failed,'blocked_modules':blocked,'new_core_sha256':sha((O/'accepted506_core.json').read_bytes()),'artifact_custody':'PENDING_SINGLE_ENV_ORIGINAL_ARTIFACT_TRANSFER','proof_reexecutions_in_this_review':0,'object_reads_in_this_review':0,'archive_reads_in_this_review':0,'git_publication':'QUEUED_EXACT_TERMINAL_PUBLICATION','p196_decided':False}
(O/'root_acceptance.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
