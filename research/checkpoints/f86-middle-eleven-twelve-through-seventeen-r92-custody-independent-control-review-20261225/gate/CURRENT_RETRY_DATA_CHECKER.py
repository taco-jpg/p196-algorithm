"""Bounded current retry DATA only; no controller, helper, native or original-verifier execution."""
from pathlib import Path
import ast,hashlib,json,sys
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(root):
 root=Path(root);checks=[]
 def raw(n):return (root/n).read_bytes()
 def js(n):return json.loads(raw(n))
 def ck(n,a,e=True):checks.append({'name':n,'passed':a==e})
 pins=js('gate_pins.json');oldpins=js('history/first_gate/gate_pins.json');claim=js('ACTUAL_NATIVE_CLAIM.json');issue=js('repair/issuance/REPAIR_SCOPE_AND_HISTORY.json')
 source=raw('run_gate.py').decode();tree=ast.parse(source)
 constants={n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
 ck('claim.actual_whole',raw('ACTUAL_NATIVE_CLAIM.json'),raw('repair/issuance/ACTUAL_NATIVE_CLAIM.json'));ck('claim.scope_authority',claim,issue['claim'])
 for k,v in [('TASK',claim['taskId']),('NATIVE_FENCE',claim['fence']),('EXACT_CLAIM',claim),('BRANCH',issue['branch']),('WORKFLOW_PATH',issue['workflow']),('SCOPE',issue['scope']),('LIMITS',issue['limits'])]:ck('code.constant.'+k,constants[k],v)
 ck('pins.disabled',pins['enabled'] is False);ck('pins.two_blockers',len(pins['activation_blockers']),2)
 for k,v in [('native_task',claim['taskId']),('native_task_fence',claim['fence']),('proposed_branch',issue['branch']),('proposed_workflow',issue['workflow']),('new_scope',issue['scope']),('limits',issue['limits'])]:ck('pins.current.'+k,pins[k],v)
 for k in ['schema','toolchain','targets','runtime','code_paths','closure']:ck('pins.inherited.'+k,pins[k],oldpins[k])
 comp=js('CONTROLLER_COMPOSITION.json');w=raw('history/first_gate/run_gate.py').decode()
 for i,o in enumerate(comp['operations']):ck('controller.unique.'+str(i),w.count(o['before']),1);w=w.replace(o['before'],o['after'])
 ck('controller.whole_forward',w,source)
 for i,o in reversed(list(enumerate(comp['operations']))):ck('controller.inverse_unique.'+str(i),w.count(o['after']),1);w=w.replace(o['after'],o['before'])
 ck('controller.whole_inverse',w,raw('history/first_gate/run_gate.py').decode())
 wd=js('WORKFLOW_DELTA.json');w=raw('history/first_gate/WORKFLOW.yml').decode()
 for o in wd['operations']:ck('workflow.literal_count',w.count(o['before']),o['count']);w=w.replace(o['before'],o['after'])
 ck('workflow.whole_forward',w,raw('WORKFLOW.yml').decode())
 for o in reversed(wd['operations']):w=w.replace(o['after'],o['before'])
 ck('workflow.whole_inverse',w,raw('history/first_gate/WORKFLOW.yml').decode())
 oldtree=ast.parse(raw('history/first_gate/run_gate.py').decode());oldf={n.name:n for n in oldtree.body if isinstance(n,ast.FunctionDef)};newf={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
 for n in newf:
  if n not in ['validate_admission','preflight']:ck('preserved.function.'+n,ast.get_source_segment(source,newf[n]),ast.get_source_segment(raw('history/first_gate/run_gate.py').decode(),oldf[n]))
 report=js('repair/R92_CALL_ARGUMENT_DATA_CHECKS.json');ck('actual_argument.sealed313_report',fp(raw('repair/R92_CALL_ARGUMENT_DATA_CHECKS.json'))['sha256'],'88f52f22c1724d17262855398bb3b449be89cc53c1587318dcc4fec0aa630f3d');ck('actual_argument.check_count',report['checks'],313);ck('actual_argument.zero_failed',report['failed'],0)
 ck('actual_argument.current_custody_body',raw('accepted62/INPUTS38_HANDOFF.json'),raw('repair/accepted62/INPUTS38_HANDOFF.json'))
 ck('actual_argument.current_manifest',raw('accepted62/accepted_imports.json'),raw('repair/accepted62/accepted_imports.json'))
 ck('actual_argument.retained_relation',ast.get_source_segment(source,newf['validate_admission']),ast.get_source_segment(raw('repair/run_gate.CORRECTION.py').decode(),next(n for n in ast.parse(raw('repair/run_gate.CORRECTION.py').decode()).body if isinstance(n,ast.FunctionDef) and n.name=='validate_admission')))
 ck('actual_argument.required_whole_file','accepted62/INPUTS38_HANDOFF.json' in pins['files'])
 files={str(p.relative_to(root)):p for p in root.rglob('*') if p.is_file()}
 ck('maps.exact_pin_paths',set(pins['files']),set(files)-{'gate_pins.json'})
 ck('maps.no_symlinks',not any(p.is_symlink() for p in root.rglob('*')))
 for n,h in pins['files'].items():
  if n!='CURRENT_RETRY_DATA_CHECKS.json':ck('pin.'+n,fp(raw(n))['sha256'],h)
 body=js('BODY_BINDINGS.json');ck('maps.exact_body_paths',set(body['files']),set(files)-set(body['exclusions']))
 for n,p in body['files'].items():ck('body.'+n,fp(raw(n)),p)
 req=js('CONTROL_REVIEW_REQUIREMENTS.json');ck('requirements.claim',req['native_task'],claim);ck('requirements.code_paths',req['required_code_paths'],pins['code_paths']);ck('requirements.scope',req['required_scope'],pins['new_scope']);ck('requirements.limits',req['required_limits'],pins['limits'])
 final=js('FINALIZATION_CONTRACT.json');ck('finalization.route',final['route'],issue['branch']);ck('finalization.workflow',final['workflow_path'],issue['workflow']);ck('finalization.task',final['native_task'],claim['taskId']);ck('finalization.fence',final['native_fence'],claim['fence'])
 ck('finalization.four_field_inverse_contract',final['allowed_packet_replacements'],js('history/first_gate/FINALIZATION_CONTRACT.json')['allowed_packet_replacements'])
 api=js('ORIGINAL_INPUT_API_CONTRACT.json');ck('api.reference_count',len(api['current_reference_paths']),13);ck('api.custody_reference','accepted62/INPUTS38_HANDOFF.json' in api['current_reference_paths'])
 oldapi=js('history/first_gate/ORIGINAL_INPUT_API_CONTRACT.json')
 for n in ['verifier','acquisition_plan','scope','limits','expected_snapshot','post_preservation_projection','required_original_members']:ck('api.preserved.'+n,api[n],oldapi[n])
 ck('api.verifier_whole',fp(raw(api['verifier']['file'])),{k:api['verifier'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
 ck('api.exact_verifier_sha',fp(raw(api['verifier']['file']))['sha256'],'1d32788667eed98265cf380522cf1a60b3ecd0a0ecbec3d2a8ca8764ef0c94e8')
 ledger=js('ORIGINAL_ACQUISITION_LEDGER.json');ck('ledger.current_claim',ledger['task'],claim);ck('ledger.closed_prior',ledger['closed_previous_attempt'],issue['first_attempt'])
 for n in ['provider_log_requests','provider_artifact_requests','compact_decoder_invocations','verifier_invocations','native_runs_started','previous_originals_reacquired']:ck('ledger.current_zero.'+n,ledger[n],0)
 for n in ['actual_head','actual_run','actual_job','new_objects']:ck('ledger.current_null.'+n,ledger[n],None)
 ck('ledger.previous_artifact_count',issue['first_attempt']['original_ledger']['provider_artifact_requests'],1)
 ck('ledger.previous_native_processes',issue['first_attempt']['native_processes_started'],0)
 ck('ledger.previous_closed',issue['first_attempt']['task_outcome'],'failed');ck('ledger.previous_result_event',issue['first_attempt']['result_event'],11690)
 targets=js('TARGETS.json');targets=targets['targets'] if isinstance(targets,dict) else targets
 ck('targets.exact_issuance',targets,issue['targets']);ck('targets.exact_pins',targets,pins['targets'])
 for t in targets:
  for k in ['source','audit']:
   b=fp(raw(t[k+'_file']));ck('source.'+t['label']+'.'+k,[b['bytes'],b['sha256']],[t[k+'_bytes'],t[k+'_sha256']])
 for n in ['accepted_imports.json','runtime_manifest.json','ENDPOINTS.json','TARGETS.json','EXACT_SOURCE_CLOSURE.json','SOURCE_CURRENT_BINDINGS.json','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','ACCEPTED63_HANDOFF.json']:
  ck('whole_unchanged.'+n,fp(raw(n))['sha256'],oldpins['files'][n])
 cfg=js('CURRENT_CONFIG_DELTA.json')
 for n,d in cfg['files'].items():ck('config.before.'+n,fp(raw(d['before_file'])),d['before']);ck('config.after.'+n,fp(raw(n)),d['after'])
 return {'schema':1,'status':'PASS' if all(c['passed'] for c in checks) else 'FAIL','checks':len(checks),'failed':sum(not c['passed'] for c in checks),'records':checks,'reused_current_argument_report':{'checks':313,'sha256':'88f52f22c1724d17262855398bb3b449be89cc53c1587318dcc4fec0aa630f3d'},'prior218_and428_rerun':False,'controller_executions':0,'helper_executions':0,'original_verifier_invocations':0,'native_executions':0,'provider_original_requests':0}
if __name__=='__main__':
 r=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:r[k] for k in ['status','checks','failed']}));raise SystemExit(bool(r['failed']))
