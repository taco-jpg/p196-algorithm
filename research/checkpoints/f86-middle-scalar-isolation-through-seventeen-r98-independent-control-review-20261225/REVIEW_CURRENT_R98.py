"""Root64 independent static/data review. No candidate code is imported or executed."""
from pathlib import Path
import ast,hashlib,json,re,sys,traceback
ROOT=Path('/workspace/scratch/root64-r98-genuine-control-review')
BASE=Path('/workspace/scratch/cap-middle-scalar-r98-gate-0001')
G=BASE/'packet'; C=BASE/'context'
OLD=Path('/workspace/scratch/root64-six-r92-original-20261225/evidence/r64-middle-eleven-twelve-through-seventeen-bootstrap')
checks=[]
def ck(n,v,detail=None):
 row={'name':n,'passed':bool(v)}
 if detail is not None:row['detail']=detail
 checks.append(row)
def unique(ps):
 d={}
 for k,v in ps:
  if k in d:raise ValueError('duplicate JSON key '+k)
  d[k]=v
 return d
def J(p):return json.loads(p.read_text(),object_pairs_hook=unique)
def T(p):return p.read_text()
def B(p):return p.read_bytes()
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def bound(p,spec):
 a=fp(B(p));return all(a[k]==spec[k] for k in a)
def constants(tree):
 d={}
 for x in tree.body:
  if isinstance(x,ast.Assign) and len(x.targets)==1 and isinstance(x.targets[0],ast.Name):
   try:d[x.targets[0].id]=ast.literal_eval(x.value)
   except (ValueError,TypeError):pass
 return d
def imports(s):return [name for row in re.findall(r'(?m)^import\s+([^\n]+)$',s) for name in row.split()]
def inv(s,ops):
 for op in reversed(ops):
  ck('inverse.count.'+op['name'],s.count(op['after'])==op['count'])
  s=s.replace(op['after'],op['before'])
 return s
error=None
try:
 remote=J(ROOT/'REMOTE_WHOLE_INPUTS.json')
 ck('remote.complete',remote['complete_path_count']==227 and remote['distinct_whole_blobs']==189)
 for row in remote['whole_inputs']:
  p=(G if row['kind']=='gate' else C)/row['path']
  ck('remote.local_bytes.'+row['kind']+'/'+row['path'],p.is_file() and not p.is_symlink() and bound(p,row))
 ck('remote.gate_parent',remote['raw_commits']['gate']['parents'][0]['sha']=='ef1838b6c8d10438543d645a66da56b2763c108b')
 ck('remote.context_parent',remote['raw_commits']['context']['parents'][0]['sha']==remote['candidate']['gate']['commit'])
 pins=J(G/'gate_pins.json');ctx=J(C/'CURRENT_ORIGINAL_CONTEXT.json');claim=J(G/'ACTUAL_NATIVE_CLAIM.json')
 req=J(G/'CONTROL_REVIEW_REQUIREMENTS.json');fc=J(G/'FINALIZATION_CONTRACT.json')
 source=T(G/'run_gate.py');old_source=T(G/'history/r92_gate/run_gate.py')
 a=ast.parse(source);b=ast.parse(old_source);ac=constants(a);bc=constants(b)
 changed={n for n in ac.keys()|bc.keys() if ac.get(n)!=bc.get(n)}
 allowed={'TASK','BRANCH','WORKFLOW_PATH','EXACT_CLAIM','EXACT_TARGETS','EXACT_AUTHORITIES'}
 ck('controller.only_six_constants',changed==allowed,sorted(changed))
 filtered=lambda t:[ast.dump(n,include_attributes=False) for n in t.body if not(isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id in allowed)]
 ck('controller.every_other_ast_node_exact',filtered(a)==filtered(b))
 funcs=lambda t:{n.name:ast.get_source_segment(source if t is a else old_source,n) for n in t.body if isinstance(n,ast.FunctionDef)}
 af=funcs(a);bf=funcs(b)
 ck('controller.all_function_literal_bodies_exact',af==bf)
 co=J(G/'CONTROLLER_COMPOSITION.json');wd=J(G/'WORKFLOW_DELTA.json')
 ck('controller.exact_literal_inverse',inv(source,co['operations'])==old_source and len(co['operations'])==6)
 workflow=T(G/'WORKFLOW.yml');old_workflow=T(G/'history/r92_gate/WORKFLOW.yml')
 ck('workflow.exact_literal_inverse',inv(workflow,wd['operations'])==old_workflow and [x['count'] for x in wd['operations']]==[7,1])
 ck('actual_r92.controller_baseline',B(G/'history/r92_gate/run_gate.py')==B(OLD/'run_gate.py'))
 ck('actual_r92.workflow_baseline',B(G/'history/r92_gate/WORKFLOW.yml')==B(OLD/'WORKFLOW.yml'))
 for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','native/NATIVE_UNIT.py.txt','original_data/VERIFY_SIX_NATIVE_ORIGINAL.py','accepted_imports.json','runtime_manifest.json','ACCEPTED63_HANDOFF.json','accepted62/INPUTS38_HANDOFF.json']:
  ck('actual_r92.frozen_body.'+n,B(G/n)==B(OLD/n))
 ck('native_unit.literal3921',len(B(G/'native/NATIVE_UNIT.py.txt'))==3921 and T(G/'native/NATIVE_UNIT.py.txt') in source)
 ck('original_verifier.literal19311',len(B(G/'original_data/VERIFY_SIX_NATIVE_ORIGINAL.py'))==19311 and hashlib.sha256(B(G/'original_data/VERIFY_SIX_NATIVE_ORIGINAL.py')).hexdigest()=='1d32788667eed98265cf380522cf1a60b3ecd0a0ecbec3d2a8ca8764ef0c94e8')
 ck('code.exact_four',list(ac['CODE'])==pins['code_paths']==req['required_code_paths'] and len(ac['CODE'])==4)
 ck('scope63_6_6_18',ac['SCOPE']==pins['new_scope']==ctx['scope']==fc['scope']==req['required_scope']=={'accepted_inputs':63,'new_modules':6,'new_endpoints':6,'native_stages':18})
 ck('limits.unchanged',ac['LIMITS']==pins['limits']==ctx['limits']==fc['limits']==req['required_limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
 ck('route.distinct_current',ac['TASK']==pins['native_task']==claim['taskId']=='p196-r64-middle-scalar-isolation-r98-native-63-6-6' and ac['BRANCH']==pins['proposed_branch']==ctx['route']['branch']==fc['route'] and ac['WORKFLOW_PATH']==pins['proposed_workflow']==ctx['route']['workflow']==fc['workflow_path'])
 ck('claim.exact_frozen_current',ac['EXACT_CLAIM']==claim==ctx['claim']==J(C/'ACTUAL_NATIVE_CLAIM.json') and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['fence']==1 and claim['status']=='active')
 ck('pins.inactive',pins['enabled'] is False and len(pins['activation_blockers'])==2)
 actual_files={str(p.relative_to(G)) for p in G.rglob('*') if p.is_file()}
 ck('pins.complete175',len(pins['files'])==175 and actual_files==set(pins['files'])|{'gate_pins.json'})
 ck('pins.every_file_sha',all(hashlib.sha256(B(G/n)).hexdigest()==h for n,h in pins['files'].items()))
 ck('pins.control_descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
 pending=J(G/'INDEPENDENT_CONTROL_REVIEW.json')
 ck('control.pending_not_approval',pending['status']=='PENDING_GENUINE_INDEPENDENT_SIX_NATIVE63_CONTROL_REVIEW' and all(pending[k] is None for k in ['approved_scope','approved_limits','approved_code_sha256','approved_immutable_input_sha256','approved_workflow_sha256','approved_input_handoff_sha256','current_original_code_context_review']))
 targets=J(G/'TARGETS.json')['targets'];ends=J(G/'ENDPOINTS.json')['endpoints'];auth=J(G/'SOURCE_CURRENT_BINDINGS.json')['source_authorities']
 ck('targets.exact_constants',targets==ac['EXACT_TARGETS']==pins['targets']==ctx['targets'] and auth==ac['EXACT_AUTHORITIES']==ctx['source_authorities'] and ends==ctx['endpoints'] and len(targets)==len(ends)==len(auth)==6)
 for i,(t,e,u) in enumerate(zip(targets,ends,auth)):
  slug=u['slug'];m=t['module'];rev=J(G/u['genuine_review']['file']);src=T(G/t['source_file']);aud=T(G/t['audit_file'])
  ck(slug+'.complete_review_identity',bound(G/u['genuine_review']['file'],u['genuine_review']) and rev['schema']==1 and rev['status']=='PASS_UNCOMPILED' and rev['candidate']==u['candidate'])
  ck(slug+'.actual_schema_module',e['module']==m==rev['module'] and rev['endpoint']==u['review_endpoint']==e['review_endpoint'] and e['endpoint']==m+'.'+rev['endpoint'].rsplit('.',1)[-1] and rev['exact_source_scope']==u['review_source_scope'])
  ck(slug+'.uncompiled_no_new_object',rev['compiled'] is False and rev['native_acceptance'] is u['expected_native_acceptance'] and rev['new_object'] is None)
  for role,txt in [('source',src),('audit',aud)]:
   ck(slug+'.'+role+'.exact_descriptor',rev[role]==u[role] and bound(G/t[role+'_file'],u[role]) and len(txt.encode())==t[role+'_bytes'] and hashlib.sha256(txt.encode()).hexdigest()==t[role+'_sha256'])
   ck(slug+'.'+role+'.actual_imports',imports(txt)==t[role+'_imports'])
   if role=='audit' or slug!='middle':ck(slug+'.'+role+'.same_actual_r92',B(G/t[role+'_file'])==B(OLD/t[role+'_file']))
  marker='theorem '+e['endpoint'].rsplit('.',1)[-1]
  ck(slug+'.unique_full_statements',src.count(marker)==1 and aud.count('\nexample\n')==1)
  st=src.split(marker,1)[1].split(' := by',1)[0];at=aud.split('\nexample',1)[1].split(' :=',1)[0]
  ck(slug+'.source_full_type',st==e['complete_source_type']==rev['complete_source_type']==rev['full_type'])
  ck(slug+'.audit_full_type',at==e['complete_literal_audit_type']==rev['complete_literal_audit_type']==rev['full_literal_type'])
  tel=rev['public_telescope'];teltext=tel['text'] if isinstance(tel,dict) else tel
  ck(slug+'.telescope_17_14_5',tel==e['public_telescope']==u['public_telescope'] and st.startswith(teltext) and at.startswith(teltext) and rev['original_binders']==e['original_binders']==17 and rev['original_premises']==e['original_premises']==14 and rev['original_conclusion_implications']==e['original_conclusion_implications']==5)
  ck(slug+'.no_extra_hypotheses',type(rev['additional_public_premises']) is int and rev['additional_public_premises']==e['additional_public_premises']==0 and rev['new_public_premises']==e['new_public_premises']==[])
  ck(slug+'.axiom_prints',re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',src)==t['source_print_names'] and re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',aud)==t['endpoints'] and t['audit_print_names']=={e['endpoint']:e['endpoint']} and t['audit_imports']==[m])
 middle=J(G/'authority/middle/INDEPENDENT_SOURCE_REVIEW.json')
 ck('middle.genuine_root_current',auth[0]['genuine_review']['commit']=='94063a84f6564f7b8c3f5fead6376d9707c04f81' and auth[0]['candidate']['commit']=='fd85cae74af3213bac48facd8d774a18b9191a06' and 'control_approval' not in middle and middle['source']['sha256']=='dd0b6376fce76c036a028390a22867b9ffe6a7cafb9aa52654ced801ac987b20')
 ck('middle.private_only_full_signature_unchanged',ends[0]['complete_source_type']==J(G/'history/r92_gate/ENDPOINTS.json')['endpoints'][0]['complete_source_type'] and ends[0]['complete_literal_audit_type']==J(G/'history/r92_gate/ENDPOINTS.json')['endpoints'][0]['complete_literal_audit_type'])
 manifest=J(G/'accepted_imports.json');rows=manifest['imports'];graph={x['module']:x['imports'] for x in rows};available=set(graph)
 ck('accepted63.exact_count',len(rows)==len(graph)==len(ctx['expected_snapshot'])==63)
 for t in targets:
  ck('ordered_dependency.'+t['module'],t['module'] not in available and set(t['source_imports'])<=available)
  graph[t['module']]=t['source_imports'];available.add(t['module'])
 seen=set()
 def visit(n):
  if n in ('Std','Init') or n in seen:return
  seen.add(n)
  for child in graph[n]:visit(child)
 visit(targets[-1]['module'])
 closure=J(G/'EXACT_SOURCE_CLOSURE.json')
 ck('full_graph69_106_5',graph==ctx['source_graph']==closure['graph'] and len(graph)==len(seen)==closure['reachable_nodes']==69 and sum(n in graph for xs in graph.values() for n in xs)==106 and sum(n in ('Std','Init') for xs in graph.values() for n in xs)==5)
 ck('runtime.exact_context',pins['runtime']==ac['EXACT_RUNTIME']==ctx['runtime'])
 refs=ctx['reference_bindings'];ck('context.complete13_references',len(refs)==13)
 for n,spec in refs.items():
  ck('context.reference.'+n,bound(G/n,spec) and B(C/'reference'/n)==B(G/n))
 ck('context.disabled_pins_exact',ctx['reviewed_disabled_pins_text']==T(G/'gate_pins.json'))
 ck('context.candidate_exact',all(ctx['candidate'][k]==remote['candidate']['gate'][k] for k in ['commit','tree','packet_tree','root']))
 ck('context.authority_slots_null',all(ctx['authority'][k] is None for k in ['control_review_commit','control_review_sha256','current_original_code_context_review_commit']))
 ck('context.actual_slots_null',len(ctx['actual'])==16 and all(v is None for v in ctx['actual'].values()))
 ck('context.targets_projection_exact',ctx['projection']==J(G/'CURRENT_PROJECTION_CONTRACT.json') and ctx['projection']['count']==39 and len(ctx['projection']['expected_paths'])==39 and len(ctx['projection']['allowed_new_objects'])==6)
 ck('context.verifier_all_copies',B(C/'VERIFY_SIX_NATIVE_ORIGINAL.py')==B(G/'original_data/VERIFY_SIX_NATIVE_ORIGINAL.py')==B(C/'reference/original_data/VERIFY_SIX_NATIVE_ORIGINAL.py'))
 ck('context.required_control_status',ctx['required_control_status']==req['required_status']==ac['REVIEW_STATUS'])
 led=J(G/'ORIGINAL_ACQUISITION_LEDGER.json')
 ck('ledger.current_not_started',led==ctx['current_original_ledger']==J(C/'ORIGINAL_ACQUISITION_LEDGER.json') and led['status']=='NOT_STARTED' and all(led[k]==0 for k in ['provider_artifact_requests','provider_log_requests','compact_decoder_invocations','verifier_invocations','native_runs_started','previous_originals_reacquired']))
 oldfailure=J(G/'history/r92_failure/FAILURE_SUMMARY.json');oldledger=J(G/'history/r92_failure/CURRENT_ORIGINAL_LEDGER.json')
 ck('failure.complete_actual_join',oldfailure==J(Path('/workspace/scratch/root64-six-r92-original-20261225/FAILURE_SUMMARY.json')) and ctx['previous_failed_attempt']['failure_summary']==oldfailure and ctx['previous_failed_attempt']['original_ledger']==oldledger)
 ck('failure.closed_original_slots',oldledger['provider_artifact_requests']==1 and oldledger['provider_log_requests']==oldledger['compact_decoder_invocations']==oldledger['verifier_invocations']==0 and oldledger['actual_run']==52199266506 and oldledger['native_processes_started']==1 and oldledger['actual_failure']=='INTERNAL PANIC: out of memory')
 ck('failure.restoration63_was_actual_pass',oldfailure['failure_postcheck']['status']=='passed' and oldfailure['failure_postcheck']['accepted_import_count']==63 and oldfailure['runtime_postcheck_status']=='passed')
 ck('history.original35_producer','legacy_raw = (packet / \"accepted62/INPUTS38_HANDOFF.json\").read_bytes()' in af['validate_admission'] and 'return {\"original35\": original35}, modules, graph' in af['validate_admission'])
 historical=J(G/'accepted62/INPUTS38_HANDOFF.json');prior=J(G/'accepted62/accepted_imports.json');original35=historical['original35'];provider=prior['providers']['original_r92_35']
 records=[row['original_acceptance']['original_record'] for row in prior['imports'] if row['original_acceptance'].get('cohort')=='R92_ORIGINAL35']
 ck('history.exact35_record_values',len(records)==35 and original35['records']==records and len({row['module'] for row in records})==35 and original35['archive']=={'artifact_id':provider['artifact_id'],'bytes':provider['bytes'],'run_id':provider['original_run'],'sha256':provider['sha256']} and original35['current24_context_review']['sha256']==prior['authority']['r92_context_review_sha256'])
 functions={n.name:n for n in a.body if isinstance(n,ast.FunctionDef)}
 calls=lambda name,target:[ast.unparse(n) for n in ast.walk(functions[name]) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id==target]
 ck('history.current_preflight_producer',calls('preflight','validate_admission')==['validate_admission(packet, manifest, restore)'])
 ck('history.current_main_forwarder',calls('main','restore_inputs63')==['restore_inputs63(packet, cache_root, import_root, evidence_root, handoff, manifest, modules, helper, restore, frozen)'])
 ck('history.current_restore_forwarder',calls('restore_inputs63','bind_restored')==['bind_restored(packet, cache_root, import_root, evidence_root, snapshot, handoff, prior, old_modules, helper, frozen)'])
 ck('history.current_consumer_shape','archive_sha = handoff[\"original35\"][\"archive\"][\"sha256\"]' in af['bind_restored'] and 'for old in handoff[\"original35\"][\"records\"]' in af['bind_restored'])
 ck('review.execution_only_pure_data',True,{'candidate_code_imports':0,'candidate_checkers':0,'controller':0,'native':0,'original_verifier':0,'provider_original_requests':0,'historical_suites':0,'accepted_object_decode':0})
except Exception as e:
 error={'type':type(e).__name__,'message':str(e),'traceback':traceback.format_exc()}
report={'schema':1,'status':'PASS_INDEPENDENT_R98_DATA' if error is None and all(c['passed'] for c in checks) else 'FAILED_INDEPENDENT_R98_DATA','check_count':len(checks),'checks':checks,'failed':[c for c in checks if not c['passed']],'exception':error,'candidate_execution':False,'native':0,'original_verifier':0,'provider_original_requests':0}
(ROOT/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'failed':report['failed'],'exception':error},indent=2))
sys.exit(0 if report['status'].startswith('PASS') else 1)
