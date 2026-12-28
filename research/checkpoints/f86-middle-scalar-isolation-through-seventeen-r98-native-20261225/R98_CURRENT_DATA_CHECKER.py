"""Saved-text, hash and AST checks only; no project, verifier or native execution."""
from pathlib import Path
import ast, hashlib, json, re, sys
REPORT='R98_CURRENT_DATA_CHECKS.json'
def fp(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(root):
    p=Path(root);checks=[]
    def b(n):return (p/n).read_bytes()
    def s(n):return b(n).decode()
    def j(n):return json.loads(b(n))
    def check(n,v,detail=None):
        r={'name':n,'passed':bool(v)}
        if detail is not None:r['detail']=detail
        checks.append(r)
    def literals(t):
        return {n.targets[0].id:ast.literal_eval(n.value) for n in ast.parse(t).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
    def functions(t):return {n.name:ast.get_source_segment(t,n) for n in ast.parse(t).body if isinstance(n,ast.FunctionDef)}
    pins=j('gate_pins.json');old=j('history/r92_gate/gate_pins.json');issue=j('issuance/PREPARATION_ISSUANCE.json');claim=j('ACTUAL_NATIVE_CLAIM.json')
    code=s('run_gate.py');oldcode=s('history/r92_gate/run_gate.py');c=literals(code);oc=literals(oldcode);fn=functions(code);ofn=functions(oldcode)
    targets=j('TARGETS.json')['targets'];ends=j('ENDPOINTS.json')['endpoints'];auth=j('SOURCE_CURRENT_BINDINGS.json')['source_authorities'];amend=j('CURRENT_SCALAR_ISOLATION_AMENDMENT.json')
    check('disabled_two_blockers',pins['enabled'] is False and len(pins['activation_blockers'])==2)
    check('scope',pins['new_scope']==old['new_scope']=={'accepted_inputs':63,'new_modules':6,'new_endpoints':6,'native_stages':18})
    check('limits',pins['limits']==old['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
    check('runtime',pins['runtime']==old['runtime']==c['EXACT_RUNTIME'])
    check('actual_issued_claim',claim==issue['task']==c['EXACT_CLAIM']==amend['claim'])
    check('actual_claim_identity',claim['taskId']=='p196-r64-middle-scalar-isolation-r98-native-63-6-6' and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['fence']==1 and claim['status']=='active' and claim['resultEventId'] is None)
    check('controller_pin_task_fence',c['TASK']==pins['native_task']==claim['taskId'] and c['NATIVE_FENCE']==pins['native_task_fence']==claim['fence'])
    check('current_distinct_route',pins['proposed_branch']==c['BRANCH']==issue['branch'] and pins['proposed_workflow']==c['WORKFLOW_PATH']==issue['workflow_path'] and issue['branch']!=old['proposed_branch'])
    check('all_function_bodies_unchanged',fn==ofn,{'names':list(fn)})
    check('six_changed_constants_only',{k for k in c if c[k]!=oc[k]}=={'TASK','BRANCH','WORKFLOW_PATH','EXACT_CLAIM','EXACT_TARGETS','EXACT_AUTHORITIES'})
    delta=j('CONTROLLER_COMPOSITION.json');back=code
    for i,op in reversed(list(enumerate(delta['operations']))):
        check('controller_inverse_unique.'+str(i),back.count(op['after'])==1)
        back=back.replace(op['after'],op['before'])
    check('controller_whole_inverse',back==oldcode)
    check('controller_fingerprints',delta['current']==fp(code.encode()) and all(delta['baseline'][k]==v for k,v in fp(oldcode.encode()).items()))
    check('R92_producer_forwarder_consumer_exact',all(fn[n]==ofn[n] for n in ['validate_admission','preflight','restore_inputs63','bind_restored','main']))
    check('R92_real_custody_projection','return {"original35": original35}, modules, graph' in fn['validate_admission'])
    check('current_target_argument','targets = pins["targets"]' in fn['preflight'] and 'validate_sources(packet, targets, helper)' in fn['preflight'])
    check('current_authority_argument','read_json(packet / "SOURCE_CURRENT_BINDINGS.json")["source_authorities"]' in fn['validate_sources'] and 'zip(targets, endpoints, authorities, EXACT_AUTHORITIES)' in fn['validate_sources'])
    check('current_source_installation','shutil.copyfile(packet / target["source_file"], source)' in fn['main'] and 'frozen[str(source)], frozen[str(audit)] = target["source_sha256"], target["audit_sha256"]' in fn['main'])
    check('four_runtime_paths',pins['code_paths']==old['code_paths']==list(c['CODE']))
    for n in c['CODE'][1:]:check('helper_exact.'+n,fp(b(n))['sha256']==old['files'][n]==c['EXACT_HELPERS'][n])
    check('native3921_exact',len(b('native/NATIVE_UNIT.py.txt'))==3921 and fp(b('native/NATIVE_UNIT.py.txt'))['sha256']==old['files']['native/NATIVE_UNIT.py.txt'])
    verifier=b('original_data/VERIFY_SIX_NATIVE_ORIGINAL.py')
    check('verifier19311_exact',len(verifier)==19311 and fp(verifier)['sha256']==old['files']['original_data/VERIFY_SIX_NATIVE_ORIGINAL.py']=='1d32788667eed98265cf380522cf1a60b3ecd0a0ecbec3d2a8ca8764ef0c94e8')
    check('six_current_target_joins',targets==pins['targets']==c['EXACT_TARGETS'] and len(targets)==len(ends)==len(auth)==6)
    check('six_current_authority_joins',auth==c['EXACT_AUTHORITIES'])
    check('five_other_targets_authorities_exact',targets[1:]==old['targets'][1:] and auth[1:]==oc['EXACT_AUTHORITIES'][1:])
    check('five_other_full_contracts_exact',ends[1:]==j('history/r92_gate/ENDPOINTS.json')['endpoints'][1:])
    for t in targets:
        for role in ['source','audit']:
            raw=b(t[role+'_file'])
            check('target_pair.'+t['label']+'.'+role,len(raw)==t[role+'_bytes'] and fp(raw)['sha256']==t[role+'_sha256'])
            if t!=targets[0] or role=='audit':check('target_unchanged.'+t['label']+'.'+role,fp(raw)['sha256']==old['files'][t[role+'_file']])
    a=auth[0];t=targets[0];e=ends[0];rr=b(a['genuine_review']['file']);r=json.loads(rr)
    check('current_Middle_review_pin',all(a['genuine_review'][k]==v for k,v in fp(rr).items()))
    check('current_Middle_review_locator',a['genuine_review']['commit']==j('authority/middle/CURRENT_REVIEW_LOCATOR.json')['commit']==amend['genuine_source_review']['commit']=='94063a84f6564f7b8c3f5fead6376d9707c04f81')
    check('current_Middle_actual_schema',r['schema']==1 and r['status']=='PASS_UNCOMPILED' and r['compiled'] is False and r['native_acceptance'] is False and r['new_object'] is None and 'control_approval' not in r)
    check('current_Middle_candidate',r['candidate']==a['candidate'] and r['candidate']['commit']=='fd85cae74af3213bac48facd8d774a18b9191a06' and set(r['candidate'])=={'commit','root','packet_tree','whole_tree'})
    check('current_Middle_module_scope',r['module']==e['module']==t['module'] and r['exact_source_scope']==a['review_source_scope']=={'new_modules':1,'endpoints':1})
    check('current_Middle_endpoint',r['endpoint']==a['review_endpoint']==e['review_endpoint'] and e['endpoint']==t['endpoints'][0]==r['module']+'.'+r['endpoint'].rsplit('.',1)[-1])
    for role in ['source','audit']:check('current_Middle_descriptor.'+role,r[role]==a[role] and all(a[role][k]==v for k,v in fp(b(t[role+'_file'])).items()))
    src=s(t['source_file']);audit=s(t['audit_file']);marker='theorem '+e['endpoint'].rsplit('.',1)[-1]
    check('one_full_type',src.count(marker)==1 and audit.count('\nexample\n')==1)
    st=src.split(marker,1)[1].split(' := by',1)[0];at=audit.split('\nexample',1)[1].split(' :=',1)[0]
    check('current_Middle_source_type',st==e['complete_source_type']==r['complete_source_type']==r['full_type'])
    check('current_Middle_literal_type',at==e['complete_literal_audit_type']==r['complete_literal_audit_type']==r['full_literal_type'])
    check('current_Middle_telescope',e['public_telescope']==a['public_telescope']==r['public_telescope'])
    tel=r['public_telescope']['text'] if isinstance(r['public_telescope'],dict) else r['public_telescope']
    check('telescope_prefix',st.startswith(tel) and at.startswith(tel))
    check('full17_14_five',r['original_binders']==e['original_binders']==17 and r['original_premises']==e['original_premises']==14 and r['original_conclusion_implications']==e['original_conclusion_implications']==5)
    check('no_new_public_premises',type(r['additional_public_premises']) is int and r['additional_public_premises']==e['additional_public_premises']==0 and r['new_public_premises']==e['new_public_premises']==[])
    check('source_audit_imports',re.findall(r'(?m)^import\s+(\S+)\s*$',src)==t['source_imports'] and re.findall(r'(?m)^import\s+(\S+)\s*$',audit)==t['audit_imports'])
    check('source_audit_prints',re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',src)==t['source_print_names'] and re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==t['endpoints'])
    pd=j('source_repair/EXACT_PRIVATE_PROOF_DELTA.json');oldsrc=s('history/r92_gate/targets/middle/Source.lean.txt');forward=oldsrc
    for op in pd['operations']:
        check('private_delta_unique',forward.count(op['before'])==1 and src.count(op['after'])==1)
        forward=forward.replace(op['before'],op['after'])
    check('private_delta_whole_forward',forward==src)
    for op in reversed(pd['operations']):forward=forward.replace(op['after'],op['before'])
    check('private_delta_whole_inverse',forward==oldsrc)
    check('whole_public_suffix_exact',src.split(marker,1)[1]==oldsrc.split(marker,1)[1])
    check('full_consumer_uncompiled',pd['full_consumer_compiled'] is False and j('source_repair/SOURCE_SCOPE.json')['full_consumer_compile']==0)
    wf=s('WORKFLOW.yml');oldwf=s('history/r92_gate/WORKFLOW.yml');wd=j('WORKFLOW_DELTA.json');back=wf
    for i,op in reversed(list(enumerate(wd['operations']))):
        check('workflow_inverse_count.'+str(i),back.count(op['after'])==op['count'])
        back=back.replace(op['after'],op['before'])
    check('workflow_whole_inverse',back==oldwf)
    line=next(x.strip() for x in wf.splitlines() if x.strip().startswith('text_targets='))
    wp=ast.literal_eval(ast.parse(line).body[0].value);projection=j('CURRENT_PROJECTION_CONTRACT.json');oldp=j('history/r92_gate/CURRENT_PROJECTION_CONTRACT.json')
    check('workflow_projection_all39',wp==projection['text_targets'] and len(wp)==projection['count']==39)
    pair={'bytes':t['source_bytes'],'sha256':t['source_sha256']};keys=[k for k,v in wp.items() if v==pair]
    check('workflow_Middle_source_pair',len(keys)==1 and keys[0].endswith(t['module'].replace('.','/')+'.lean'))
    backp=json.loads(json.dumps(projection));backp['text_targets'][keys[0]]=oldp['text_targets'][keys[0]]
    check('projection_one_pair_inverse',backp==oldp)
    check('current_workflow_route',issue['branch'] in wf and issue['workflow_path'] in wf and issue['packet_root'] in wf and old['proposed_branch'] not in wf)
    recovered={}
    for n in sorted(set(old['files'])|{'gate_pins.json'}):
        q=p/'history/r92_gate'/n;recovered[n]=fp(q.read_bytes() if q.exists() else b(n))['sha256']
    check('all137_baseline_bodies_recover',len(recovered)==137 and all(recovered[n]==h for n,h in old['files'].items()))
    check('accepted63_and_graph_exact',fp(b('accepted_imports.json'))['sha256']==old['files']['accepted_imports.json'] and fp(b('EXACT_SOURCE_CLOSURE.json'))['sha256']==old['files']['EXACT_SOURCE_CLOSURE.json'] and len(j('EXACT_SOURCE_CLOSURE.json')['graph'])==69)
    check('all_provider_runtime_bodies_exact',all(fp(b(n))['sha256']==h for n,h in old['files'].items() if n.startswith(('accepted62/','accepted63/','authority/accepted63/')) or n in ['runtime_manifest.json','ACCEPTED63_HANDOFF.json']))
    req=j('CONTROL_REVIEW_REQUIREMENTS.json');final=j('FINALIZATION_CONTRACT.json');stub=j('INDEPENDENT_CONTROL_REVIEW.json')
    check('requirements_current_claim',req['native_task']==claim and req['required_scope']==pins['new_scope'] and req['required_limits']==pins['limits'])
    check('requirements_exact_verifier',all(req['required_original_code'][k]==v for k,v in fp(verifier).items()))
    check('finalization_current_route',final['native_task']==claim['taskId'] and final['native_fence']==claim['fence'] and final['route']==issue['branch'] and final['workflow_path']==issue['workflow_path'])
    check('genuine_controls_pending',stub['status'].startswith('PENDING_') and stub['approved_scope'] is None and stub['approved_immutable_input_sha256'] is None and stub['native_acceptance'] is False)
    ledger=j('ORIGINAL_ACQUISITION_LEDGER.json');closed=j('history/r92_failure/CURRENT_ORIGINAL_LEDGER.json')
    check('new_original_counts_zero',ledger['task']==claim and all(ledger[k]==0 for k in ['provider_artifact_requests','provider_log_requests','compact_decoder_invocations','verifier_invocations','native_runs_started','previous_originals_reacquired']))
    check('new_actual_null',ledger['actual_head'] is None and ledger['actual_run'] is None and ledger['actual_job'] is None and ledger['new_objects']==[])
    check('R92_closed_exact',ledger['closed_previous_attempt']==closed and closed['status']=='CLOSED_ORIGINAL_RECOVERED_MIDDLE_COMPILE_OOM' and closed['actual_head']==issue['prior_closed_head'] and closed['provider_artifact_requests']==1 and closed['provider_log_requests']==closed['compact_decoder_invocations']==closed['verifier_invocations']==0 and closed['new_objects']==[])
    oldapi=j('history/r92_gate/ORIGINAL_INPUT_API_CONTRACT.json');api=j('ORIGINAL_INPUT_API_CONTRACT.json')
    check('first_startup_failure_separate',closed['closed_previous_attempt']==oldapi['closed_previous_attempt'])
    check('API13_references_verifier_exact',len(api['current_reference_paths'])==13 and api['current_reference_paths']==oldapi['current_reference_paths'] and api['verifier']==oldapi['verifier'])
    check('API_Middle_current',api['current_source_repair']['source']==fp(src.encode()) and api['current_source_repair']['genuine_review']==a['genuine_review']['commit'] and api['closed_previous_attempt']==closed)
    configs=j('R98_CONFIG_DELTA.json')['files']
    check('config_before_after_fingerprints',all(fp(b(v['before_file']))==v['before'] and fp(b(n))==v['after'] for n,v in configs.items()))
    names={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file()}
    check('complete_file_map',names==set(pins['files'])|{'gate_pins.json'})
    check('no_symlinks',not any(q.is_symlink() for q in p.rglob('*')))
    check('all_current_pin_bodies',all(fp(b(n))['sha256']==h for n,h in pins['files'].items() if n!=REPORT))
    bodies=j('BODY_BINDINGS.json')
    check('full_fingerprint_map',set(bodies['files'])==names-set(bodies['exclusions']) and all(fp(b(n))==v for n,v in bodies['files'].items()))
    check('current_control_descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
    return {'schema':1,'status':'PASS_CURRENT_R98_DATA' if all(x['passed'] for x in checks) else 'FAIL_CURRENT_R98_DATA','check_count':len(checks),'failed':[x for x in checks if not x['passed']],'checks':checks,
            'execution':{'controller':0,'project_helpers':0,'original_verifier':0,'compact_decoder':0,'native':0,'provider_requests':0,'historical_suites':0}}
if __name__=='__main__':
    result=verify(sys.argv[1]);Path(sys.argv[2]).write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['status','check_count','failed']}));raise SystemExit(0 if not result['failed'] else 1)
