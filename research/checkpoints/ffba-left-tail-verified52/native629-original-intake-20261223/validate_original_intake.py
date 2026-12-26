"""Validate saved ORIGINAL629 evidence only; no proof, build, archive or network execution."""
from pathlib import Path
import json, hashlib, re
BASE=Path(__file__).resolve().parent
CONTROL=BASE.parent/'native629_ancestry61/controls'
checks=[]
def check(name,condition):
    checks.append({'name':name,'pass':bool(condition)})
def sha(b): return hashlib.sha256(b).hexdigest()
def dump(x): return (json.dumps(x,indent=2,ensure_ascii=True)+'\n').encode()
def sorted_dump(x): return (json.dumps(x,indent=2,sort_keys=True,ensure_ascii=True)+'\n').encode()
def read(name): return json.loads((BASE/name).read_text())
def pin(b): return dict(bytes=len(b),sha256=sha(b),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def save(name,b):
    p=BASE/name
    if p.exists(): assert p.read_bytes()==b,'Existing evidence differs: '+name
    else: p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
console=(BASE/'original_job_console.log').read_bytes()
bind=read('console_binding.json')
check('single saved console endpoint closed',pin(console)=={k:bind[k] for k in ['bytes','sha256','git_blob']} and bind['acquisitions']==1 and bind['endpoint_closed'])
parsed=[]
for line in console.decode().splitlines():
    s=re.sub(r'^\d{4}-\d\d-\d\dT\S+ ','',line)
    if s.startswith('{'):
        try: parsed.append(json.loads(s))
        except json.JSONDecodeError: pass
preflight,provider,runtime=parsed[:3]
report=parsed[-1]
for name,obj in [('static_preflight_projection',preflight),('provider_projection',provider),('runtime_projection',runtime),('original_console_projection',report)]:
    check('exact saved '+name,obj==read(name+'.json'))
plan_bytes=(CONTROL/'target_plan.json').read_bytes();plan=json.loads(plan_bytes)
core_bytes=(CONTROL/'core628.json').read_bytes();core=json.loads(core_bytes)
run=read('run_metadata.json');jobs=[read('job_metadata.json')]
artifacts=read('artifact_metadata.json')['artifacts']
candidate='43028733d78a2984ec762bda19ddce06db800c3c'
branch='ci/ffba-triple-sources-repair629-20261223'
check('original attempt head branch workflow',run['id']==52011750824 and run['run_attempt']==1 and run['head_sha']==candidate and run['head_branch']==branch and run['event']=='push' and run['path']=='.github/workflows/ffba-triple-sources-native629.yml')
check('original completed failed run',run['status']=='completed' and run['conclusion']=='failure')
check('single original completed job',len(jobs)==1 and jobs[0]['id']==160815511487 and jobs[0]['run_id']==run['id'] and jobs[0]['status']=='completed' and jobs[0]['conclusion']=='failure')
steps={x['number']:x for x in jobs[0]['steps']}
check('preparation and retention succeeded',all(steps[n]['conclusion']=='success' for n in [2,3,4,5,7]) and steps[6]['conclusion']=='failure')
check('exact fixed plan',sha(plan_bytes)=='28f97e541e53c43529fbdf9f89466d95f8fd14a175858e1a5505cbc8b938a41d'==report['plan_sha256'])
check('exact existing628 authority',sha(core_bytes)=='2c40dde80a3452226d334774c4ce4d8ac962e450104249612ebf618f839fa2cb'==report['core_sha256'] and core['accepted_count']==len(core['pairs'])==628)
check('fixed25 targets105 audits',len(plan['targets'])==25 and sum(len(x['expected_audits']) for x in plan['targets'])==105)
activation=read('root_candidate_binding.json')
check('actual candidate bindings and full static gate',activation['candidate_verified'] and activation['commit']==candidate and activation['tree']=='897548500b862620c3e7d4fe9ed011bc5027ae41' and len(activation['files'])==113 and activation['workflow']['inherited61_unchanged'] and activation['workflow']['total62'] and activation['root_gate_checks']==877)
check('complete independent control peers adopted',activation['full_cap_peer_checks']==2291 and activation['ancestry_supplement_checks']==800 and activation['full_tail_repair_checks']==316 and activation['full_reports_read'] is True)
check('original static preflight',preflight['status']=='PASS_STATIC_INPUTS_AST_AND_REAL_RESOURCES' and all(preflight[k]==0 for k in ['compiler_calls','checker_calls','payload_calls','project_imports']) and len(preflight['parsed_python'])==8)
check('original293 provider exact fields',all(provider.get(k)==v for k,v in plan['providers'][0]['receipt_expected'].items()))
check('provider zero execution counters',all(provider[k]==0 for k in plan['providers'][0]['zero_counters']))
check('provider exact receipt serialization',sha(sorted_dump(provider))==runtime['provider_receipt_sha256'])
check('copied existing runtime exact',runtime['zip_sha256']==plan['runtime']['zip_sha256'] and runtime['zip_bytes']==plan['runtime']['zip_bytes'] and runtime['transport_artifact_id']==17935010808)
check('runtime no extra download or proofs',runtime['status']=='PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION' and all(runtime[k]==0 for k in ['download_attempts','compiler_calls','checker_calls','runtime_builds','accepted_rebuilds','accepted_replays','acceptance_assessments']))
for key in ['lean','checker']:
    check('exact runtime '+key,runtime[key]['path']==plan['runtime'][key] and runtime[key]['sha256']==plan['runtime'][key+'_sha256'])
check('all staged sources tools prefix unchanged',report['all293_and25_sources_tools_and_verified_prefix_unchanged'] is True and report['all293_provider_pairs_runtime_zip_and_receipts_unchanged'] is True and report['tools_after']==report['tools_before'])
check('closure catalog pins',report['closure_sha256']==sha((CONTROL/'accepted293_closure.json').read_bytes()) and report['provider_catalog_sha256']==sha((CONTROL/'provider_catalog.json').read_bytes()))
check('failed batch never automatically accepted',report['status']=='FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED' and report['root_intake_pending'] is True and report['automatic_catalog_append'] is False and report['accepted_catalog_unchanged']==628)
check('two attempts exactly one success',report['builder_call_attempts']==2 and len(report['completed_targets'])==1 and report['builder_targets']==[x['module'] for x in plan['targets'][:2]])
check('input selected293',report['selected_accepted_pairs']==report['provider_union_pairs']==293)
check('artifact exact original run',len(artifacts)==1 and artifacts[0]['workflow_run']['id']==run['id'] and artifacts[0]['workflow_run']['head_sha']==candidate and artifacts[0]['workflow_run']['head_branch']==branch and artifacts[0]['expired'] is False)
artifact=artifacts[0]
check('artifact metadata and original console digest',artifact['id']==17937296310 and artifact['size_in_bytes']==943418171 and artifact['digest']=='sha256:ae5daa7a8e88e44187d0f7e7c87b386d9a7cce2425123ef1d89b95425d7d0dbd' and ('Artifact ID '+str(artifact['id'])) in console.decode() and artifact['digest'][7:] in console.decode())
sources=read('source_inspection.json');old_modules={x['module'] for x in core['pairs']}
accepted=[];seen=[]
for i,entry in enumerate(report['completed_targets']+[report['active_target']]):
    target=plan['targets'][i];source=sources[i];b=(CONTROL/target['source_file']).read_bytes()
    prefix='target'+str(i+1)+': '
    check(prefix+'exact original module position',entry['position']==i+1 and entry['module']==target['module'] and entry['source_sha256']==target['source_sha256'])
    check(prefix+'exact source bytes SHA Git',pin(b)=={'bytes':target['source_bytes'],'sha256':target['source_sha256'],'git_blob':target['source_git_blob']} and source['source_sha256']==target['source_sha256'])
    check(prefix+'imports audits body count clean source',source['imports']==target['direct_imports'] and source['audits']==target['expected_audits'] and source['body_count']==target['theorem_body_count'] and source['forbidden'] is False)
    check(prefix+'whole adopted peer binding',source['adopted_source_review']==target['source_review'])
    check(prefix+'accepted or preceding dependency closure',all(m in old_modules or m in {p['module'] for p in accepted} or not m.startswith('P196.') for m in target['direct_imports']) and target['module'] not in old_modules)
    check(prefix+'same original context no retry',entry['new_job']=={'GITHUB_REF_NAME':branch,'GITHUB_RUN_ATTEMPT':'1','GITHUB_RUN_ID':str(run['id']),'GITHUB_SHA':candidate} and entry['automatic_retry'] is False)
    check(prefix+'exact original predecessor sequence',entry['new_predecessor_objects']==seen)
    rec=entry['original_builder_result']
    keys=['module','source','source_sha256','source_snapshot','started_utc','lean_sha256','checker_sha256','steps','passed','source_unchanged']
    if 'olean_sha256' in rec: keys.append('olean_sha256')
    original={k:rec[k] for k in keys}
    original['steps']=[{k:s[k] for k in ['name','command','exit_code','seconds','maxrss_kib','log','log_sha256']} for s in rec['steps']]
    if i==0:
        top=[r for r in parsed if r.get('module')==target['module'] and r.get('passed') is True and 'receipt' in r]
        assert len(top)==1
        original['axioms']=top[0]['axioms']
        original['axiom_audit_passed']=rec['axiom_audit_passed']
    receipt_bytes=dump(original)
    check(prefix+'full exact original receipt serialization',sha(receipt_bytes)==entry['original_builder_receipt']['sha256'])
    save('reconstructed_receipts/target'+str(i+1).zfill(2)+'.json',receipt_bytes)
    check(prefix+'snapshot and binary pins',rec['module']==target['module'] and rec['source_sha256']==target['source_sha256'] and rec['source_unchanged'] is True and rec['source_snapshot'].endswith('/'+rec['started_utc']+'/source.lean') and rec['lean_sha256']==plan['runtime']['lean_sha256'] and rec['checker_sha256']==plan['runtime']['checker_sha256'])
    check(prefix+'real resource guard',entry['memory_available_before_build']>=plan['resources']['pre_build_memory_available_bytes'] and all(s['seconds']<1200 for s in rec['steps']))
    compile_step=rec['steps'][0]
    check(prefix+'exact compile command',compile_step['name']=='compile' and compile_step['command']==[plan['runtime']['lean'],'-j1','-o',rec['source'][:-5]+'.olean',rec['source']])
    check(prefix+'direct original compile record',any(r==dict(module=target['module'],**compile_step) for r in parsed))
    if i==0:
        replay=rec['steps'][1]
        check(prefix+'both native stages passed',rec['passed'] is True and len(rec['steps'])==2 and all(s['exit_code']==0 for s in rec['steps']))
        check(prefix+'exact checker command and direct record',replay['name']=='official_kernel_replay' and replay['command']==[plan['runtime']['checker'],target['module']] and any(r==dict(module=target['module'],**replay) for r in parsed))
        check(prefix+'exact audit names and outputs',set(rec['axioms'])==set(target['expected_audits']) and rec['axioms']==entry['axioms'] and entry['expected_audits']==target['expected_audits'])
        check(prefix+'only permitted axioms',rec['axiom_audit_passed'] is True and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in rec['axioms'].values()))
        check(prefix+'object and all inputs unchanged',entry['object_sha256']==rec['olean_sha256'] and entry['object_bytes']>0 and entry['accepted_inputs_sources_tools_predecessors_unchanged'] is True)
        accepted.append({'imports':target['direct_imports'],'module':target['module'],'object_sha256':entry['object_sha256'],'source_sha256':target['source_sha256']})
        seen.append({k:entry[k] for k in ['module','object_bytes','object_path','object_sha256']})
    else:
        check(prefix+'failed target retained unaccepted',rec['passed'] is False and len(rec['steps'])==1 and compile_step['exit_code']==1 and 'olean_sha256' not in rec and 'axioms' not in rec)
        check(prefix+'original memory failure retained exactly',console.decode().count('INTERNAL PANIC: out of memory')==1 and compile_step['log_sha256']=='cf6e327209e0b84b54d21e7f94dee3b0dbcb5dc178deaef11d95b6585d4c47e5' and compile_step['maxrss_kib']==8086868 and compile_step['seconds']==374.981142044)
check('complete Root execution gate adopted',read('adopted_root_gate.json')['root_checks']=={'passed':877,'failed':0})
check('complete Cap execution review exact',sha((BASE/'adopted_cap_control_review.json').read_bytes())=='c314134bc85d9a81405f29d3220bba6acc98658bf593d8859351f7b0c2d17074')
check('complete ancestry supplement exact',sha((BASE/'adopted_ancestry61_cap_review.json').read_bytes())=='70a1b9c42c222928fd2201bd0d1ec872c9141d77959fafd5d5b65076446f4e7a')
check('two audited native endpoints only',sum(len(t['axioms']) for t in report['completed_targets'])==2)
new_core=dict(core)
new_core.update(accepted_count=629,previous_accepted_count=628,previous_core_sha256=sha(core_bytes),pairs=core['pairs']+accepted,new_original_batch_receipt_sha256=report['original_result_sha256'],new_original_batch_complete=False,new_original_success_prefix_count=1,new_original_run_id=run['id'])
check('append-only629 exact old628 prefix',new_core['pairs'][:628]==core['pairs'] and len(new_core['pairs'])==629 and len({r['module'] for r in new_core['pairs']})==629)
result={'schema':'p196-native629-original-intake-validation/v1','checks':checks,'check_count':len(checks),'all_pass':all(x['pass'] for x in checks),'original_console_closed':True,'native_executions':0,'artifact_downloads':0}
save('root_intake_checks.json',dump(result))
if not result['all_pass']:
    print(json.dumps({'failed':[x for x in checks if not x['pass']]}));raise SystemExit(1)
core_output=dump(new_core);save('core629.json',core_output)
acceptance={'schema':'p196-native629-prefix-root-intake/v1','status':'ACCEPTED_EXACT_ONE_ORIGINAL_PREFIX_BATCH_FAILED','previous_accepted_count':628,'accepted_count':629,'accepted_ordinals':[629],'whole_batch_passed':False,'whole_batch_acceptance':None,'original_candidate':candidate,'original_tree':'897548500b862620c3e7d4fe9ed011bc5027ae41','run':run['id'],'job':160815511487,'attempt':1,'console':bind,'global_receipt':{'reported_path':report['original_result_path'],'reported_sha256':report['original_result_sha256'],'complete_projection':'original_console_projection.json','qualification':'The saved original console projects all complete target receipts and the failed target. Full global receipt and object bodies remain in the original artifact; Root did not download it.'},'core':dict(path='research/checkpoints/ffba-left-tail-verified52/native629-original-intake-20261223/core629.json',**pin(core_output)),'new_pairs':accepted,'successful_targets':report['completed_targets'],'failed_target':report['active_target'],'unattempted_targets':plan['targets'][2:],'original_artifact':artifact,'root_check_count':len(checks),'root_checks_file':'root_intake_checks.json','resources':plan['resources'],'accepted_prefix_unchanged':True,'original_receipt_serialization':'Both original builder receipts were reconstructed with exact insertion order and match their recorded SHA256, including the failed second receipt.','forbidden_actions':{'accepted_rebuilds':0,'accepted_replays':0,'original629_log_reacquisitions':0,'prior_original_log_reacquisitions':0,'root_artifact_downloads':0,'automatic_retry':False},'mathematical_status':'P196_UNRESOLVED_FIRST228_NO_WITNESS','canonical_main_integration':'PENDING_EXISTING_MAINTENANCE_AND_CANONICAL_VERIFICATION_GATES'}
acceptance_bytes=dump(acceptance);save('acceptance629.json',acceptance_bytes)
print(json.dumps({'status':'PASS','checks':len(checks),'accepted':629,'new_pairs':accepted,'core':pin(core_output),'acceptance':pin(acceptance_bytes),'failed':report['active_target']['module'],'unattempted':23}))
