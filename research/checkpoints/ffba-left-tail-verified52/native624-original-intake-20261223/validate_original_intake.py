"""Validate saved ORIGINAL624 evidence only; no proof, build, archive, or network execution."""
from pathlib import Path
import json, hashlib, re
BASE=Path(__file__).resolve().parent
CONTROL=BASE.parent/'native624/controls'
ACT=BASE.parent/'native624_activation/ROOT_LIVE_ACTIVATION.json'
checks=[]
def check(name, condition):
    checks.append({'name':name,'pass':bool(condition)})
def sha(b): return hashlib.sha256(b).hexdigest()
def dump(value): return (json.dumps(value,indent=2,ensure_ascii=True)+'\n').encode()
def sorted_dump(value): return (json.dumps(value,indent=2,sort_keys=True,ensure_ascii=True)+'\n').encode()
def read(name): return json.loads((BASE/name).read_text())
def pin(b):
    return {'bytes':len(b),'sha256':sha(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(name,b):
    p=BASE/name
    if p.exists(): assert p.read_bytes()==b, 'Existing evidence differs: '+name
    else: p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
console=(BASE/'original_job_console.log').read_bytes()
bind=read('console_binding.json')
check('single saved exact console',pin(console)=={k:bind[k] for k in ['bytes','sha256','git_blob']} and bind['acquisitions']==1)
parsed=[]
for line in console.decode().splitlines():
    v=re.sub(r'^\d{4}-\d\d-\d\dT\S+ ','',line)
    if v.startswith('{'):
        try: parsed.append(json.loads(v))
        except json.JSONDecodeError: pass
preflight,provider,runtime=parsed[:3]
report=parsed[-1]
check('complete console projection saved',report==read('original_console_projection.json'))
check('provider projection saved',provider==read('provider_projection.json'))
check('runtime projection saved',runtime==read('runtime_projection.json'))
plan_bytes=(CONTROL/'target_plan.json').read_bytes();plan=json.loads(plan_bytes)
core_bytes=(CONTROL/'core623.json').read_bytes();core=json.loads(core_bytes)
run=read('run_metadata.json');jobs=read('job_metadata.json')['jobs']
artifacts=read('artifact_metadata.json')['artifacts']
candidate='1dab08287d846de6d5e32665ffb211034b12651f'
branch='ci/ffba-three-same-j-repair624-20261223'
check('original run attempt head branch',run['id']==51994212083 and run['run_attempt']==1 and run['head_sha']==candidate and run['head_branch']==branch and run['event']=='push')
check('original completed failed run',run['status']=='completed' and run['conclusion']=='failure')
check('single original completed job',len(jobs)==1 and jobs[0]['id']==160759202976 and jobs[0]['run_id']==run['id'] and jobs[0]['status']=='completed' and jobs[0]['conclusion']=='failure')
steps={x['number']:x for x in jobs[0]['steps']}
check('original preparation and evidence retention succeeded',all(steps[n]['conclusion']=='success' for n in [2,3,4,5,7]) and steps[6]['conclusion']=='failure')
check('pinned plan',sha(plan_bytes)=='369795fbffc636afef5a9f11e4fe60ae80594e465c0a8ce9b2f153581c13efad'==report['plan_sha256'])
check('existing623 authority exact',sha(core_bytes)=='b12c0801401178fa3430f0ce68a412aa37253e2f06060d3e6fd0cd130fa7b9e6'==report['core_sha256'] and core['accepted_count']==len(core['pairs'])==623)
check('fixed30 targets117 audits',len(plan['targets'])==30 and sum(len(x['expected_audits']) for x in plan['targets'])==117)
check('root candidate bindings and static gate',json.loads(ACT.read_text())['observations']['root92NativeRootValidation']['all_pass'])
check('static original preflight',preflight['status']=='PASS_STATIC_INPUTS_AST_AND_REAL_RESOURCES' and all(preflight[k]==0 for k in ['compiler_calls','checker_calls','payload_calls','project_imports']) and len(preflight['parsed_python'])==8)
check('original288 byte provider exact fields',all(provider.get(k)==v for k,v in plan['providers'][0]['receipt_expected'].items()))
check('provider zero execution and reassessment',all(provider[k]==0 for k in plan['providers'][0]['zero_counters']))
check('provider receipt exact serialization',sha(sorted_dump(provider))==runtime['provider_receipt_sha256'])
check('runtime copied ZIP exact',runtime['zip_sha256']==plan['runtime']['zip_sha256'] and runtime['zip_bytes']==plan['runtime']['zip_bytes'] and runtime['transport_artifact_id']==17926018862)
check('runtime restoration without extra download or proofs',runtime['status']=='PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION' and all(runtime[k]==0 for k in ['download_attempts','compiler_calls','checker_calls','runtime_builds','accepted_rebuilds','accepted_replays','acceptance_assessments']))
for k in ['lean','checker']:
    check('runtime '+k+' exact binary',runtime[k]['path']==plan['runtime'][k] and runtime[k]['sha256']==plan['runtime'][k+'_sha256'])
check('all staged pairs sources tools and prefix unchanged',report['all288_and30_sources_tools_and_verified_prefix_unchanged'] is True and report['all288_provider_pairs_runtime_zip_and_receipts_unchanged'] is True and report['tools_after']==report['tools_before'])
check('original closure catalog pins',report['closure_sha256']==sha((CONTROL/'accepted288_closure.json').read_bytes()) and report['provider_catalog_sha256']==sha((CONTROL/'provider_catalog.json').read_bytes()))
check('original failed batch not auto accepted',report['status']=='FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED' and report['root_intake_pending'] is True and report['automatic_catalog_append'] is False and report['accepted_catalog_unchanged']==623)
check('original four attempted first three complete',report['builder_call_attempts']==4 and len(report['completed_targets'])==3 and report['builder_targets']==[x['module'] for x in plan['targets'][:4]])
check('input selected288',report['selected_accepted_pairs']==report['provider_union_pairs']==288)
check('artifact exact original run',len(artifacts)==1 and artifacts[0]['workflow_run']['id']==run['id'] and artifacts[0]['workflow_run']['head_sha']==candidate and artifacts[0]['workflow_run']['head_branch']==branch and artifacts[0]['expired'] is False)
artifact=artifacts[0]
check('artifact original metadata console digest',artifact['id']==17929338815 and artifact['size_in_bytes']==3864514010 and artifact['digest']=='sha256:a1d503acbffa6b6f7a9c98f831751d61581ae92a34ffca1c1bf7a032e992b9bf' and ('Artifact ID '+str(artifact['id'])) in console.decode() and artifact['digest'][7:] in console.decode())
sources=read('source_inspection.json')
old_modules={x['module'] for x in core['pairs']}
accepted=[]
seen=[]
for i,entry in enumerate(report['completed_targets']+[report['active_target']]):
    target=plan['targets'][i];source=sources[i];b=(CONTROL/target['source_file']).read_bytes()
    prefix='target'+str(i+1)+': '
    check(prefix+'exact module source original position',entry['position']==i+1 and entry['module']==target['module'] and entry['source_sha256']==target['source_sha256'])
    check(prefix+'source exact bytes SHA Git',pin(b)=={'bytes':target['source_bytes'],'sha256':target['source_sha256'],'git_blob':target['source_git_blob']} and source['source_sha256']==target['source_sha256'])
    check(prefix+'imports audits body count',source['imports']==target['direct_imports'] and source['audits']==target['expected_audits'] and source['body_count']==target['theorem_body_count'] and source['forbidden'] is False)
    check(prefix+'whole adopted source review bound',source['adopted_source_review']==target['source_review'])
    check(prefix+'dependency closure already accepted or original predecessor',all(m in old_modules or m in {p['module'] for p in accepted} or not m.startswith('P196.') for m in target['direct_imports']) and target['module'] not in old_modules)
    check(prefix+'same original run attempt commit',entry['new_job']=={'GITHUB_REF_NAME':branch,'GITHUB_RUN_ATTEMPT':'1','GITHUB_RUN_ID':str(run['id']),'GITHUB_SHA':candidate} and entry['automatic_retry'] is False)
    check(prefix+'exact predecessor object sequence',entry['new_predecessor_objects']==seen)
    rec=entry['original_builder_result']
    keys=['module','source','source_sha256','source_snapshot','started_utc','lean_sha256','checker_sha256','steps','passed','source_unchanged']
    if 'olean_sha256' in rec:keys.append('olean_sha256')
    original={k:rec[k] for k in keys}
    original['steps']=[{k:s[k] for k in ['name','command','exit_code','seconds','maxrss_kib','log','log_sha256']} for s in rec['steps']]
    if i<3:
        top=[r for r in parsed if r.get('module')==target['module'] and r.get('passed') is True and 'receipt' in r]
        assert len(top)==1
        original['axioms']=top[0]['axioms']
        original['axiom_audit_passed']=rec['axiom_audit_passed']
    receipt_bytes=dump(original)
    check(prefix+'complete original receipt serialization',sha(receipt_bytes)==entry['original_builder_receipt']['sha256'])
    save('reconstructed_receipts/target'+str(i+1).zfill(2)+'.json',receipt_bytes)
    check(prefix+'snapshot and binary pins',rec['module']==target['module'] and rec['source_sha256']==target['source_sha256'] and rec['source_unchanged'] is True and rec['source_snapshot'].endswith('/'+rec['started_utc']+'/source.lean') and rec['lean_sha256']==plan['runtime']['lean_sha256'] and rec['checker_sha256']==plan['runtime']['checker_sha256'])
    check(prefix+'real resource guard',entry['memory_available_before_build']>=plan['resources']['pre_build_memory_available_bytes'] and all(s['seconds']<1200 for s in rec['steps']))
    compile_step=rec['steps'][0]
    check(prefix+'exact compile command',compile_step['name']=='compile' and compile_step['command']==[plan['runtime']['lean'],'-j1','-o',rec['source'][:-5]+'.olean',rec['source']])
    check(prefix+'direct original compile record',any(r==dict(module=target['module'],**compile_step) for r in parsed))
    if i<3:
        replay=rec['steps'][1]
        check(prefix+'both native stages passed',rec['passed'] is True and len(rec['steps'])==2 and all(s['exit_code']==0 for s in rec['steps']))
        check(prefix+'exact checker direct record',replay['name']=='official_kernel_replay' and replay['command']==[plan['runtime']['checker'],target['module']] and any(r==dict(module=target['module'],**replay) for r in parsed))
        check(prefix+'exact audit names',set(rec['axioms'])==set(target['expected_audits']) and rec['axioms']==entry['axioms'] and entry['expected_audits']==target['expected_audits'])
        check(prefix+'only permitted axioms',rec['axiom_audit_passed'] is True and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in rec['axioms'].values()))
        check(prefix+'original object and inputs unchanged',entry['object_sha256']==rec['olean_sha256'] and entry['object_bytes']>0 and entry['accepted_inputs_sources_tools_predecessors_unchanged'] is True)
        accepted.append({'imports':target['direct_imports'],'module':target['module'],'object_sha256':entry['object_sha256'],'source_sha256':target['source_sha256']})
        seen.append({k:entry[k] for k in ['module','object_bytes','object_path','object_sha256']})
    else:
        check(prefix+'failure retained unaccepted',rec['passed'] is False and len(rec['steps'])==1 and compile_step['exit_code']==1 and 'olean_sha256' not in rec and 'axioms' not in rec)
        check(prefix+'actual original OOM preserved','INTERNAL PANIC: out of memory' in console.decode() and compile_step['maxrss_kib']==7953808 and compile_step['seconds']==345.376843936)
check('exactly eight native audited endpoints',sum(len(t['axioms']) for t in report['completed_targets'])==8)
new_core=dict(core)
new_core.update(accepted_count=626,previous_accepted_count=623,previous_core_sha256=sha(core_bytes),pairs=core['pairs']+accepted,new_original_batch_receipt_sha256=report['original_result_sha256'],new_original_batch_complete=False,new_original_success_prefix_count=3,new_original_run_id=run['id'])
check('append-only626 exact old prefix',new_core['pairs'][:623]==core['pairs'] and len(new_core['pairs'])==626 and len({r['module'] for r in new_core['pairs']})==626)
result={'schema':'p196-native624-original-intake-validation/v1','checks':checks,'check_count':len(checks),'all_pass':all(x['pass'] for x in checks),'original_console_closed':True,'native_executions':0,'artifact_downloads':0}
save('root_intake_checks.json',dump(result))
if not result['all_pass']:
    print(json.dumps({'failed':[x for x in checks if not x['pass']]}));raise SystemExit(1)
core_output=dump(new_core);save('core626.json',core_output)
acceptance={'schema':'p196-native624-prefix-root-intake/v1','status':'ACCEPTED_EXACT_THREE_ORIGINAL_PREFIX_BATCH_FAILED','previous_accepted_count':623,'accepted_count':626,'accepted_ordinals':[624,625,626],'whole_batch_passed':False,'whole_batch_acceptance':None,'original_candidate':candidate,'original_tree':'ea17b5b411b602f19911baf67952dd1600327098','run':run['id'],'job':160759202976,'attempt':1,'console':bind,'global_receipt':{'reported_path':report['original_result_path'],'reported_sha256':report['original_result_sha256'],'complete_projection':'original_console_projection.json','qualification':'The exact runner console projects every complete target receipt and the failed target. The full global receipt and object bodies remain in the original artifact; Root did not download it.'},'core':dict(path='research/checkpoints/ffba-left-tail-verified52/native624-original-intake-20261223/core626.json',**pin(core_output)),'new_pairs':accepted,'successful_targets':report['completed_targets'],'failed_target':report['active_target'],'unattempted_targets':plan['targets'][4:],'original_artifact':artifact,'root_check_count':len(checks),'root_checks_file':'root_intake_checks.json','resources':plan['resources'],'accepted_prefix_unchanged':True,'original_receipt_serialization':'Every complete original builder receipt was reconstructed in the exact insertion order and its bytes match the recorded SHA256, including the failed fourth receipt.','forbidden_actions':{'accepted_rebuilds':0,'accepted_replays':0,'original624_log_reacquisitions':0,'original621_log_reacquisitions':0,'original616_log_reacquisitions':0,'root_artifact_downloads':0,'automatic_retry':False},'mathematical_status':'P196_UNRESOLVED_FIRST228_NO_WITNESS','canonical_main_integration':'PENDING_EXISTING_MAINTENANCE_AND_CANONICAL_VERIFICATION_GATES'}
acceptance_bytes=dump(acceptance);save('acceptance626.json',acceptance_bytes)
print(json.dumps({'status':'PASS','checks':len(checks),'accepted':626,'new_modules':accepted,'core':pin(core_output),'acceptance':pin(acceptance_bytes),'failed':report['active_target']['module'],'unattempted':26}))
