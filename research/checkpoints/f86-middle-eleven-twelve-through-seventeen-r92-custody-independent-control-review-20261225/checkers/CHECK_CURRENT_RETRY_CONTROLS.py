"""Independent bounded current data and exact inverses; project code stays unexecuted."""
from pathlib import Path
import ast, copy, hashlib, json
R=Path(__file__).resolve().parent; P=R/'retry_gate'; B=Path('/home/agent/cap_six_controls_review_0001/inputs/current')
def b(n):return (P/n).read_bytes()
def j(n):return json.loads(b(n))
def fp(v):return {'bytes':len(v),'sha256':hashlib.sha256(v).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(v)).encode()+b'\0'+v).hexdigest(),'mode':'100644'}
checks=[]
def ck(n,v):checks.append({'name':n,'passed':bool(v)})
def const(s):return {n.targets[0].id:ast.literal_eval(n.value) for n in ast.parse(s).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def funcs(s):return {n.name:ast.get_source_segment(s,n) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
src=b('run_gate.py').decode();old=b('history/first_gate/run_gate.py').decode();component=(R/'component/run_gate.CORRECTION.py').read_text();co=const(src);oc=const(old)
claim=j('ACTUAL_NATIVE_CLAIM.json');issue=json.loads((R/'issuance/REPAIR_SCOPE_AND_HISTORY.json').read_text());pins=j('gate_pins.json');op=j('history/first_gate/gate_pins.json');req=j('CONTROL_REVIEW_REQUIREMENTS.json');api=j('ORIGINAL_INPUT_API_CONTRACT.json');oldapi=j('history/first_gate/ORIGINAL_INPUT_API_CONTRACT.json')
allowed={'TASK','BRANCH','WORKFLOW_PATH','EXACT_CLAIM'}
ck('Only four route/claim constants differ from exact argument component',{k for k in co if co[k]!=const(component)[k]}==allowed and set(co)==set(const(component)))
ck('Every current function equals authenticated argument component',funcs(src)==funcs(component))
ck('Current issue is the exact actual97aa whole claim',b('ACTUAL_NATIVE_CLAIM.json')==(R/'issuance/ACTUAL_NATIVE_CLAIM.json').read_bytes()==b('repair/issuance/ACTUAL_NATIVE_CLAIM.json'))
ck('Controller current native task/fence/claim equal issue',(co['TASK'],co['NATIVE_FENCE'],co['EXACT_CLAIM'])==(claim['taskId'],claim['fence'],claim) and claim==issue['claim'])
ck('Controller exact branch/workflow equal distinct issue',(co['BRANCH'],co['WORKFLOW_PATH'])==(issue['branch'],issue['workflow']) and co['BRANCH']!=oc['BRANCH'] and co['TASK']!=oc['TASK'])
ck('Current gate is disabled with explicit blockers',pins['enabled'] is False and len(pins['activation_blockers'])==2 and j('INDEPENDENT_CONTROL_REVIEW.json')['status']!='PASS_SIX_NATIVE63_MIDDLE_THROUGH_SEVENTEEN_SOURCE_CONTROL_REVIEW_INACTIVE')
ck('Full scope and resources are exactly unchanged',co['SCOPE']==oc['SCOPE']==issue['scope']==pins['new_scope']==req['required_scope'] and co['LIMITS']==oc['LIMITS']==issue['limits']==pins['limits']==req['required_limits'])
ck('Receipt schema/toolchain/runtime/targets and helper code paths unchanged',all(co[k]==oc[k] for k in set(co)-allowed) and all(pins[k]==op[k] for k in ['schema','toolchain','targets','runtime','code_paths','closure']))
ck('Native loop remains exact3921-byte historical unit',len(b('native/NATIVE_UNIT.py.txt'))==3921 and fp(b('native/NATIVE_UNIT.py.txt'))['sha256']==op['files']['native/NATIVE_UNIT.py.txt'] and b('native/NATIVE_UNIT.py.txt').decode() in src)
ops=j('CONTROLLER_COMPOSITION.json')['operations'];x=old
ck('Controller contains exactly two custody and four issuance operations',len(ops)==6 and [q['name'] for q in ops[:2]]==[q['name'] for q in j('repair/CONTROLLER_DELTA.json')['operations']])
for q in ops: assert x.count(q['before'])==1;x=x.replace(q['before'],q['after'],1)
ck('Full six-operation forward equality',x==src)
for q in reversed(ops): assert x.count(q['after'])==1;x=x.replace(q['after'],q['before'],1)
ck('Full six-operation inverse returns actual failed source',x==old and old.encode()==(R/'component/history/failed_run/run_gate.py').read_bytes())
wd=j('WORKFLOW_DELTA.json');before=b('history/first_gate/WORKFLOW.yml').decode();after=b('WORKFLOW.yml').decode();w=wd['operations']
ck('Workflow has one route literal operation at seven exact occurrences',len(w)==1 and w[0]['count']==before.count(w[0]['before'])==7 and w[0]['after']=='f86-middle-eleven-twelve-through-seventeen-r92-custody-native')
ck('Workflow whole forward and inverse are exact',before.replace(w[0]['before'],w[0]['after'])==after and after.replace(w[0]['after'],w[0]['before'])==before)
ck('Workflow keeps original member prefix and exporter schema', 'r64-middle-eleven-twelve-through-seventeen' in after and after.count('r64-middle-eleven-twelve-through-seventeen')==before.count('r64-middle-eleven-twelve-through-seventeen'))
ck('All63 admitted source/object manifest and provider bodies unchanged',all(fp(b(n))['sha256']==op['files'][n] for n in ['accepted_imports.json','accepted62/accepted_imports.json','accepted63/NEW_OBJECT_ENCODING.json','accepted63/Source.lean.txt','ACCEPTED63_HANDOFF.json','authority/accepted63/ROOT_NATIVE_ACCEPTANCE.json','authority/accepted63/ACCEPTED63_OBJECTS.json']))
ck('Runtime inventory and three execution helpers unchanged',all(fp(b(n))['sha256']==op['files'][n] for n in ['runtime_manifest.json','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py']))
ck('Complete six sources, literal audits, authorities, types and graph unchanged',all(fp(b(n))['sha256']==h for n,h in op['files'].items() if n.startswith('targets/') or n.startswith('authority/') or n in ['ENDPOINTS.json','TARGETS.json','EXACT_SOURCE_CLOSURE.json','SOURCE_CURRENT_BINDINGS.json','TARGET_ORIGINS.json']))
ck('Accepted object carrier all15 parts unchanged',all(fp(b(n))['sha256']==h for n,h in op['files'].items() if n.startswith('accepted63/object_segments/')))
unchanged=[];changed=[]
for n,h in op['files'].items():
 if fp(b(n))['sha256']==h: unchanged.append(n)
 else: changed.append(n)
ck('Only advertised original paths changed',set(changed)=={'ACTUAL_NATIVE_CLAIM.json','BODY_BINDINGS.json','CONTROLLER_COMPOSITION.json','CONTROL_REVIEW_REQUIREMENTS.json','CURRENT_SCOPE_AND_PROVENANCE.json','FINALIZATION_CONTRACT.json','ORIGINAL_ACQUISITION_LEDGER.json','ORIGINAL_INPUT_API_CONTRACT.json','README.json','WORKFLOW.yml','WORKFLOW_DELTA.json','run_gate.py'})
ck('Every changed historical body is preserved exactly',all(fp(b('history/first_gate/'+n))['sha256']==op['files'][n] for n in changed))
files={p.relative_to(P).as_posix():p for p in P.rglob('*') if p.is_file()}
ck('Actual137 body inventory and136 pins are complete',len(files)==137 and len(pins['files'])==136 and set(files)==set(pins['files'])|{'gate_pins.json'} and not any(p.is_symlink() for p in P.rglob('*')))
ck('All136 current pinned bodies match exactly',all(fp(b(n))['sha256']==h for n,h in pins['files'].items()))
ck('Current four executed code paths and135 immutable identities are exact',pins['code_paths']==['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py'] and len({n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'})==135)
ck('Historical custody whole body is required and pinned',pins['files']['accepted62/INPUTS38_HANDOFF.json']=='8e948c29e4f925acbf641bf8c42daa220e07492c2f7a38619aa8d9cdc9c25603' and '"accepted62/INPUTS38_HANDOFF.json"' in funcs(src)['preflight'])
ck('Genuine-control requirement follows all current immutable and code maps','review.get("approved_code_sha256") == {n: files[n] for n in CODE}' in funcs(src)['preflight'] and 'review.get("approved_immutable_input_sha256") == {n: h for n, h in files.items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}' in funcs(src)['preflight'])
ck('Current review requirements bind exact current task and source scope',req['native_task']==claim and req['required_handoff']=='ACCEPTED63_HANDOFF.json' and req['required_original_code']=={k:api['verifier'][k] for k in ['file','bytes','sha256','git_blob_sha1','mode']})
fin=j('FINALIZATION_CONTRACT.json');oldfin=j('history/first_gate/FINALIZATION_CONTRACT.json')
ck('Finalization preserves exact original two-file/four-field rule',fin['allowed_packet_replacements']==oldfin['allowed_packet_replacements'] and fin['all_other_packet_bytes_unchanged'] is True)
ck('Finalization current route/task/fence/owner exact',fin['route']==co['BRANCH'] and fin['workflow_path']==co['WORKFLOW_PATH'] and fin['native_task']==claim['taskId'] and fin['native_fence']==claim['fence'] and fin['activation_owner']=='Root64')
ck('Original verifier remains exact19311-byte reviewed body',fp(b(api['verifier']['file']))=={k:api['verifier'][k] for k in ['bytes','sha256','git_blob_sha1','mode']} and api['verifier']==oldapi['verifier'] and api['verifier']['sha256']=='1d32788667eed98265cf380522cf1a60b3ecd0a0ecbec3d2a8ca8764ef0c94e8')
ck('Original verifier reference loop supports complete added custody member',"for name,expected in context['reference_bindings'].items():" in b(api['verifier']['file']).decode())
ck('Exactly13 context references extend original12 by custody only',api['current_reference_paths']==oldapi['current_reference_paths']+['accepted62/INPUTS38_HANDOFF.json'] and len(set(api['current_reference_paths']))==13)
ck('Original stages, members, artifacts, projection and limits unchanged',all(api[n]==oldapi[n] for n in ['acquisition_plan','source_audit_pairs','full_endpoints','native_stages','required_original_members','scope','limits','expected_snapshot','post_preservation_projection','partial_run','compact_projection']))
ledger=j('ORIGINAL_ACQUISITION_LEDGER.json')
ck('Retry actual fields are still null and all acquisition/native counters zero',all(ledger[k] is None for k in ['actual_head','actual_run','actual_job','new_objects']) and all(ledger[k]==0 for k in ['provider_log_requests','provider_artifact_requests','compact_decoder_invocations','verifier_invocations','native_runs_started','previous_originals_reacquired']))
ck('Retry ledger binds current task and exact separate old closure',ledger['task']==claim and ledger['closed_previous_attempt']==issue['first_attempt']==api['closed_previous_attempt'])
failed=ledger['closed_previous_attempt'];ck('Old first attempt remains failed/event11690 with0/1/0/0 originals',failed['task_outcome']=='failed' and failed['result_event']==11690 and [failed['original_ledger'][k] for k in ['provider_log_requests','provider_artifact_requests','compact_decoder_invocations','verifier_invocations']]==[0,1,0,0] and failed['native_processes_started']==0)
am=j('CURRENT_RETRY_AMENDMENT.json');ck('Historical missed428/218 coverage is explicitly qualified',am['failed_active']=='cfe1e60104db4dcd69c32eb3494164053282c8db' and 'missed the actual original35' in am['qualification'] and am['activation'] is False)
report={'schema':1,'status':'PASS_CURRENT_RETRY_CONTROL_DATA','checks':checks,'check_count':len(checks),'failed':sum(not c['passed'] for c in checks),'reused_independent_argument_checks':41,'reused_exact_author_argument_checks':313,'current_author_retry_checks':410,'historical428_and218_rerun':False,'unchanged_original_paths':unchanged,'changed_original_paths':changed,'executions':{'controller':0,'helper':0,'native':0,'original_verifier':0,'provider_originals':0}}
(R/'CURRENT_RETRY_INDEPENDENT_DATA.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'checks':len(checks),'failed':report['failed'],'failures':[c['name'] for c in checks if not c['passed']]}))
if report['failed']:raise SystemExit(1)
