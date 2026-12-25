#!/usr/bin/env python3
"""Read-only byte/JSON review of the fixed cut-chain orchestration; no subject execution."""
from pathlib import Path
import hashlib,json,re
P=Path('/workspace/scratch/41adaf5a294f/profile_cut_chain/first_batch_preparation_0001')
OUT=Path(__file__).parent
CHECKS=[]
def check(ok,label):
    CHECKS.append({'label':label,'pass':bool(ok)})
    if not ok: raise RuntimeError(label)
def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def raw(name): return (P/name).read_bytes()
def text(name): return raw(name).decode()
def data(name): return json.loads(raw(name))
def function(body,name):
    match=re.search(r'^def '+re.escape(name)+r'\(',body,re.M)
    check(match is not None,'function exists '+name)
    tail=body[match.start():]
    end=re.search(r'\n(?=def |class |if __name__)',tail)
    return (tail[:end.start()] if end else tail).rstrip()+'\n'
remote=json.loads((OUT/'remote_file_rows.json').read_text())
actual={str(p.relative_to(P)):p.read_bytes() for p in P.rglob('*') if p.is_file()}
check(len(remote)==len(actual)==59,'exact 59 immutable subject paths')
check(set(actual)=={r['path'] for r in remote},'remote/local path set')
for row in remote:
    b=actual[row['path']]
    check(len(b)==row['size'],'remote byte size '+row['path'])
    check(git(b)==row['sha'],'remote Git identity '+row['path'])
manifest=data('source_manifest.json')
check(sha(raw('source_manifest.json'))=='ddfc61d1f1fe61ef2a462e46b8632f83c27396cc9c286842571b019021d26a4b','exact manifest')
check(len(manifest['files'])==58,'58 payloads plus manifest')
check({r['path'] for r in manifest['files']}==set(actual)-{'source_manifest.json'},'manifest full payload set')
for row in manifest['files']:
    b=actual[row['path']]
    check(sha(b)==row['sha256'] and len(b)==row['bytes'],'manifest pin '+row['path'])
plan=data('plan.unbound.json')
check(plan['status']=='INERT_PENDING_GENUINE_LOOP_CUT_ACCEPTANCE','inert plan')
for k in ('actual_loop_acceptance','base_binding_sha256','base_inventory_sha256','base_execution_inputs_sha256','requirements_sha256','restorer_sha256','base_protected_paths','base_distinct_payloads','actual_run_id','actual_job_id','actual_source_commit','actual_artifact','independent_execution_review'):
    check(plan[k] is None,'future field null '+k)
for row in plan['frozen_source_files']:
    b=actual[row['path']]
    check(sha(b)==row['sha256'] and len(b)==row['bytes'],'plan pin '+row['path'])
names=['ProfileCutExactness','ProfileFiniteCutClause','ProfileCutSeparator']
counts=[4,3,4]
sources=['d2f0a03fe019d77cd75ee03a3474f3b315ddf958e83ee4d7661ab632bcba357b','d94d2ab781c0b5a625b386c240334f3d0b9f0cedd698da5c48e6d63d902cd742','82e83389ca7d734441612d9c7e524d0edc6e11dd6fef8c630e735a173862ade2']
review_names=['CutExactness','FiniteCutClause','Separator']
for i,stage in enumerate(plan['stages']):
    check(stage['index']==i and stage['name']==names[i] and stage['endpoint_count']==counts[i],'fixed stage '+str(i))
    check(stage['accepted_dependency_count']==81+i and stage['closure_count']==82+i,'fixed closure '+str(i))
    check(stage['source_sha256']==sources[i]==sha(raw('sources/'+names[i]+'.lean.txt')),'adopted source '+str(i))
    review=data('reviews/'+review_names[i]+'_source_API.json')
    check(review['status']==stage['source_review']['status'],'existing review status '+str(i))
    for k in ('actual_compile_receipt','actual_object','actual_official_receipt','actual_invocation','actual_stage_verification'):
        check(stage[k] is None,'stage future field null '+str(i)+' '+k)
    endpoint_names=re.findall(r'(?m)^theorem\s+([A-Za-z0-9_]+)',text('sources/'+names[i]+'.lean.txt'))
    check(all(e in endpoint_names for e in stage['endpoints']),'all ordered existing endpoints '+str(i))
check(sum(counts)==plan['endpoint_count']==11 and plan['module_count']==3,'fixed 3/11')
derivations=[]
for name in names:
    derivations += [
      ('derivations/'+name+'_compile.json','history/cut_exactness_unbound/compile_new_module.py.template','templates/'+name+'/compile_new_module.py.template'),
      ('derivations/'+name+'_official.json','history/reviewed_loop_run_first_replay.py.template','templates/'+name+'/run_first_replay.py.template')]
derivations += [('derivations/restorer.json','history/accepted_loop_restore_inputs.py','templates/restore_inputs.py.template'),('derivations/diagnostic.json','history/accepted_loop_print_retained_diagnostics.py','print_retained_diagnostics.py')]
derivation_results=[]
for name,parent,target in derivations:
    d=data(name); before=text(parent); current=before
    check(sha(before.encode())==d['parent_sha256'],'derivation parent '+name)
    check(len(d['edits'])==d['operation_count'],'derivation count '+name)
    for e in d['edits']:
        check(sha(current.encode())==e['before_sha256'],'edit before '+name+' '+e['label'])
        positions=[m.start() for m in re.finditer(re.escape(e['before']),current)]
        check(len(positions)==e['occurrences'] and positions==e['positions'],'exact occurrence positions '+name+' '+e['label'])
        current=current.replace(e['before'],e['after'])
        check(sha(current.encode())==e['after_sha256'],'edit after '+name+' '+e['label'])
    check(current==text(target) and sha(current.encode())==d['output_sha256'],'exact forward '+name)
    for e in reversed(d['edits']):
        for pos in reversed(e['result_positions']):
            check(current[pos:pos+len(e['after'])]==e['after'],'exact inverse span '+name+' '+e['label'])
            current=current[:pos]+e['before']+current[pos+len(e['after']):]
        check(sha(current.encode())==e['before_sha256'],'inverse prior hash '+name+' '+e['label'])
    check(current==before,'complete exact inverse '+name)
    derivation_results.append({'path':name,'operations':d['operation_count'],'substitutions':sum(e['occurrences'] for e in d['edits']),'exact_forward_inverse':True})
reuse=data('derivations/coordinator_reuse.json')
for row in reuse['inherited_unchanged_helpers']:
    old=function(text('history/accepted_loop_run_first_compile.py'),row['name'])
    new=function(text('templates/run_fixed_batch.py.template'),row['name'])
    check(old==new and sha(new.encode())==row['sha256'] and len(new.encode())==row['bytes'],'unchanged coordinator helper '+row['name'])
for name in names:
    for helper in ('need','sha','write','_audit','protected'):
        check(function(text('history/reviewed_loop_run_first_replay.py.template'),helper)==function(text('templates/'+name+'/run_first_replay.py.template'),helper),'unchanged official helper '+name+' '+helper)
check(sha(raw('replay_owned_module.py'))=='6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c','original official helper')
inputs=data('reference/known_1040_execution_inputs.json')
inventory=data('reference/known_80_import_inventory.json')
requirements=data('reference/known_1040_requirements.json')
by_path={r['path']:r for r in inputs['protected_files']}
check(len(inputs['protected_files'])==len(by_path)==1040,'original 1040 unique paths')
check(len(inventory['modules'])==80 and len({r['module'] for r in inventory['modules']})==80,'original eighty pairs')
check(requirements['required_paths']==len(requirements['destinations'])==1040 and requirements['distinct_payloads']==len(requirements['contents'])==695,'original complete locator map')
for r in requirements['destinations']:
    check(r['path'] in by_path and by_path[r['path']]['sha256']==r['sha256'],'original restoration pin '+r['path'])
    payload=requirements['contents'][r['content_key']]
    check(payload['sha256']==r['content_key']==r['sha256'] and payload['bytes']==r['bytes'],'original payload identity '+r['path'])
for r in inventory['modules']:
    for kind in ('source','object'):
        path='/workspace/scratch/41adaf5a294f/'+r[kind]
        check(by_path[path]['sha256']==r[kind+'_sha256'] and next(x['bytes'] for x in requirements['destinations'] if x['path']==path)==r[kind+'_bytes'],'old dependency pinned '+r['module']+' '+kind)
coordinator=text('templates/run_fixed_batch.py.template')
guard=text('batch_binding.py')
renderer=text('binding/render_bound_batch.js')
workflow=text('workflow.yml.draft')
for fragment in ["for index in range(3):","guard.verified_predecessors(index, verified)","No prior current-stage directory; never resume or repeat a successful stage","No prior official helper invocation","PENDING_EXTERNAL_ORIGINAL_EVIDENCE_REVIEW"]:
    check(fragment in coordinator,'fixed coordinator boundary '+fragment)
for fragment in ["'not_an_independent_review': True","PASS_FIXED_CUT_CHAIN_SOURCE_AND_EXECUTION_BOUNDARY","No compile protection omitted from official scope","Original ordered axiom result","No hidden compile retry"]:
    check(fragment in guard,'fixed guard boundary '+fragment)
for fragment in ['actual_loop_acceptance','actual_compile_receipt','No accepted original payload locator changed','Exact original artifact custody','Exact retained SDK/checker runtime','Full exact original template inverse']:
    check(fragment in renderer,'fixed renderer boundary '+fragment)
check(coordinator.count("child(command, sd / 'compile_helper.log', 180, sanitized_environment())")==1,'single fixed compile callsite')
check("sd / 'official_wrapper.log', 2600, sanitized_environment()" in coordinator,'single fixed official callsite')
check(coordinator.count("STATE / 'restoration_driver.log', 1800, restore_env")==1,'single restoration callsite')
check("state['compile_helper_invocations'] == state['official_helper_invocations'] == 3" in coordinator,'exact successful batch counts')
check('contents: read' in workflow and 'actions: read' in workflow and 'write' not in workflow,'read-only workflow permissions')
check('timeout-minutes: 180' in workflow and 'cancel-in-progress: false' in workflow,'outer batch resources')
check(workflow.count('if: always()')==2 and 'retention-days: 30' in workflow,'original always retention')
check('__BOUND_FIXED_BATCH_PLAN_SHA256__' in coordinator and "Inert batch cannot execute before actual dependency binding" in coordinator,'fail closed before any subject operation')
check(plan['first_compile_seconds']==60 and plan['max_compile_seconds']==1200 and plan['compile_threads']==1 and plan['compile_stack_kib']==262144 and plan['address_space_limit_bytes']==8589934592,'compile limits retained')
check(plan['official_timeout_per_step_seconds']==1200 and plan['official_audit_stack_kib']==65536,'official limits retained')
result={'schema':'p196-fixed-cut-chain-independent-static-metadata-checks-v1','status':'PASS','subject_commit':'f966214dc0b470e1af12199d708ec82ebdd0fa40','check_count':len(CHECKS),'remote_subject_files':59,'derivations':derivation_results,'coordinator_unchanged_helpers':10,'official_unchanged_helpers_per_stage':5,'all_checks':CHECKS,'subject_invocations':0,'AST_calls':0,'restoration_calls':0,'compiler_calls':0,'checker_calls':0,'proof_calls':0,'archive_reads':0,'original_log_reads':0,'activation_calls':0}
with (OUT/'static_checks.json').open('x') as f: json.dump(result,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in result.items() if k!='all_checks'}))
