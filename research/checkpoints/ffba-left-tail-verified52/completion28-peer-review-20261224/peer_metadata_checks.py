#!/usr/bin/env python3
"""Independent Completion28 metadata tests; no intake or proof execution."""
from pathlib import Path
import ast,copy,hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
E=Path('/tmp/p196_completion28_peer_review_cf685837')
C=E/'checkout'
P=C/'research/checkpoints/ffba-left-tail-verified52'
D=P/'completion28-hosted-20261224'
S=P/'completion28-source-20261224'
I=P/'accepted417-intake-controls-20261224'
sha=lambda b:hashlib.sha256(b).hexdigest()
attempts=[]
def audit(event,args):
    if event in {'subprocess.Popen','os.system','os.posix_spawn','os.exec','socket.connect','socket.bind','socket.getaddrinfo'}:
        attempts.append({'event':event,'detail':str(args)[:250]})
        raise RuntimeError('Forbidden process or network action')
    if event=='open' and args and isinstance(args[0],(str,bytes)) and str(args[0]).endswith(('.olean','.ilean','.o','.a','.so','.zip','.gz')):
        attempts.append({'event':'object_or_archive_read','path':str(args[0])})
        raise RuntimeError('Forbidden object or archive read')
sys.addaudithook(audit)
stage=json.loads((E/'stage_result.json').read_text())
def snapshot():
    got=[]
    for row in stage['files']:
        raw=(C/row['path']).read_bytes()
        assert sha(raw)==row['sha256'] and len(raw)==row['utf8_bytes'],row['path']
        got.append({'path':row['path'],'sha256':sha(raw),'bytes':len(raw)})
    return got
before=snapshot()
runner=(D/'completion28_runner.py').read_text()
baseline=(D/'baseline_completion13_runner.py').read_text()
old_nodes={n.name:n for n in ast.parse(baseline).body if isinstance(n,ast.FunctionDef)}
new_nodes={n.name:n for n in ast.parse(runner).body if isinstance(n,ast.FunctionDef)}
assert set(old_nodes)==set(new_nodes)
functions={}
for name in ['gate_targets','read_plan','main']:
    a=ast.dump(old_nodes[name],include_attributes=False)
    b=ast.dump(new_nodes[name],include_attributes=False)
    oldtext=ast.get_source_segment(baseline,old_nodes[name])
    newtext=ast.get_source_segment(runner,new_nodes[name])
    assert a==b and oldtext==newtext,name
    functions[name]={'ast_identical':True,'source_text_identical':True,'ast_sha256':sha(b.encode()),'source_text_sha256':sha(newtext.encode())}
spec=importlib.util.spec_from_file_location('completion28_peer_metadata',D/'completion28_runner.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
def forbidden(name):
    def f(*args,**kwargs):
        attempts.append({'event':'forbidden_api','name':name})
        raise RuntimeError('Forbidden metadata review API: '+name)
    return f
for obj,names in [(m,['prepare','read_plan','gate_targets','main']),
    (m.intake_adapter,['prepare','read_intake','accepted_rows','intake_fields']),
    (m.helpers,['prepare','read_plan','gate_targets','main']),
    (m.original,['prepare','read_plan','gate_targets','main'])]:
    for name in names:
        if hasattr(obj,name):setattr(obj,name,forbidden(name))
manifest=json.loads((S/'manifest.json').read_text())
registry=json.loads((S/'registry.json').read_text())
accepted=json.loads((I/'accepted417_core.json').read_text())['pairs']
reviews=m.reviews()
targets=m.target_rows(manifest,registry,accepted)
assert len(targets)==23 and sum(len(x['endpoints']) for x in targets)==45
assert len(accepted)==417 and {x['module'] for x in accepted}.isdisjoint(x['module'] for x in targets)
assert len(manifest['accepted_direct_dependencies'])==15
newnames={r['module'] for r in targets}
dependency_entries=[r['module'] for r in targets if not any(d in newnames for d in r['imports'])]
used_new_modules={d for r in targets for d in r['imports'] if d in newnames}
registry_roots=[r['module'] for r in targets if r['module'] not in used_new_modules]
assert len(registry_roots)==4,registry_roots
statements=json.loads((S/manifest['endpoint_statements_path']).read_text())
assert statements['endpoint_count']==45 and len(statements['endpoints'])==45
declared=[]
by_module={r['module']:r for r in targets}
for e in statements['endpoints']:
    r=by_module[e['module']]
    source=(S/r['source_path']).read_text()
    assert e['source_sha256']==r['source_sha256'] and e['endpoint'] in r['endpoints']
    assert sha(e['verbatim_header'].encode())==e['header_sha256']
    assert source.count(e['verbatim_header'])==1,e['endpoint']
    declared.append((e['endpoint'],e['module'],e['header_sha256']))
assert [(x[0],x[1]) for x in declared]==[(e,r['module']) for r in targets for e in r['endpoints']]
binding=json.loads((D/'source_tree_binding.json').read_text())
actual={r['path']:r for r in stage['files']}
for row in binding['actual_tree_file_readbacks']:
    got=actual[row['path']]
    assert row['git_blob_sha']==got['git_blob_sha'] and row['source_sha256']==got['sha256']
    assert row['utf8_bytes']==got['utf8_bytes']
candidate=json.loads((E/'actual_controller_commit.json').read_text())
source_commit=json.loads((E/'actual_source_commit.json').read_text())
intake_commit=json.loads((E/'actual_intake_commit.json').read_text())
assert candidate['sha']=='cf6858376addc248dd8d5545b890ed8effb82a71'
assert candidate['tree']['sha']=='a34997df55a70a798c0585922aca24553cd2b922'
assert [x['sha'] for x in candidate['parents']]==['595db9639fe44cd151e6904efcdc3bb32bf312dc']
assert source_commit['tree']['sha']==m.SOURCE_TREE
assert [x['sha'] for x in source_commit['parents']]==binding['parents']
assert intake_commit['tree']['sha']==binding['base_tree']
artifact=json.loads((E/'actual_original_artifact.json').read_text())
run=json.loads((E/'actual_original_run.json').read_text())
job=json.loads((E/'actual_original_job.json').read_text())
assert artifact['id']==17825720970 and artifact['size_in_bytes']==302139741
assert artifact['digest']=='sha256:23eb5cb6243161729e3d0948132e9657baa770ecaf88a3bf86c30c589acdd3c4'
assert artifact['workflow_run']['id']==51725989712
assert run['id']==51725989712 and run['head_sha']=='3fb694b56e9be4da66997ac0101216a537a6b74a'
assert run['run_attempt']==1 and run['event']=='push' and run['conclusion']=='failure'
assert job['id']==159903643805 and job['run_id']==51725989712 and job['conclusion']=='failure'
plan=m.plan_binding(Path('/tmp/completion28-peer-plan-only-not-created'))
assert plan['accepted_to_restore']==[] and plan['accepted_source_compilations']==plan['accepted_object_replays']==0
assert plan['limits']=={'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200}
assert not Path(plan['work']).exists()
positive={'candidate_commit':candidate['sha'],'candidate_tree':candidate['tree']['sha'],
 'source_commit':source_commit['sha'],'source_tree':source_commit['tree']['sha'],
 'intake_commit':intake_commit['sha'],'intake_tree':intake_commit['tree']['sha'],
 'actual_tree_files':737,'execution_pins':726,'source_files':122,'intake_files':595,
 'published_controller_files':19,'unchanged_downloader_files':1,
 'new_modules':23,'endpoint_headers_matched':45,'accepted_pairs':417,
 'accepted_direct_tuples':15,'registry_roots':registry_roots,'dependency_entries':dependency_entries,
 'accepted_new_disjoint':True,'full_scope_and_acceptance_context_equal':True,
 'full_target_rows_and_provenance_equal':True,'baseline_functions':functions,
 'single_original_artifact':17825720970,'original_run':51725989712,'original_job':159903643805,
 'raw_original_run_and_job_conclusions':'failure; individual accepted passes retained',
 'plan_only_not_created':plan}
(E/'independent_positive_checks.json').write_text(json.dumps(positive,indent=2,sort_keys=True)+'\n')
def replace(obj,path,value):
    q=obj
    for key in path[:-1]:q=q[key]
    q[path[-1]]=value
fixtures=[]
def reject(label,kind,mutation,call,expected=None):
    try:call()
    except ValueError as exc:
        error=str(exc)
        if expected is not None:assert error==expected,(label,error,expected)
        fixtures.append({'name':label,'kind':kind,'mutation':mutation,
                         'status':'REJECTED','exception':'ValueError','message':error})
    else:raise AssertionError('Negative fixture unexpectedly accepted: '+label)
def target_case(label,which,path,value,expected):
    data={'manifest':copy.deepcopy(manifest),'registry':copy.deepcopy(registry),'accepted':copy.deepcopy(accepted)}
    replace(data[which],path,value)
    reject(label,'in_memory_target_boundary',{'input':which,'path':path,'replacement':value},
        lambda:m.target_rows(data['manifest'],data['registry'],data['accepted']),expected)
for label,path,value in [
 ('schema',['schema'],'p196-source-only-completion27-v1'),
 ('target_count',['new_module_count'],24),
 ('total_count',['total_module_count'],441),
 ('accepted_count',['accepted_count'],418),
 ('endpoint_count',['endpoint_audit_count'],46),
 ('claim_current_acceptance',['status'],'PASSED')]:
    target_case(label,'manifest',path,value,'Cohort scope differs')
for label,path,value in [
 ('original_gate_digest',['accepted_context','completion27','original_gate_sha256'],'0'*64),
 ('original_artifact_id',['accepted_context','completion27','original_artifact'],17825720971),
 ('whole_original_gate_claim',['accepted_context','completion27','whole_original_gate_passed'],True),
 ('current_compilation_claim',['accepted_context','compiler_calls'],1)]:
    target_case(label,'manifest',path,value,'Original acceptance lineage differs')
for label,path,value in [
 ('select_old_pass',['scope','accepted23_selected'],1),
 ('weaken_same_family',['scope','same_original_returning_family'],False),
 ('drop_word_only_boundary',['scope','word_only_lemmas_do_not_assert_physical_return_existence'],False),
 ('include_outside_cohort',['scope','newer_phase23_correlated_heads_pair_excluded'],False)]:
    target_case(label,'manifest',path,value,'Mathematical boundary differs')
target_case('duplicate_accepted_tuple','accepted',[416],accepted[0],'Accepted count differs')
direct_name=manifest['accepted_direct_dependencies'][0]['module']
di=next(i for i,r in enumerate(accepted) if r['module']==direct_name)
for field,value in [('source_sha256','0'*64),('object_sha256','0'*64),('imports',[])]:
    target_case('accepted_direct_'+field,'accepted',[di,field],value,'Accepted dependency tuple differs')
target_case('direct_boundary_mutation','manifest',['accepted_direct_dependencies',0,'object_sha256'],'0'*64,'Reviewed direct boundary differs')
target_case('accepted_module_reselected','manifest',['targets',0,'module'],accepted[0]['module'],'New target path/name differs')
target_case('source_path_escape','manifest',['targets',0,'source_path'],'../source.lean','New target path/name differs')
target_case('target_path_mismatch','manifest',['targets',0,'target_source_path'],'P196/Other.lean','New target path/name differs')
target_case('dependency_not_available','manifest',['targets',0,'imports'],['P196.Nonexistent'],'New source dependency order differs')
target_case('later_dependency_before_acceptance','manifest',['targets',0,'imports'],[targets[-1]['module']],'New source dependency order differs')
target_case('invalid_endpoint','manifest',['targets',0,'endpoints'],['bad endpoint'],'Invalid registered endpoint')
for field,value in [('source_sha256','0'*64),('source_utf8_bytes',6468)]:
    target_case('source_'+field,'manifest',['targets',0,field],value,'Reviewed sources or full frozen provenance differ')
target_case('provenance_changed','manifest',['targets',0,'provenance','scope'],'new_unreviewed_source','Reviewed sources or full frozen provenance differ')
target_case('extra_registry_group','registry',['Unexpected'],{},'Unexpected registry group')
target_case('registry_module_removed','registry',['Completion28','modules'],registry['Completion28']['modules'][:-1],'Exact45 registry differs')
target_case('registry_endpoint_removed','registry',['Completion28','endpoints'],registry['Completion28']['endpoints'][:-1],'Exact45 registry differs')
ep=registry['Completion28']['endpoints'][0]
target_case('registry_endpoint_wrong_owner','registry',['Completion28','endpoint_modules',ep],targets[-1]['module'],'Exact45 registry differs')
docs={name:json.loads((D/name).read_text()) for name in ['source_interface_review.json','intake_independent_review.json','source_tree_binding.json']}
real_pinned=m.pinned
def review_case(label,filename,path,value,expected):
    changed=copy.deepcopy(docs[filename]);replace(changed,path,value)
    payload=json.dumps(changed,sort_keys=True).encode()
    def fixture_pinned(p,pin):
        if Path(p)==D/filename:return payload
        return real_pinned(p,pin)
    m.pinned=fixture_pinned
    try:
        reject(label,'semantic_review_predicate_fixture',
            {'input':filename,'path':path,'replacement':value,
             'fixture_only_pin_bypass':'This synthetic JSON is injected after the pin boundary solely to test the production semantic predicate; frozen bytes and production pin logic are unchanged.'},
            m.reviews,expected)
    finally:m.pinned=real_pinned
for label,path,value in [
 ('review_scope_mismatch',['scope','same_original_returning_family'],False),
 ('review_acceptance_context',['accepted_context','completion27','whole_original_gate_passed'],True),
 ('review_source_count',['source_bindings'],docs['source_interface_review.json']['source_bindings'][:-1]),
 ('review_endpoint_count',['source_bindings',0,'endpoints'],[])]:
    review_case(label,'source_interface_review.json',path,value,'Source review differs')
for label,path,value in [
 ('intake_review_adapter',['pins','intake_adapter_sha256'],'0'*64),
 ('intake_review_original_gate',['original_evidence','gate_sha256'],'0'*64),
 ('intake_review_config',['pins','config_sha256'],'0'*64)]:
    review_case(label,'intake_independent_review.json',path,value,'Reuse review differs')
for label,path,value in [
 ('source_binding_commit',['source_commit'],'0'*40),
 ('source_binding_tree',['actual_tree'],'0'*40),
 ('source_binding_parent',['parents'],['0'*40]),
 ('source_binding_exact_flag',['actual_tree_file_readbacks',0,'exact'],False),
 ('source_binding_proof_claim',['compiler_calls'],1),
 ('source_binding_pending_status',['all_selected_proof_checks'],'PASSED'),
 ('source_binding_ref_claim',['branch_or_ref_updated'],True)]:
    review_case(label,'source_tree_binding.json',path,value,'Immutable source tree binding differs')
reject('actual_digest_pin_rejects','production_pin_function',
 {'path':str(D/'source_interface_review.json'),'expected_sha256':'0'*64},
 lambda:real_pinned(D/'source_interface_review.json','0'*64))
assert len(fixtures)==47,len(fixtures)
assert not attempts,attempts
after=snapshot()
assert before==after
result={'schema':'completion28-peer-negative-fixtures/v1','status':'PASS_ALL47_REJECTED',
 'execution_context':'LOCAL_NATIVE_METADATA_ONLY','fixture_count':len(fixtures),'fixtures':fixtures,
 'positive_target_rows':23,'positive_endpoint_headers':45,'accepted_pairs':417,
 'reviewed_files_unchanged':len(after),'no_fixture_written_to_frozen_inputs':True,
 'negative_tests_are_metadata_only':True,'forbidden_attempts':attempts,
 'prepare_calls':0,'read_intake_calls':0,'accepted_rows_calls':0,
 'compiler_calls':0,'checker_calls':0,'numeric_queries':0,
 'object_bytes_read':0,'artifact_downloads':0,'ref_mutations':0,'p196_decided':False}
(E/'negative_fixture_results.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
(E/'postflight_files.json').write_text(json.dumps(after,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='fixtures'},indent=2))


