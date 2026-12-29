#!/usr/bin/env python3
"""Owned synthetic tests of the current continuation consumer; never native work."""
import ast
import copy
import importlib.util
import json
from pathlib import Path
import socket
import subprocess
import sys
import unittest
from unittest import mock
import urllib.request

ROOT=Path(__file__).resolve().parent
def load(name, filename):
    spec=importlib.util.spec_from_file_location(name,ROOT/'after'/filename)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
C=load('continuation_consumer','package_native_evidence.py')
B=load('continuation_bootstrap','bootstrap_native.py')
E=load('continuation_exporter','export_successful_outputs.py')
P=ROOT.parent/'full-continuation'

def encoded(value):
    return (json.dumps(value,sort_keys=True,separators=(',',':'))+'\n').encode()
def pair(raw):
    return C.pair(C.identity(raw))
def log_record(name,raw):
    pin=C.identity(raw)
    return dict(path=name,finalization='completed',file_fsync_succeeded=True,
                stdout_forwarded_completely=True,bytes=pin['bytes'],stream_bytes=pin['bytes'],
                sha256=pin['sha256'],stream_sha256=pin['sha256'])
def phase(name,budget,context,root,raw):
    return dict(schema_version=1,phase=name,status='passed',argv_exact=True,returncode=0,
      runner_exit_code=0,timeout_seconds=budget,interruption_signal=None,
      evidence_finalization_errors=[],terminated_remaining_descendants=False,
      native_acceptance='not-assessed',run=context,
      source=dict(status='git-head-identity',commit=C.BASE_COMMIT,tree=C.BASE_TREE),cwd=root,
      started_at='2026-12-29T00:00:00+00:00',finished_at='2026-12-29T00:00:01+00:00',
      elapsed_seconds=1,log=log_record(name+'.log',raw))

def runtime_record():
    policy=copy.deepcopy(C.COMPILER_POLICY)
    limits=dict(wall_seconds=1200,cpu_seconds=1200,virtual_memory_kib=8388608,stack_kib=65536)
    def executable(name,pin): return dict(pin,path='/synthetic/runtime/'+name,mode='0o755')
    donor=C.FULL_PROGRESS_DONOR['runtime_key']
    runtime=dict(schema_version=1,status='tools-prepared',toolchain=C.TOOLCHAIN,
      lean_commit=C.LEAN_COMMIT,checker_commit=C.CHECKER_COMMIT,native_verification='not-run',
      main_updated=False,compiler_policy=policy,**limits)
    runtime['lean']=dict(githash=C.LEAN_COMMIT,version=donor['lean_version'],compiler_policy=policy,
      native=executable('lean',donor['lean_native']),wrapper=executable('lean-wrapper',pair(b'wrapper')),**limits)
    runtime['checker_source']=dict(commit=C.CHECKER_COMMIT,clean_before_and_after_build=True)
    runtime['checker_native']=executable('checker',donor['checker_native'])
    runtime['checker_wrapper']=executable('checker-wrapper',pair(b'checker wrapper'))
    runtime['exports']={'LEAN4CHECKER':runtime['checker_wrapper']['path'],'LEAN_NUM_THREADS':'1',
      'ELAN_TOOLCHAIN':C.TOOLCHAIN,'KERNEL_REPLAY_JOBS':'1','KERNEL_REPLAY_BATCH_SIZE':'1','KERNEL_REPLAY_CHUNK_SIZE':'1'}
    expected=dict(schema_version=2,compiler_policy=policy,toolchain=C.TOOLCHAIN,lean_commit=C.LEAN_COMMIT,
      checker_commit=C.CHECKER_COMMIT,lean_native_sha256=donor['lean_native']['sha256'],
      checker_native_sha256=donor['checker_native']['sha256'],
      verifier_sha256=C.FULL_IDENTITY_SUPPORT['tools/verify.py'],
      replay_key_contract='sha256(toolchain + olean + optional Lake trace)')
    runtime['replay_cache']=dict(action='fresh-ledger-required',previous_binding_matches=False,
      previous_binding_parse_error=None,retained_previous_binding=None,canonical_ledger_entries_rewritten=False,
      expected=expected)
    runtime['compiler_policy_transition']=dict(inherited_replay_acceptance=False)
    return runtime

def fixture(with_ledger=True, mutate_donor=None, mutate_census=None):
    config=copy.deepcopy(C.FULL_PROGRESS_DONOR)
    state=dict(counts=copy.deepcopy(config['source_counts']),toolchain=C.TOOLCHAIN,
      tracked_inventory={},native_inputs={},mathematical_inputs={},source_modules_sha256={'P196.Synthetic':'a'*64},
      tracked_fingerprint_sha256='b'*64,mathematical_fingerprint_sha256='c'*64,
      native_fingerprint_sha256='d'*64,registry_sha256='e'*64)
    old_controls=json.loads((P/'before/binding-template.json').read_text())['control_files']
    old=dict(candidate_commit=C.BASE_COMMIT,candidate_tree=C.BASE_TREE,source=state,
      runtime_contract={'compiler_policy':C.COMPILER_POLICY},native_command=['synthetic verifier; never executed'],
      cache_epoch='compiler_j1_fresh_replay_v1',control_files=old_controls)
    expected_prior_execution=copy.deepcopy(C.FULL_PROGRESS_PRIOR_EXECUTION)
    expected_prior_execution['source_state_sha256']=C.fingerprint(state)
    expected_prior_execution['fresh_official_replays_required']=C.FULL_MODULES
    old['compiler_policy_execution']=copy.deepcopy(expected_prior_execution)
    original_runtime=runtime_record()
    summary={k:v for k,v in state.items() if k not in ('tracked_inventory','native_inputs','mathematical_inputs','source_modules_sha256')}
    context=dict(GITHUB_REPOSITORY='taco-jpg/p196-algorithm',GITHUB_SHA=config['controller_commit'],
      GITHUB_RUN_ID=config['run_id'],GITHUB_RUN_ATTEMPT=str(config['attempt']),GITHUB_JOB='native',
      P196_CANDIDATE_COMMIT=C.BASE_COMMIT,P196_CANDIDATE_TREE=C.BASE_TREE)
    previous=original_runtime['replay_cache']['expected']
    previous_raw=encoded(previous)
    census={'files':{'build/Synthetic.olean':dict(bytes=1,sha256='a'*64,mode='0o644'),
      'p196-runtime-binding.json':dict(pair(previous_raw),mode='0o644')},'directories':['build']}
    ledger_raw=encoded({'synthetic_old_replay_receipt':True,'never_accepted':True})
    if with_ledger:census['files']['kernel-replay-ok.json']=dict(pair(ledger_raw),mode='0o644')
    if mutate_census:mutate_census(census)
    old_cache=dict(binding_sha256=C.identity(encoded(old))['sha256'],candidate_commit=C.BASE_COMMIT,
      candidate_tree=C.BASE_TREE,tracked_fingerprint_sha256=state['tracked_fingerprint_sha256'],
      mathematical_fingerprint_sha256=state['mathematical_fingerprint_sha256'],cache_epoch=old['cache_epoch'])
    marker=dict(schema_version=1,source=old_cache,runtime=config['runtime_key'],contents=census,
      native_acceptance='not-asserted; inspect original full report and final receipt')
    marker_raw=encoded(marker)
    config['marker']=pair(marker_raw)
    donor_before=dict(status='ready-for-full-verification',source=summary,runtime=config['runtime_key'],
      runtime_receipt=pair(encoded(original_runtime)),provider_context=context,cache_source=old_cache)
    donor=dict()
    donor['final-binding.json']=old
    donor['cache-source-check.json']={'synthetic':'retained complete old preflight'}
    donor['source-before.json']=donor_before
    donor['runtime-preparation.json']=original_runtime
    donor['canonical-verification.json']=dict(run=context,status='timed-out',returncode=-9,
      runner_exit_code=124,timeout_seconds=18480,interruption_signal=None)
    donor['cache-save-phase.json']=dict(run=context,status='passed',returncode=0,runner_exit_code=0,interruption_signal=None)
    donor['final-verification.json']=dict(status='incomplete',mode='full',source_commit=C.BASE_COMMIT,
      source_modules_sha256=old['source']['source_modules_sha256'],phases={'rules':{'status':'passed'}})
    donor['cache-save-guard.json']=dict(status='source-bound-progress-preserved',marker=config['marker'],native_acceptance='not-asserted')
    donor['job-outcomes.json']={'steps':{'cache_save':{'outcome':'success'},'canonical_gate':{'outcome':'failure'}}}
    if mutate_donor:mutate_donor(donor)
    members=[dict(path=item['original_member'],complete_body=C.identity(encoded(donor[name])),
      member_read_status='COMPLETE_SIZE_CRC_HASH_READBACK')
      for name,item in config['files'].items() if item['original_member'] is not None]
    members += [dict(path='synthetic-unused-'+str(i),complete_body=C.identity(b''),
      member_read_status='COMPLETE_SIZE_CRC_HASH_READBACK') for i in range(C.FULL_PROGRESS_DONOR_MEMBER_COUNT-len(members))]
    donor['member-inventory.json']=dict(status='COMPLETE_ORIGINAL_ZIP_AND_ALL_OBSERVED_MEMBERS_DATA_ONLY',
      regular_members=C.FULL_PROGRESS_DONOR_MEMBER_COUNT,members=members)
    donor_raw={k:encoded(v) for k,v in donor.items()}
    config['files']={name:dict(identity=C.identity(donor_raw[name]),original_member=item['original_member'])
      for name,item in config['files'].items()}
    binding=copy.deepcopy(old)
    binding['control_files']=copy.deepcopy(C.FULL_CONTROL_FILES)
    contract=json.loads((P/'package/binding-template.json').read_text())['compiler_policy_execution']
    contract.update(donor=config,source_state_sha256=C.fingerprint(state))
    binding['compiler_policy_execution']=contract
    binding_raw=encoded(binding)
    binding_pin=C.identity(binding_raw)
    actual={'donor/'+k:v for k,v in donor_raw.items()}
    actual.update({'progress-restored-cache-marker.json':marker_raw,
      'progress-restored-census.json':encoded(census),'progress-restored-p196-runtime-binding.json':previous_raw})
    if with_ledger:actual[C.FULL_OPTIONAL_ORIGINAL_ROLE]=ledger_raw
    root='/synthetic/work/repository'
    current_context=dict(context,GITHUB_SHA='f'*40,GITHUB_RUN_ID='999999')
    before=dict(provider_context=current_context,python_executable='/synthetic/python')
    before['cache_source']=dict(binding_sha256=binding_pin['sha256'],candidate_commit=C.BASE_COMMIT,
      candidate_tree=C.BASE_TREE,tracked_fingerprint_sha256=state['tracked_fingerprint_sha256'],
      mathematical_fingerprint_sha256=state['mathematical_fingerprint_sha256'],cache_epoch=binding['cache_epoch'])
    names=['cache-metadata-preflight.json','cache-metadata-request.json','cache-metadata-response.body',
      'cache-metadata-phase.json','cache-metadata-phase.log']
    endpoint='https://api.github.com/repos/taco-jpg/p196-algorithm/actions/caches?key='+config['cache_key']+'&ref='+config['ref'].replace('/','%2F')+'&per_page=100&page=1'
    entry=dict(key=config['cache_key'],ref=config['ref'])
    actual[names[2]]=encoded(dict(total_count=1,actions_caches=[entry]))
    response_pin=C.identity(actual[names[2]])
    actual[names[1]]=encoded(dict(schema='p196.same-policy-full-progress.cache-metadata-request.v1',endpoint=endpoint,
      method='GET',redirects_allowed=False,automatic_retry=False,token_retained=False))
    actual[names[0]]=encoded(dict(schema='p196.same-policy-full-progress.cache-metadata-preflight.v1',
      status='EXACT_KEY_REF_PRESENT_METADATA_ONLY',repository='taco-jpg/p196-algorithm',ref=config['ref'],key=config['cache_key'],
      endpoint=endpoint,request_initiations=1,response_complete=True,response_retained=True,http_status=200,
      native_acceptance=False,cache_restore_performed=False,error=None,response=dict(response_pin,path=names[2]),
      response_observed_identity=response_pin,total_count=1,matching_caches=[entry]))
    actual[names[4]]=b'synthetic metadata complete log\n'
    metadata_phase=phase('cache-metadata-phase',45,current_context,str(Path(root).parent),actual[names[4]])
    metadata_phase['argv']=[before['python_executable'],'-I','-B',
      str(Path(root).parent/'.migration-control/docs/audit/migrations/final-full-gate/cache_metadata_preflight.py')]
    actual[names[3]]=encoded(metadata_phase)
    metadata={k:C.identity(actual[n]) for k,n in zip(('preflight','request','response','phase','log'),names)}
    retained={'p196-final-source-cache.json':C.identity(marker_raw),'p196-runtime-binding.json':C.identity(previous_raw)}
    if with_ledger:retained['kernel-replay-ok.json']=C.identity(ledger_raw)
    digest=C.fingerprint(dict(files={k:v for k,v in census['files'].items() if k.startswith('build/')},directories=census['directories']))
    progress=dict(schema='p196.same-policy-full-progress.restored-build.v1',preserved_originals=retained,
      observed_census=C.identity(actual['progress-restored-census.json']),build_census_sha256=digest,
      restored_file_count=len(census['files']),restored_file_bytes=sum(x['bytes'] for x in census['files'].values()),
      retired_metadata=[n for n in ('kernel-replay-ok.json','p196-runtime-binding.json','p196-final-source-cache.json') if n in retained],
      build_artifacts_preserved=True,inherited_replay_acceptance=False,native_acceptance=False,
      donor=config,donor_record_pins={k:C.identity(v) for k,v in donor_raw.items()},metadata=metadata)
    auth=C.identity(b'synthetic authority; never executable')
    cache=dict(schema_version=1,action='same-policy-compilation-progress-fresh-replay-required',source=summary,
      cache_source=before['cache_source'],previous_marker=C.identity(marker_raw),compiler_policy=C.COMPILER_POLICY,
      policy_binding=binding_pin,native_verification='not-run',main_updated=False,compilation_progress=progress,
      root_policy_authorization=auth)
    actual['cache-source-check.json']=encoded(cache)
    current_runtime=runtime_record()
    current_runtime['compiler_policy_transition']=dict(status='AUTHORIZED_SAME_POLICY_BUILD_PROGRESS_RUNTIME_SETUP',
      binding=binding_pin,preflight=C.identity(actual['cache-source-check.json']),root_authorization=auth,
      compiler_policy=C.COMPILER_POLICY,restored_build_census_sha256=digest,preserved_originals=retained,
      inherited_replay_acceptance=False,native_acceptance=False)
    tests=dict(schema='p196.compiler-policy.synthetic-tests.v1',synthetic_only=True,status='passed',
      expected_count=40,actual_count=40,selected_tests=['Synthetic.test_'+str(i) for i in range(40)],
      failures=[],errors=[],skips=[],expected_failures=[],unexpected_successes=[],network_calls=0,native_invocations=0,
      production_approval=False,native_acceptance=False)
    actual['compiler-policy-tests.json']=encoded(tests)
    for n,budget in [('compiler-policy-tests-phase',45),('cache-preflight',210),('runtime-setup',540),('source-before-phase',210)]:
      actual[n+'.log']=('synthetic '+n+' complete log\n').encode()
      actual[n+'.json']=encoded(phase(n,budget,current_context,root,actual[n+'.log']))
    return dict(actual=actual,binding=binding,binding_raw=binding_raw,cache=cache,runtime=current_runtime,
      before=before,source_root=root,donor_config=config,expected_prior_execution=expected_prior_execution)

def check_fixture(f):
    with mock.patch.object(C,'FULL_PROGRESS_DONOR',f['donor_config']), \
         mock.patch.object(C,'FULL_PROGRESS_PRIOR_EXECUTION',f['expected_prior_execution']):
        C.validate_full_progress(**{k:v for k,v in f.items() if k not in ('donor_config','expected_prior_execution')})

class ContinuationConsumerTests(unittest.TestCase):
    def test_current_producer_controls_and_required_role_domain(self):
        binding=json.loads((P/'package/binding-template.json').read_text())
        roles=json.loads((P/'package/role-interface.json').read_text())['required_original_roles']
        self.assertEqual(C.FULL_CONTROL_FILES,binding['control_files'])
        self.assertEqual(C.FULL_ORIGINAL_ROLES,set(roles))
        self.assertEqual(C.FULL_ORIGINAL_ROLES,B.FULL_ORIGINAL_ROLES)
        self.assertEqual(C.FULL_ORIGINAL_ROLES,E.FULL_ORIGINAL_ROLES)
        self.assertEqual(len(roles),68)
        self.assertEqual(C.FULL_PROGRESS_DONOR,json.loads((P/'package/donor.json').read_text()))
        self.assertEqual(B.MAX_MATERIALIZATION_ROLES,161)

    def test_complete_progress_with_retained_ledger_passes_without_credit(self):
        f=fixture(True);check_fixture(f)
        self.assertFalse(f['runtime']['replay_cache']['previous_binding_matches'])

    def test_complete_progress_without_ledger_preserves_exact_absence(self):
        f=fixture(False);check_fixture(f)
        self.assertNotIn(C.FULL_OPTIONAL_ORIGINAL_ROLE,f['actual'])

    def test_optional_ledger_presence_must_equal_complete_census(self):
        for with_ledger in (False,True):
            f=fixture(with_ledger)
            if with_ledger:del f['actual'][C.FULL_OPTIONAL_ORIGINAL_ROLE]
            else:f['actual'][C.FULL_OPTIONAL_ORIGINAL_ROLE]=b'{}'
            with self.subTest(with_ledger=with_ledger),self.assertRaises(ValueError):check_fixture(f)

    def test_source_runtime_and_native_command_changes_reject(self):
        for field in ('source','runtime_contract','native_command','cache_epoch'):
            f=fixture();f['binding'][field]={'changed':True}
            with self.subTest(field=field),self.assertRaises(ValueError):check_fixture(f)

    def test_exact_policy_gate_and_unchanged_control_pins_are_mandatory(self):
        for field in ('compiler_policy_transition.py','final_full_gate.py','prepare_runtime.py'):
            f=fixture();f['binding']['control_files'][field]={'bytes':1,'sha256':'a'*64}
            with self.subTest(field=field),self.assertRaises(ValueError):check_fixture(f)

    def test_failed_donor_cannot_be_relabelled_as_success_or_replay(self):
        mutations=[lambda d:d['canonical-verification.json'].update(returncode=0),
          lambda d:d['final-verification.json'].update(status='passed'),
          lambda d:d['final-verification.json']['phases'].update(kernel_replay={'status':'passed'}),
          lambda d:d['cache-save-guard.json'].update(native_acceptance=True),
          lambda d:d['final-binding.json']['compiler_policy_execution'].update(mode='fresh-project-cache'),
          lambda d:d['final-binding.json']['compiler_policy_execution'].update(inherited_replay_acceptance=True),
          lambda d:d['final-binding.json']['compiler_policy_execution'].update(source_state_sha256='0'*64),
          lambda d:d['final-binding.json']['compiler_policy_execution']['donor'].update(controller_commit='0'*40),
          lambda d:d['final-binding.json']['compiler_policy_execution'].update(unbound_extra=True)]
        for i,mutation in enumerate(mutations):
            f=fixture(mutate_donor=mutation)
            with self.subTest(mutation=i),self.assertRaises(ValueError):check_fixture(f)

    def test_original_member_body_hashes_cannot_be_replaced(self):
        f=fixture();f['actual']['donor/final-verification.json']+=b' '
        with self.assertRaises(ValueError):check_fixture(f)
        for mode in ('regular-count','missing-member','duplicate-member'):
            f=fixture()
            inv=json.loads(f['actual']['donor/member-inventory.json'])
            if mode=='regular-count':inv['regular_members']-=1
            elif mode=='missing-member':inv['members'].pop();inv['regular_members']-=1
            else:inv['members'][-1]=copy.deepcopy(inv['members'][0])
            body=encoded(inv)
            f['actual']['donor/member-inventory.json']=body
            f['donor_config']['files']['member-inventory.json']['identity']=C.identity(body)
            with self.subTest(mode=mode),self.assertRaises(ValueError):check_fixture(f)

    def test_exact_marker_and_complete_census_bytes_are_mandatory(self):
        for role in ('progress-restored-cache-marker.json','progress-restored-census.json','progress-restored-p196-runtime-binding.json'):
            f=fixture();f['actual'][role]+=b' '
            with self.subTest(role=role),self.assertRaises(ValueError):check_fixture(f)

    def test_bad_census_paths_modes_and_bounds_fail_with_correct_marker_hash(self):
        mutations=[lambda c:c['files'].update({'../escape':dict(bytes=0,sha256='a'*64,mode='0o644')}),
          lambda c:c['files']['build/Synthetic.olean'].update(mode='100644'),
          lambda c:c['files']['build/Synthetic.olean'].update(bytes=2*1024**3+1),
          lambda c:c['directories'].append('outside')]
        for i,mutation in enumerate(mutations):
            f=fixture(mutate_census=mutation)
            with self.subTest(mutation=i),self.assertRaises(ValueError):check_fixture(f)

    def test_no_inherited_replay_flags_or_ledger_fields_are_accepted(self):
        bad={'previous_binding_matches':True,'previous_binding_parse_error':'error',
          'retained_previous_binding':{},'canonical_ledger_entries_rewritten':True,
          'ledger_before':{},'retained_ledger':{}}
        for key,value in bad.items():
            f=fixture();f['runtime']['replay_cache'][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError):check_fixture(f)

    def test_all_40_policy_cases_are_required_on_progress_path(self):
        for field,value in [('expected_count',39),('actual_count',39),('selected_tests',['duplicate']*40)]:
            f=fixture();v=json.loads(f['actual']['compiler-policy-tests.json']);v[field]=value
            f['actual']['compiler-policy-tests.json']=encoded(v)
            with self.subTest(field=field),self.assertRaises(ValueError):check_fixture(f)

    def test_any_policy_failure_skip_or_native_claim_rejects(self):
        cases={k:['bad'] for k in ('failures','errors','skips','expected_failures','unexpected_successes')}
        cases.update(network_calls=1,native_invocations=1,production_approval=True,native_acceptance=True)
        for field,value in cases.items():
            f=fixture();v=json.loads(f['actual']['compiler-policy-tests.json']);v[field]=value
            f['actual']['compiler-policy-tests.json']=encoded(v)
            with self.subTest(field=field),self.assertRaises(ValueError):check_fixture(f)

    def test_test_phase_log_provider_and_timeout_must_match(self):
        for field,value in [('returncode',1),('timeout_seconds',46),('run',{}),('argv_exact',False)]:
            f=fixture();v=json.loads(f['actual']['compiler-policy-tests-phase.json']);v[field]=value
            f['actual']['compiler-policy-tests-phase.json']=encoded(v)
            with self.subTest(field=field),self.assertRaises(ValueError):check_fixture(f)
        f=fixture();f['actual']['compiler-policy-tests-phase.log']+=b'changed'
        with self.assertRaises(ValueError):check_fixture(f)

    def test_setup_phases_remain_bound_to_exact_source_and_zero_exit(self):
        for role in ('cache-preflight.json','runtime-setup.json','source-before-phase.json'):
            f=fixture();v=json.loads(f['actual'][role]);v['returncode']=1;f['actual'][role]=encoded(v)
            with self.subTest(role=role),self.assertRaises(ValueError):check_fixture(f)

    def test_metadata_request_stays_single_exact_key_and_ref(self):
        for field,value in [('key','wrong'),('ref','refs/heads/wrong'),('request_initiations',2),('cache_restore_performed',True)]:
            f=fixture();v=json.loads(f['actual']['cache-metadata-preflight.json']);v[field]=value
            f['actual']['cache-metadata-preflight.json']=encoded(v)
            with self.subTest(field=field),self.assertRaises(ValueError):check_fixture(f)

    def test_copied_40_case_tail_is_literal_and_current_dispatch_reaches_it(self):
        old=(ROOT/'before/package_native_evidence.py').read_text()
        current=(ROOT/'after/package_native_evidence.py').read_text()
        def function(text,name):return ast.get_source_segment(text,next(n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef) and n.name==name))
        tail=function(old,'validate_full_fresh').split('    tests = parse(actual["compiler-policy-tests.json"])',1)[1]
        copied=function(current,'validate_full_current_policy_tests').split('    tests = parse(actual["compiler-policy-tests.json"])',1)[1]
        self.assertEqual(tail,copied)
        self.assertEqual(function(old,'validate_full_fresh'),function(current,'validate_full_fresh'))
        self.assertIn('validate_full_progress(actual, binding, binding_raw, cache, runtime, before, source_root)',function(current,'validate_full_input'))
        self.assertNotIn('validate_full_fresh(',function(current,'validate_full_input'))

    def test_bootstrap_actual_progress_predicate_positive_and_negative(self):
        self.check_outer_predicate(B,'bootstrap_native.py','admitted_inputs')

    def test_export_actual_progress_predicate_positive_and_negative(self):
        self.check_outer_predicate(E,'export_successful_outputs.py','validate_evidence')

    def check_outer_predicate(self,module,filename,function_name):
        text=(ROOT/'after'/filename).read_text();tree=ast.parse(text)
        fn=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name==function_name)
        calls=[n for n in ast.walk(fn) if isinstance(n,ast.Call) and len(n.args)>=2
          and isinstance(n.args[-1],ast.Constant) and isinstance(n.args[-1].value,str)
          and ('build-only progress with fresh replay' in n.args[-1].value or 'authenticated build progress with fresh replay' in n.args[-1].value)]
        self.assertEqual(len(calls),1)
        expression=compile(ast.Expression(calls[0].args[0]),filename,'eval')
        for mutation in (None,'mode','donor','marker','ledger','runtime','credit'):
            f=fixture();full={'source_binding':C.identity(f['binding_raw']),'original_evidence':f['actual']}
            if mutation=='mode':f['binding']['compiler_policy_execution']['mode']='fresh-project-cache'
            if mutation=='donor':f['binding']['compiler_policy_execution']['donor']={}
            if mutation=='marker':f['cache']['previous_marker']['bytes']+=1
            if mutation=='ledger':f['actual'].pop(C.FULL_OPTIONAL_ORIGINAL_ROLE)
            if mutation=='runtime':f['runtime']['compiler_policy_transition']['status']='AUTHORIZED_FRESH_COMPILER_POLICY_RUNTIME_SETUP'
            if mutation=='credit':f['runtime']['replay_cache']['previous_binding_matches']=True
            ns=dict(vars(module),FULL_PROGRESS_DONOR=f['donor_config'],T=C,full=full,
              original_binding=f['binding'],preflight=f['cache'],runtime=f['runtime'])
            self.assertEqual(bool(eval(expression,ns)),mutation is None,mutation)

def main():
    def forbidden(*a,**k):raise AssertionError('Process/network execution is forbidden in synthetic fixtures')
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(ContinuationConsumerTests)
    names=[t.id() for t in suite]
    with mock.patch.object(subprocess,'Popen',side_effect=forbidden),\
         mock.patch.object(socket,'socket',side_effect=forbidden),\
         mock.patch.object(urllib.request,'urlopen',side_effect=forbidden):
        result=unittest.TextTestRunner(verbosity=2).run(suite)
    receipt=dict(schema='p196.native-continuation-consumer.synthetic-tests.v1',synthetic_only=True,
      expected_count=19,actual_count=result.testsRun,selected_tests=names,
      failures=[t.id() for t,_ in result.failures],errors=[t.id() for t,_ in result.errors],
      skips=[t.id() for t,_ in result.skipped],expected_failures=[t.id() for t,_ in result.expectedFailures],
      unexpected_successes=[t.id() for t in result.unexpectedSuccesses],network_calls=0,native_invocations=0,
      production_approval=False,native_acceptance=False,status='passed' if result.wasSuccessful() and result.testsRun==19 else 'failed')
    print(json.dumps(receipt,sort_keys=True))
    return 0 if receipt['status']=='passed' else 1
if __name__=='__main__':sys.exit(main())
