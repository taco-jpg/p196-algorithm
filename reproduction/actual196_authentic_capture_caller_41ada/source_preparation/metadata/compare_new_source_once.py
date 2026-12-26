"""One new source-literal/data comparison; no subject parsing or execution."""
import hashlib
import json
from pathlib import Path
import re

BASE = Path('/workspace/scratch/41adaf5a294f/authentic_caller_offline')
RESULT = BASE / 'validation/new_source_data_comparisons_0001.json'

def pin(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def main():
    if RESULT.exists():
        raise SystemExit('Completed comparison exists; do not replay.')
    raw = (BASE/'existing_runtime_caller_gate.py').read_bytes()
    text = raw.decode('utf-8')
    contract = json.loads((BASE/'caller_contract.json').read_bytes())
    prior = json.loads((BASE/'source_inputs/consumer_contract.json').read_bytes())
    inputs = json.loads((BASE/'validation/input_custody_comparisons_0001.json').read_bytes())
    review = json.loads((BASE/'independent_source_review/manual_source_review_0001.json').read_bytes())
    rows = []
    def check(label, actual, expected=True):
        rows.append({'label':label,'actual':actual,'expected':expected,'pass':actual==expected})
    def has(label, literal):
        check(label, literal in text)
    def precedes(label, left, right):
        a,b=text.find(left),text.find(right)
        check(label,a>=0 and b>=0 and a<b)

    check('input_custody_adopted_without_replay',inputs['status'],'PASS')
    check('input_custody_prior_count',inputs['comparison_count'],99)
    check('P196',contract['P196'],'UNRESOLVED')
    check('source_only',contract['source_only'])
    check('execution_authorized',contract['execution_authorized'],False)
    check('activation_owner',contract['activation_owner'],'Root')
    actual_block=text.split('CURRENT_ACTUAL = {',1)[1].split('\n}',1)[0]
    names=re.findall(r'"([a-z_]+)": None',actual_block)
    check('source_and_contract_actual_field_names',sorted(names),sorted(contract['actual']))
    for name,value in contract['actual'].items():
        check('actual_null.'+name,value,None)
    for literal in ('SOURCE_ONLY = True','_ROOT_BOUND_RELEASE = None',
                    '_ROOT_BOUND_RELEASE_SHA256 = None','_ROOT_BOUND_CONTROLLER = None'):
        has('null_authority.'+literal.split(' = ')[0],literal)
    public=text.split('def capture_existing_once(',1)[1]
    check('entry_guard_before_frame_access',
          0<=public.find('_need(SOURCE_ONLY is False')<public.find('sys._getframe(1)'))
    check('no_command_line_entry','if __name__ ==' not in text)
    check('stdlib_imports',[line[7:] for line in text.splitlines() if line.startswith('import ')],
          ['builtins','hashlib','json','marshal','os','platform','stat','sys','threading','time','types'])
    for literal in ('importlib','subprocess.','multiprocessing.','os.fork(','os.exec',
                    'eval(','exec(','compile(','ast.','Learner(','Solver(','IDPool(',
                    '.solve(','setattr(','os.unlink(','os.remove(','shutil.rmtree(','.clear(',
                    'uuid.','random.','secrets.'):
        check('absent_operation_literal.'+literal,literal not in text)
    check('native_object_assignment_absent',
          re.search(r'(?:learner|pool|solver)\.[A-Za-z_]+\s*=(?!=)',text) is None)
    check('one_adapter_call_site',text.count('result = capture_function(learner, encoder_module, method, request,'),1)
    check('no_direct_native_target_call','functions[method](learner, request)' not in text)
    for key,oldkey in (('pass_through_positional','positional'),('pass_through_keywords','keyword_only'),('method_scope','method_scope')):
        check('adapter_interface.'+key,contract['future_api'][key],prior['api'][oldkey])
    check('existing_reference_names',contract['future_api']['same_existing_reference_names'],
          prior['authentication']['object_identity_names'])
    for literal in ('encoder_source=encoder_source','reviewed_binding=binding','limits=limits',
                    'approval=approval','approval_sha256=metadata["approval_sha256"]'):
        has('adapter_argument.'+literal,literal)
    for kind,key in (('adapter','capture_native_call.py'),('encoder','reference/ice_sat.py.txt')):
        inherited=next(row['observed_pin'] for row in inputs['records'] if row['key']==key)
        check('contract_exact_inherited_pin.'+kind,contract['adopted_exact_inputs'][kind],inherited)
        for field,value in inherited.items():
            has('source_exact_inherited_pin.'+kind+'.'+field,
                '"'+field+'": '+(str(value) if type(value) is int else '"'+value+'"'))
    for literal in ('type(learner) is cls','bound.__self__ is learner','bound.__func__ is function',
                    '"unchanged_original_learner_function"','"original_pool_or_solver_function"',
                    'after_functions[name] is value','after_refs[name] is value','after_adapter[name] is value'):
        has('identity_binding.'+literal,literal)
    check('published_review_body_missing',contract['adopted_exact_inputs']['root_adapter_review_exact_published_raw_available'],False)
    check('published_review_body_not_reconstructed',contract['adopted_exact_inputs']['root_adapter_review_raw_reconstructed'],False)
    has('published_raw_review_still_required','_read_pinned_source(sources["adapter_review"], ADAPTER_REVIEW_PIN)')
    check('published_raw_review_not_an_input','independent_source_review.json' not in [r['key'] for r in inputs['records']])
    for field in prior['limits']['fields']:
        has('inherited_capture_limit_field.'+field,'"'+field+'"')
    for literal in ('root_release = _ROOT_BOUND_RELEASE','release_sha256 = _ROOT_BOUND_RELEASE_SHA256',
                    'root_controller = _ROOT_BOUND_CONTROLLER',
                    'controls["hold_existing_runtime"](_plain(metadata))',
                    'controls["finish_without_reuse"](lease_id, _plain(outcome))',
                    'receipt["root_release_sha256"] == release_sha256','"retained_root_authority_changed"'):
        has('F01_correction.'+literal,literal)
    check('expected_digest_global_only_declared_and_captured',len(re.findall(r'\b_ROOT_BOUND_RELEASE_SHA256\b',text)),2)
    check('five_retained_authority_boundary_rechecks',text.count('_retained_authority(metadata, release_sha256, metadata_cap)')-1,5)
    check('original_findings_preserved',[r['id'] for r in review['findings']],['F01','F02'])
    for field in ('wall_time_ns','cpu_time_ns','address_space_bytes','resident_memory_bytes'):
        has('required_process_cap.'+field,'"'+field+'"')
    for literal in ('"hard_controls_active_before_gate_entry"','"hard_wall_deadline_outside_python"',
                    '"all_native_code_contained"','"no_existing_or_new_foreign_threads"',
                    '"single_use_invocation_claim_durable"','"durable_ledger_non_deletion"',
                    '"parent_retains_kill_or_disconnect_outcome"','"effective_cap_exceeds_approval"',
                    '"deadline_extension_forbidden"','"final_deadline_extension_forbidden"'):
        has('required_external_control.'+literal,literal)
    check('process_policy_unbound',contract['process_requirements']['actual_policy'],None)
    check('process_mechanism_unbound',contract['process_requirements']['actual_enforcement_mechanism'],None)
    check('controller_implementation_missing',contract['control_interface']['implementation'],None)
    check('process_enforcement_not_claimed',contract['process_requirements']['current_enforcement_proved'],False)
    has('atomic_reservation','os.mkdir(self.invocation_id, 0o700, dir_fd=parent_fd)')
    has('exclusive_raw_creation','os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC | os.O_NOFOLLOW')
    has('parent_fsync','os.fsync(self.parent_fd)')
    has('consumed_no_retry','"CONSUMED_BEFORE_ADAPTER_CALL_NO_RETRY"')
    precedes('reservation_before_call','custody.seal_reservation(metadata, pre, release_sha256)','result = capture_function(')
    precedes('precall_controls_before_call','custody.document("before_call_controls.json"','result = capture_function(')
    precedes('raw_capture_before_post_binding','custody.put("capture.json"','after_functions, after_refs =')
    precedes('raw_pool_before_post_binding','custody.put("pool.json"','after_functions, after_refs =')
    precedes('finish_receipt_before_candidate','custody.document("finish_receipt.json"','custody.document("completion.json"')
    files=contract['reservation_and_custody']['files']
    check('fixed_file_slots',len(files),13)
    check('unique_file_names',len(set(files)),13)
    for name in files:
        has('bounded_custody_file.'+name,'"'+name+'"')
    has('file_headroom','custody["max_output_files"] >= 13')
    has('byte_headroom','11 * custody["max_metadata_bytes"]')
    has('exact_raw_capture_transport','custody.put("capture.json", result["capture_bytes"], limits["max_capture_bytes"])')
    has('exact_raw_pool_transport','custody.put("pool.json", result["pool_bytes"], limits["max_pool_bytes"])')
    check('no_capture_JSON_parse','json.loads(' not in text)
    has('same_native_exception_after_custody_error','raise native_exception from gate_error')
    has('same_native_exception_after_cleanup_error','raise native_exception from cleanup_exception')
    has('finish_no_retry','if not finish_attempted:')
    has('no_fabricated_native_call_occurrence','"native_call_occurrence": "UNKNOWN" if adapter_call_attempted else "NOT_STARTED"')
    has('no_capture_reconstruction','"capture_must_not_be_reconstructed": True')
    check('marker_and_return_downstream_ineligible',text.count('"eligible_for_later_lean_check": False'),2)
    has('parent_return_null','"caller_return_observed_by_parent": None')
    has('parent_outcome_null','"parent_terminal_outcome": None')
    has('parent_reconciliation_required','"LOCAL_BYTES_RETAINED_PARENT_RECONCILIATION_REQUIRED"')
    check('contract_marker_non_authorizing',contract['reservation_and_custody']['local_completion_marker_is_non_authorizing'])
    check('contract_downstream_ineligible',contract['reservation_and_custody']['local_marker_and_return_downstream_eligibility'],False)
    check('nine_missing_requirements',len(contract['missing_requirements']),9)
    for row in contract['missing_requirements']:
        check('missing_requirement_not_authorization.'+row['id'],row['authorizes_execution'],False)
    for key in ('new_mathematics','new_Lean_theorems'):
        check('semantic_boundary.'+key,contract['semantic_boundaries'][key],0)
    for key in ('current_Lean_execution','actual_python_execution_authenticity_certified','whole_native_CNF_equivalence','P196_resolution'):
        check('semantic_boundary.'+key,contract['semantic_boundaries'][key],False)
    failed=[row for row in rows if not row['pass']]
    report={
        'schema':'p196.authentic_caller.new_source_data_comparisons.v1',
        'status':'PASS_INERT_SOURCE_DATA_ONLY' if not failed else 'FINDINGS_RETAINED_NO_REPLAY',
        'source_pin':pin(raw),'contract_pin':pin((BASE/'caller_contract.json').read_bytes()),
        'invocations':1,'checks':len(rows),'passes':len(rows)-len(failed),'failures':len(failed),'comparisons':rows,
        'scope':'Literal/source/data correspondence only; not syntax, runtime behavior, ownership, enforcement, capture acceptance or proof.',
        'missing_requirements_remain':[r['id'] for r in contract['missing_requirements']],
        'accepted_validator_replays':0,'input_custody_validator_replays':0,'subject_source_parses':0,
        'subject_imports':0,'subject_calls':0,'runtime_probes':0,'provider_calls':0,'original_intakes':0,
        'solver_calls':0,'compiler_calls':0,'proof_calls':0,'actual_capture':None,'actual_checker_result':None,
        'actual_lean_certificate':None,'activation':None,'P196':'UNRESOLVED','execution_authorized':False}
    with RESULT.open('x') as out:
        json.dump(report,out,indent=2);out.write('\n')
    print(json.dumps({'status':report['status'],'checks':len(rows),'passes':report['passes'],
                      'failures':failed,'report_pin':pin(RESULT.read_bytes())},indent=2))

if __name__=='__main__':
    main()
