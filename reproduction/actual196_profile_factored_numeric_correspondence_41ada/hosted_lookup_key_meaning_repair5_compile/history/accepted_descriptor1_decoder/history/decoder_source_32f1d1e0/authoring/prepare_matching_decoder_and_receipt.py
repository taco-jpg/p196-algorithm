"""Freeze exact current-operations decoder metadata and honest partial remote readback. No provider or subject calls."""
import copy
import hashlib
import json
from pathlib import Path

H = Path(__file__).resolve().parent
P = H / 'packet'
OUT = H / 'matching_decoder_packet'
OUT.mkdir(exist_ok=False)
def enc(x):
    return (json.dumps(x, indent=2, ensure_ascii=False) + '\n').encode()
def read(p):
    return json.loads(p.read_bytes())
def pins(b):
    return {'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}
publication = read(H / 'publication_plan.json')
rows = {r['path']: r for r in publication['files']}
def opsdesc(path):
    return {k: rows[path][k] for k in ('path', 'sha256', 'bytes', 'git_blob')}
commit = '4443cabad1ec0bdfe05c31a0602b2f650f8fa4b6'
root = '044db9286cc73a8c5ffb2a47b31891b455a81b25'
owned = '0ff7bc8fe8bcc28e1e79ed07117c62d43367e043'
prefix = 'reproduction/actual196_profile_factored_numeric_correspondence_41ada/owned_lookup_key_meaning_repair3_compile_decoder_source'
raw_readbacks = read(H / 'readback/raw_identity_checks_partial.json')
attempted = {r['path'] for r in raw_readbacks}
queue = read(H / 'blob_publication_queue.json')
remaining = [r for r in queue['new_raw_blobs'] if r['path'] not in attempted]
incident = read(H / 'readback/raw_readback_transport_closed_0001.json')
failed_descriptor = opsdesc('metadata/comparison_progress.jsonl')
receipt = {'schema': 'p196-factored-repair3-source-publication-readback-v1',
           'status': 'SOURCE_COMMIT_AND_ALL_PATHS_EXACT_REMOTE_RAW_READBACK_PARTIAL',
           'source_commit': commit, 'root_tree': root, 'owned_tree': owned,
           'sole_parent': '77dee329e824575d05506196deb4dcfc27ed3e6e', 'prefix': publication['prefix'],
           'commit_readback_exact': True, 'parent_readback_exact': True, 'root_tree_readback_exact': True,
           'root_entries': 17, 'root_truncated': False, 'owned_recursive_entries': 7904, 'owned_truncated': False,
           'expected_paths': 7517, 'exact_path_identities': 7517, 'path_identity_failures': 0,
           'new_raw_git_blobs_created': 66, 'new_raw_git_blob_identities_exact': 66,
           'raw_body_readback_attempts': len(raw_readbacks),
           'raw_body_readback_exact': sum(x['raw_exact'] for x in raw_readbacks),
           'raw_body_readback_failed': sum(not x['raw_exact'] for x in raw_readbacks),
           'raw_body_readback_not_requested': len(remaining), 'remote_raw_readback_complete': False,
           'raw_body_results': raw_readbacks, 'not_requested_after_pause': remaining,
           'failed_large_body': {**failed_descriptor, 'tool_error': 'Transport closed', 'retry_count': 0,
                                 'successful_remote_body_read_claimed': False,
                                 'retained_local_exact_path': str((P / 'metadata/comparison_progress.jsonl').resolve())},
           'rate_limit_or_HTTP403_observed': False, 'rate_limit_conclusion_inferred': False,
           'all_results_from_inflight_batch_inspected': True, 'successful_comparisons_retained': True,
           'Root_can_bind_retained_local_bytes_to_immutable_Git_path_identity': True,
           'local_raw_substituted_as_remote_readback': False,
           'source_manifest': opsdesc('source_manifest.json'), 'review_request': opsdesc('review_request.json'),
           'plan': opsdesc('plan.json'), 'metadata_result': opsdesc('metadata/validation_result.json'),
           'new_data_comparisons': 13328, 'new_data_passed': 13328, 'new_data_failed': 0,
           'old_comparisons_replayed': 0, 'source_only': True, 'execution_authorized': False,
           'compiler_calls': 0, 'decoder_calls': 0, 'proof_calls': 0, 'original_calls': 0, 'ref_mutations': 0,
           'actual_new_source': None, 'actual_new_run': None, 'actual_new_job': None, 'actual_new_log': None,
           'actual_new_object': None, 'P196': 'UNRESOLVED'}
(H / 'readback/publication_readback.json').write_bytes(enc(receipt))

files = {}
new_raw = []
def alias(path, row, origin=commit):
    files[path] = {'path': path, **{k: row[k] for k in ('sha256', 'bytes', 'git_blob')}, 'origin_commit': origin}
    return {k: files[path][k] for k in ('path', 'sha256', 'bytes', 'git_blob')}
def put(path, value):
    b = value if isinstance(value, bytes) else enc(value)
    f = OUT / path
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_bytes(b)
    new_raw.append(path)
    return alias(path, pins(b), None)
def desc(path):
    return {k: files[path][k] for k in ('path', 'sha256', 'bytes', 'git_blob')}

decoder = alias('decode_owned_compile_stdout.js', rows['decoder/decode_owned_compile_stdout.js'])
producer = alias('print_retained_diagnostics.py', rows['print_retained_diagnostics.py'])
for path in ('review_request.json', 'source_manifest.json', 'plan.json', 'stdout_export_contract.json',
             'material_source_repair_contract.json', 'protection_preservation.json', 'source_only_boundary.json',
             'derivation_summary.json', 'metadata/validation_result.json', 'metadata/comparison_progress.jsonl',
             'metadata/unchanged_function_spans.json', 'metadata/coordinator_current_gate_inventory.json',
             'original_intake_binding_contract.json', 'decoder/new_source_contract.json', 'decoder/role_projection.json',
             'decoder/unchanged_helpers.json', 'accepted_history_adoption.json'):
    alias('operations/' + path, rows[path])
old_rows = {r['path']: r for r in read(H / 'donor/source_manifest.json')['files']}
alias('history/accepted_repair2_decoder.js', old_rows['decoder/decode_owned_compile_stdout.js'], '641917a07e730799491f5700cb4a25aa0cbd1270')
alias('history/accepted_repair2_producer.py', old_rows['print_retained_diagnostics.py'], '641917a07e730799491f5700cb4a25aa0cbd1270')
alias('history/accepted_repair2_decoder_review.json', pins((H / 'inputs/accepted_repair2/decoder_review.json').read_bytes()),
      '7900effba7e44108f80f37c078cb926c44cad5ef')
put('operations/publication_readback.json', (H / 'readback/publication_readback.json').read_bytes())
put('publication_incidents/raw_readback_transport_closed_0001.json', enc({**incident, 'exact_failed_body': failed_descriptor}))
put('publication_incidents/large_local_read_display_limit_0001.json', (H / 'publication_history/large_local_read_display_limit_0001.json').read_bytes())
for name in ('commit_metadata.json', 'root_tree_metadata.json', 'owned_recursive_tree_metadata.json', 'path_identity_checks.json',
             'raw_identity_checks_partial.json'):
    put('operations/readback/' + name, (H / 'readback' / name).read_bytes())
for name in ('blob_creation_0001.json', 'blob_creation_0002.json', 'blob_creation_0003.json',
             'tree_creation_0001.json', 'commit_creation_0001.json'):
    put('operations/publication_history/' + name, (H / 'publication_history' / name).read_bytes())
put('operations/publication_plan.json', (H / 'publication_plan.json').read_bytes())
put('operations/tree_assembly_plan.json', (H / 'tree_assembly_plan.json').read_bytes())
put('operations/blob_publication_queue.json', (H / 'blob_publication_queue.json').read_bytes())

plan = read(P / 'plan.json')
operations_request = read(P / 'review_request.json')
contract = read(P / 'decoder/new_source_contract.json')
contract.update({'schema': 'p196-factored-repair3-current-operations-owned-decoder-contract-v1',
                 'status': 'SOURCE_ONLY_CURRENT_OPERATIONS_BOUND_REVIEW_PENDING',
                 'decoder': decoder, 'producer': producer, 'export_contract': desc('operations/stdout_export_contract.json'),
                 'prepared_operations_commit': commit, 'prepared_operations_root_tree': root,
                 'prepared_operations_owned_tree': owned, 'prepared_operations_prefix': publication['prefix'],
                 'prepared_operations_request': desc('operations/review_request.json'),
                 'prepared_operations_manifest': desc('operations/source_manifest.json'),
                 'prepared_operations_publication_readback': desc('operations/publication_readback.json'),
                 'prepared_operations_remote_raw_readback_complete': False,
                 'prepared_operations_remote_raw_readback_failed_body': failed_descriptor,
                 'prepared_plan': desc('operations/plan.json'),
                 'current_operations_binding_scope': 'Exact immutable operations commit and paths; the preserved large-body remote-readback failure is not relabeled as a pass.',
                 'source_API_commit': plan['root_source_adoption_commit'], 'source_API_sha256': plan['source_api_review_sha256'],
                 'prepared_mathematical_source_commit': plan['compile_preparation_commit'],
                 'accepted_parent_decoder_source': desc('history/accepted_repair2_decoder.js'),
                 'accepted_parent_producer_source': desc('history/accepted_repair2_producer.py'),
                 'accepted_parent_decoder_review': desc('history/accepted_repair2_decoder_review.json')})
put('decoder_source_contract.json', contract)
intake = read(P / 'original_intake_binding_contract.json')
intake.update({'operations_source_commit': commit, 'operations_source_root_tree': root,
               'operations_plan': desc('operations/plan.json'), 'operations_request': desc('operations/review_request.json'),
               'operations_manifest': desc('operations/source_manifest.json'),
               'fixed_role_projection': desc('operations/decoder/role_projection.json'), 'decoder': decoder, 'producer': producer,
               'export_contract': desc('operations/stdout_export_contract.json'), 'decoder_contract': desc('decoder_source_contract.json')})
put('original_intake_binding_contract.json', intake)

derivation = read(P / 'derivation_summary.json')
selected_derivations = [r for r in derivation['programs'] if r['path'] in ('decoder/decode_owned_compile_stdout.js', 'print_retained_diagnostics.py')]
put('source_derivation.json', {'schema': 'p196-repair3-matching-decoder-source-derivation-adoption-v1',
                             'operations_commit': commit, 'exact_operations_derivation': desc('operations/derivation_summary.json'),
                             'programs': selected_derivations, 'decoder_operations': 3, 'decoder_substitutions': 6,
                             'producer_operations': 2, 'producer_substitutions': 4,
                             'five_byte_helpers_unchanged': True, 'whole_input_guard_bytes': 566,
                             'completed_source_results_adopted': True, 'comparisons_replayed': 0, 'subject_calls': 0})
all_results = read(H / 'comparison_0001/validation_result.json')
selected_results = [r for r in all_results['records'] if
                    any(s in r['name'] for s in ('decoder/decode_owned_compile_stdout.js', 'print_retained_diagnostics.py',
                                               'current helper', 'helper unique', 'whole-input', 'producer23', 'decoder23',
                                               'decoder role', 'current role absolute', 'current decoder', 'decoder source pin',
                                               'producer source pin', 'future operations decoder'))]
put('adopted_completed_source_comparisons.json', {'schema': 'p196-repair3-matching-decoder-adopted-source-results-v1',
                                               'origin_commit': commit, 'origin_result': desc('operations/metadata/validation_result.json'),
                                               'records': selected_results, 'selected_records': len(selected_results),
                                               'source_comparisons_replayed': 0, 'new_checks_claimed': 0})
checks = []
def check(name, actual, expected):
    checks.append({'id': len(checks) + 1, 'name': name, 'actual': actual, 'expected': expected,
                   'status': 'PASS' if type(actual) is type(expected) and actual == expected else 'FAIL'})
for label, actual, expected in [
    ('current operations commit', contract['prepared_operations_commit'], commit),
    ('current operations root', contract['prepared_operations_root_tree'], root),
    ('current operations owned tree', contract['prepared_operations_owned_tree'], owned),
    ('current mathematical source commit', contract['prepared_mathematical_source_commit'], plan['compile_preparation_commit']),
    ('current mathematical source', contract['prepared_mathematical_source'], publication['files'][0].get('never', read(P / 'source_only_boundary.json')['mathematical_source'])),
    ('current source API commit', contract['source_API_commit'], plan['root_source_adoption_commit']),
    ('current source API raw', contract['source_API_sha256'], plan['source_api_review_sha256'])]:
    if label == 'current mathematical source':
        expected = {k: expected[k] for k in ('sha256', 'bytes', 'git_blob')}
    check(label, actual, expected)
for key, path in [('prepared_operations_request', 'review_request.json'), ('prepared_operations_manifest', 'source_manifest.json'),
                  ('prepared_plan', 'plan.json')]:
    check('current metadata pin ' + key, {k: contract[key][k] for k in ('sha256', 'bytes', 'git_blob')},
          {k: rows[path][k] for k in ('sha256', 'bytes', 'git_blob')})
check('contract/source function binding', contract['decoder_function'], plan['decoder_function'])
check('contract/operations decoder bytes', {k: contract['decoder'][k] for k in ('sha256', 'bytes', 'git_blob')},
      {k: rows['decoder/decode_owned_compile_stdout.js'][k] for k in ('sha256', 'bytes', 'git_blob')})
check('contract/operations producer bytes', {k: contract['producer'][k] for k in ('sha256', 'bytes', 'git_blob')},
      {k: rows['print_retained_diagnostics.py'][k] for k in ('sha256', 'bytes', 'git_blob')})
check('matching role projection', contract['exact_roles'], read(P / 'decoder/role_projection.json')['roles'])
check('matching protocol', contract['protocol'], plan['stdout_diagnostic']['schema'])
check('intake current operations commit', intake['operations_source_commit'], commit)
for key, value in [('maximum_input_utf8_bytes', 67108864), ('maximum_file_bytes', 2097152),
                   ('maximum_total_bytes', 8388608), ('chunk_bytes', 3072), ('unpaired_utf16_surrogates_refused', True),
                   ('input_bound_before_split_and_json', True), ('source_only', True), ('execution_authorized', False)]:
    check('current decoder binding field ' + key, contract[key], value)
for key in ('actual_source_commit', 'actual_run_id', 'actual_job_id', 'actual_run_attempt', 'actual_workspace',
            'actual_original_log_sha256', 'actual_original_log_bytes', 'actual_artifact_id'):
    check('new actual decoder field null ' + key, contract[key], None)
    check('new actual intake field null ' + key, intake[key], None)
check('partial remote readback remains explicit', contract['prepared_operations_remote_raw_readback_complete'], False)
check('failed body exact identity retained', contract['prepared_operations_remote_raw_readback_failed_body'], failed_descriptor)
check('source comparison adoption contains no failed current result', sum(x['status'] != 'PASS' for x in selected_results), 0)
check('all current operation paths already read back exact', receipt['exact_path_identities'], len(publication['files']))
check('failed remote large-body read remains failed', receipt['raw_body_readback_failed'], 1)
check('no failed remote body retry', receipt['failed_large_body']['retry_count'], 0)
check('no unsupported provider-rate-limit inference', receipt['rate_limit_or_HTTP403_observed'], False)
put('new_binding_comparisons.json', {'schema': 'p196-repair3-current-decoder-binding-data-comparisons-v1',
                                   'checks': len(checks), 'passed': sum(x['status'] == 'PASS' for x in checks),
                                   'failed': sum(x['status'] != 'PASS' for x in checks), 'records': checks,
                                   'old_comparisons_replayed': 0, 'subject_calls': 0, 'provider_calls': 0,
                                   'decoder_calls': 0, 'compiler_calls': 0, 'original_calls': 0})
if any(x['status'] != 'PASS' for x in checks):
    raise RuntimeError('New metadata-only binding mismatch; exact result retained, successful checks must not be replayed.')
put('authoring/prepare_matching_decoder_and_receipt.py', Path(__file__).read_bytes())
put('README.md', b'# Factored repair3 matching decoder source\n\nThe decoder and producer are exact aliases of current operations commit 4443cabad1ec0bdfe05c31a0602b2f650f8fa4b6. Source comparisons are adopted without replay. The new metadata binds the immutable operations request, manifest, plan, source API and mathematical source. The retained operations readback distinguishes all 7517 exact paths and 29 successful raw body reads from one Transport closed result and 36 unrequested raw reads. The large failed body is not retried or reclassified as remotely read. All actual future fields remain null. Root owns activation and intake. No proof, compiler, decoder, fixture, runtime, original or ref call. P196 remains UNRESOLVED.\n')
manifest = {'schema': 'p196-repair3-current-operations-decoder-source-manifest-v1', 'prefix': prefix,
            'operations_commit': commit, 'operations_root_tree': root, 'operations_owned_tree': owned,
            'files': [files[k] for k in sorted(files)], 'exclusions': ['source_manifest.json', 'review_request.json'],
            'source_only': True, 'execution_authorized': False, 'old_comparisons_replayed': 0}
put('source_manifest.json', manifest)
required = {'status': 'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_LOOKUP_KEY_MEANING_REPAIR3_OWNED_COMPILE_DECODER_SOURCE',
            'current_operations_binding_status': 'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_LOOKUP_KEY_MEANING_REPAIR3_OWNED_COMPILE_DECODER_CURRENT_OPERATIONS_BINDING',
            'operations_commit': commit, 'operations_root_tree': root, 'operations_owned_tree': owned,
            'operations_prefix': publication['prefix'], 'operations_request_sha256': rows['review_request.json']['sha256'],
            'operations_manifest_sha256': rows['source_manifest.json']['sha256'], 'operations_plan_sha256': rows['plan.json']['sha256'],
            'source_commit': plan['compile_preparation_commit'], 'source_sha256': plan['source_sha256'],
            'source_bytes': plan['source_bytes'], 'source_git_blob': contract['prepared_mathematical_source']['git_blob'],
            'source_API_commit': plan['root_source_adoption_commit'], 'source_API_sha256': plan['source_api_review_sha256'],
            'module': plan['module'], 'module_count': 1, 'endpoint_count': 4, 'accepted_dependencies': 87, 'target_closure': 88,
            'protected_paths': 2442, 'payload_locators': 1466, 'prospective_compile_protections': 2443,
            'decoder_function': plan['decoder_function'], 'decoder_sha256': decoder['sha256'], 'decoder_git_blob': decoder['git_blob'],
            'decoder_bytes': decoder['bytes'], 'producer_sha256': producer['sha256'], 'producer_git_blob': producer['git_blob'],
            'producer_bytes': producer['bytes'], 'export_contract_sha256': rows['stdout_export_contract.json']['sha256'],
            'decoder_contract_sha256': desc('decoder_source_contract.json')['sha256'],
            'intake_binding_contract_sha256': desc('original_intake_binding_contract.json')['sha256'],
            'source_manifest_sha256': desc('source_manifest.json')['sha256'], 'protocol': contract['protocol'],
            'fixed_roles': 23, 'maximum_input_utf8_bytes': 67108864, 'maximum_file_bytes': 2097152,
            'maximum_total_bytes': 8388608, 'chunk_bytes': 3072, 'input_bound_before_split_and_json': True,
            'unpaired_utf16_surrogates_refused': True, 'unchanged_byte_helpers': 5, 'whole_input_guard_bytes': 566,
            'decoder_derivation_operations': 3, 'decoder_derivation_substitutions': 6,
            'producer_derivation_operations': 2, 'producer_derivation_substitutions': 4,
            'accepted_parent_operations': '641917a07e730799491f5700cb4a25aa0cbd1270',
            'prior_source_comparisons_adopted_without_replay': True,
            'all_actual_future_fields_null': True, 'new_actual_binding_required_before_original_intake': True,
            'operations_remote_raw_readback_complete': False, 'preserved_failed_remote_body_read': True,
            'failed_remote_body_retry_count': 0, 'provider_rate_limit_inferred': False,
            'original_log_acquisition_limit': 1, 'decoder_invocation_limit': 1,
            'original_intake_owner': 'Root', 'activation_owner': 'Root', 'source_only': True,
            'execution_authorized': False, 'target_compiled': False, 'full_kernel_acceptance': False,
            'subject_calls': 0, 'compiler_calls': 0, 'proof_calls': 0, 'decoder_invocations': 0,
            'fixture_calls': 0, 'runtime_calls': 0, 'original_calls': 0, 'old_validator_replays': 0,
            'ref_mutations': 0, 'P196': 'UNRESOLVED'}
request = {'schema': 'p196-repair3-current-operations-decoder-review-request-v1', 'status': 'SOURCE_ONLY_INDEPENDENT_REVIEW_REQUIRED',
           'prefix': prefix, 'publication_parent': commit, 'operations_commit': commit,
           'requested_status': required['status'], 'requested_binding_status': required['current_operations_binding_status'],
           'decoder_contract': desc('decoder_source_contract.json'), 'intake_binding_contract': desc('original_intake_binding_contract.json'),
           'manifest': desc('source_manifest.json'), 'source_derivation': desc('source_derivation.json'),
           'adopted_source_comparisons': desc('adopted_completed_source_comparisons.json'),
           'new_binding_comparisons': desc('new_binding_comparisons.json'),
           'required_review_fields': required, 'required_review_field_count': len(required),
           'dynamic_review_fields': {'reviewed_commit': 'Exact immutable decoder source commit containing this request, not the operations commit.',
                                     'reviewed_tree': 'Exact root tree of that decoder source commit.'},
           'actual_source_commit': None, 'actual_run_id': None, 'actual_job_id': None, 'actual_run_attempt': None,
           'actual_workspace': None, 'actual_original_log_sha256': None, 'actual_original_log_bytes': None,
           'actual_artifact_id': None, 'actual_object': None, 'independent_source_review': None,
           'source_only': True, 'execution_authorized': False, 'provider_calls_in_this_preparation': 0,
           'subject_calls': 0, 'decoder_calls': 0, 'compiler_calls': 0, 'original_calls': 0,
           'old_validator_replays': 0, 'ref_mutations': 0, 'P196': 'UNRESOLVED'}
put('review_request.json', request)
pub = {'schema': 'p196-repair3-matching-decoder-local-publication-plan-v1', 'prefix': prefix,
       'parent_commit': commit, 'parent_root_tree': root, 'files': [files[p] for p in sorted(files)],
       'new_raw_paths': new_raw, 'new_binding_checks': len(checks), 'new_binding_passed': len(checks),
       'adopted_completed_source_records': len(selected_results), 'source_checks_replayed': 0,
       'required_review_fields': len(required), 'published_commit': None,
       'publication_state': 'FROZEN_LOCAL_NOT_YET_PUBLISHED',
       'source_only': True, 'execution_authorized': False}
(H / 'matching_decoder_publication_plan.json').write_bytes(enc(pub))
print(json.dumps({'decoder_paths': len(files), 'new_raw_paths': len(new_raw), 'binding_checks': len(checks),
                  'source_records_adopted': len(selected_results), 'required_fields': len(required),
                  'request': desc('review_request.json'), 'contract': desc('decoder_source_contract.json'),
                  'manifest': desc('source_manifest.json'), 'receipt': pins((H / 'readback/publication_readback.json').read_bytes())}))
