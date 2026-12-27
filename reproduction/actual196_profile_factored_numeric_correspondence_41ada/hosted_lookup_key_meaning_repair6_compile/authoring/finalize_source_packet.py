"""Freeze source-only manifest and consumer request after retained new comparisons; no subject execution."""
import copy
import hashlib
import json
from pathlib import Path

H = Path(__file__).resolve().parent
P = H / 'packet'
def read(p):
    return json.loads(p.read_bytes())
def encoded(x):
    return (json.dumps(x, indent=2, ensure_ascii=False) + '\n').encode()
def pin(raw):
    return {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}
inventory = read(H / 'build_inventory.json')
registry = {x['path']: x for x in inventory['paths']}
raw_paths = set(inventory['new_raw_paths'])
def put(path, data, role='CURRENT_REPAIR3_PREPARATION'):
    raw = data if isinstance(data, bytes) else encoded(data)
    dest = P / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open('xb') as stream:
        stream.write(raw)
    row = {'path': path, **pin(raw), 'role': role}
    registry[path] = row
    raw_paths.add(path)
    return {k: row[k] for k in ('path', 'sha256', 'bytes', 'git_blob')}
def desc(path):
    return {k: registry[path][k] for k in ('path', 'sha256', 'bytes', 'git_blob')}
plan = read(P / 'plan.json')
derivation = read(P / 'derivation_summary.json')
counts = inventory['counts']
result = read(H / 'comparison_0001/validation_result.json')
if result['failed'] or result['checks'] != 13328:
    raise RuntimeError('Only the completed frozen 13328-pass source comparison set can be composed.')
for name in ('validation_result.json', 'comparison_progress.jsonl', 'unchanged_function_spans.json', 'coordinator_current_gate_inventory.json'):
    put('metadata/' + name, (H / 'comparison_0001' / name).read_bytes())
put('metadata/validation_input_inventory.json', (H / 'build_inventory.json').read_bytes())
put('authoring/compare_new_preparation.py', (H / 'compare_new_preparation.py').read_bytes())
put('authoring/finalize_source_packet.py', Path(__file__).read_bytes())
input_ref = {'schema': 'p196-repair3-new-validation-input-reference-v1',
             'source_only': True, 'subject_executions': 0, 'old_validator_replays': 0,
             'validator': desc('authoring/compare_new_preparation.py'),
             'exact_result': desc('metadata/validation_result.json'),
             'exact_progress_history': desc('metadata/comparison_progress.jsonl'),
             'scope': 'The existing result is adopted. Reproduction is not authorization to rerun completed comparisons.',
             'input_shape': 'The comparator root contains packet/, donor/, inputs/, and build_inventory.json. All JSON bodies retain their original shapes.',
             'path_mappings': [
                 {'local': 'packet/', 'published': './', 'selection': 'Current exact raw paths named by validation_input_inventory.json'},
                 {'local': 'donor/', 'published': 'history/accepted_lookup_key_meaning_repair2_operations/', 'selection': 'Only explicitly read program and metadata inputs; no subject execution.'},
                 {'local': 'inputs/root_source_API_review.json', 'published': 'elaboration_repair_evidence/source_API_review.json'},
                 {'local': 'inputs/donor_progress_contract.json', 'published': 'history/accepted_lookup_key_meaning_repair2_operations/elaboration_repair_evidence/declaration_progress_contract.json'},
                 {'local': 'inputs/donor_resource_limits.json', 'published': 'elaboration_repair_evidence/resource_limits.json'},
                 {'local': 'build_inventory.json', 'published': 'metadata/validation_input_inventory.json'}],
             'finished': True, 'checks': result['checks'], 'passed': result['passed'], 'failed': 0,
             'no_original_body_reads': True}
put('metadata/validation_input_reference.json', input_ref)
for f in sorted((H / 'provider').glob('*.json')):
    put('publication_inputs/provider/' + f.name, f.read_bytes(), 'EXACT_PROVIDER_SOURCE_METADATA_READ')

active = sorted(p for p, row in registry.items() if not row['role'].startswith(('HISTORICAL', 'EXACT_ACCEPTED_REPAIR2_GATE')))
put('historical_field_roles.json', {'schema': 'p196-repair3-current-and-historical-field-roles-v1',
                                  'current_source': {'commit': plan['compile_preparation_commit'], **inventory['source']},
                                  'current_API_commit': plan['root_source_adoption_commit'],
                                  'accepted_donor_commit': '641917a07e730799491f5700cb4a25aa0cbd1270',
                                  'exact_historical_gate_package': 'history/accepted_lookup_key_meaning_repair2_operations',
                                  'unchanged_inherited_top_level_support': 'Historical accepted donor support unless a current role is explicit in the manifest.',
                                  'source_parent_stage_records': 'Exact earlier source-only records retain review-pending/null API fields; the current accepted API is elaboration_repair_evidence/source_API_review.json.',
                                  'compile_history_fields': 'Fields prefixed original or previous and unchanged transport-failure descriptors refer to their immutable donor histories; latest failure fields are explicitly rebound.',
                                  'overall_resource_repair_index': 5, 'lookup_key_meaning_repair_index': 3,
                                  'Root_API_repair_index_scope': 'lookup_key_meaning_repair_index',
                                  'current_source_descriptors': ['protection_preservation.json', 'named_dispatch_fields.json', 'material_source_repair_contract.json',
                                                               'acceptance_contracts.json', 'dependency_binding.json', 'stdout_export_contract.json',
                                                               'decoder/new_source_contract.json', 'original_intake_binding_contract.json', 'plan.json'],
                                  'current_paths': active, 'new_actual_tuple': None,
                                  'source_only': True, 'execution_authorized': False})

manifest = {'schema': 'p196-hosted-profile-factored-numeric-correspondence-source-manifest-v1',
            'status': 'REPAIR3_SOURCE_ONLY_READY_FOR_INDEPENDENT_REVIEW', 'repository': 'taco-jpg/p196-algorithm',
            'package': inventory['prefix'], 'source_commit': plan['compile_preparation_commit'], 'source': inventory['source'],
            'source_API_commit': plan['root_source_adoption_commit'], 'module': plan['module'],
            'module_count': 1, 'endpoint_count': 4, 'accepted_dependencies': 87, 'target_closure': 88,
            'accepted_parent_operations': '641917a07e730799491f5700cb4a25aa0cbd1270',
            'preserved_historical_gate_package': 'history/accepted_lookup_key_meaning_repair2_operations',
            'protected_paths': counts['protected_paths'], 'payload_locators': counts['payload_locators'],
            'prospective_compile_protections': counts['compile_protections'], 'metadata_comparisons': result['checks'],
            'files': [registry[p] for p in sorted(registry)],
            'exclusions': ['source_manifest.json', 'review_request.json'],
            'source_only': True, 'target_compiled': False, 'execution_authorized': False,
            'subject_calls': 0, 'original_calls': 0, 'old_validator_replays': 0, 'ref_mutations': 0, 'P196': 'UNRESOLVED'}
put('source_manifest.json', manifest)

old_request = read(H / 'donor/review_request.json')
required = copy.deepcopy(old_request['required_review_fields'])
for key in ('preparation_local_draft_byte_identity_claimed', 'descriptor_scope_correction_sha256',
            'programs_inputs_and_limits_unchanged', 'base_9539_author_results_retained_without_replay',
            'all_2398_destinations_and_1422_payload_locators_exact'):
    required.pop(key, None)
required.update({'status': plan['required_review_status'], 'compile_status': plan['required_compile_status'],
                 'source_sha256': inventory['source']['sha256'], 'source_git_blob': inventory['source']['git_blob'],
                 'source_bytes': inventory['source']['bytes'], 'source_commit': plan['compile_preparation_commit'],
                 'source_API_commit': plan['root_source_adoption_commit'], 'root_source_adoption_commit': plan['root_source_adoption_commit'],
                 'root_source_adoption_sha256': plan['source_api_review_sha256'],
                 'protected_paths': counts['protected_paths'], 'distinct_payloads': counts['payload_locators'],
                 'prospective_compile_protection_entries': counts['compile_protections'],
                 'original_protected_paths_preserved': 2420, 'original_payloads_preserved': 1444,
                 'additional_material_source_evidence_paths': 22, 'original_failed_target_compilations': 5,
                 'plan_sha256': desc('plan.json')['sha256'], 'coordinator_sha256': desc('run_first_compile.py')['sha256'],
                 'source_manifest_sha256': desc('source_manifest.json')['sha256'],
                 'producer_sha256': desc('print_retained_diagnostics.py')['sha256'], 'producer_git_blob': desc('print_retained_diagnostics.py')['git_blob'],
                 'producer_bytes': desc('print_retained_diagnostics.py')['bytes'],
                 'decoder_sha256': desc('decoder/decode_owned_compile_stdout.js')['sha256'], 'decoder_git_blob': desc('decoder/decode_owned_compile_stdout.js')['git_blob'],
                 'decoder_bytes': desc('decoder/decode_owned_compile_stdout.js')['bytes'], 'decoder_function': plan['decoder_function'],
                 'protocol': plan['stdout_diagnostic']['schema'], 'checkout_payload_tree': counts['checkout_tree'],
                 'checkout_payload_count': counts['checkout_payloads'], 'checkout_total_payload_bytes': counts['checkout_bytes'],
                 'checkout_maximum_payload_bytes': counts['checkout_maximum'],
                 'latest_original_failure_custody_commit': plan['latest_failure_custody_commit'],
                 'latest_original_failure_verification_commit': plan['latest_failure_verification_commit'],
                 'preserved_historical_gate_package': plan['preserved_historical_gate_package'],
                 'metadata_repair_status': 'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_LOOKUP_KEY_MEANING_REPAIR3_CURRENT_SOURCE_BINDINGS',
                 'protection_preservation_sha256': desc('protection_preservation.json')['sha256'],
                 'named_dispatch_fields_sha256': desc('named_dispatch_fields.json')['sha256'],
                 'all_2420_destinations_and_1444_payload_locators_exact': True,
                 'resource_limits_unchanged': True, 'eight_program_direct_derivatives': True,
                 'new_program_derivation_operations': 30, 'new_program_derivation_substitutions': 60,
                 'coordinator_parent_source_files': 17, 'coordinator_target_size_guards': 2,
                 'coordinator_target_exact_bytes': 22962, 'coordinator_plan_status_gate_exact': True,
                 'coordinator_current_gate_inventory_sha256': desc('metadata/coordinator_current_gate_inventory.json')['sha256'],
                 'donor_results_adopted_without_replay': True, 'new_source_API_placeholder_resolution_exact': True,
                 'historical_2421_compile_boundary_is_current_cap': False})
for key, path in inventory['digest_files'].items():
    required[key] = desc(path)['sha256']
required['source_api_review_sha256'] = plan['source_api_review_sha256']
dispatch_digests = {k: required[k] for k in inventory['dispatch_fields']}
request = {'schema': 'p196-factored-lookup-key-meaning-repair3-hosted-compile-source-review-request-v1',
           'status': 'SOURCE_ONLY_READY_FOR_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW',
           'requested_status': plan['required_review_status'], 'requested_compile_status': plan['required_compile_status'],
           'source_commit': plan['compile_preparation_commit'], 'source_prefix': plan['parent_source_prefix'],
           'source': inventory['source'], 'source_API_commit': plan['root_source_adoption_commit'],
           'root_source_adoption_commit': plan['root_source_adoption_commit'],
           'accepted_parent_operations': '641917a07e730799491f5700cb4a25aa0cbd1270',
           'accepted_parent_review_commit': 'f1fb4655ff4d8b9771d681efde349d09e7cf9476',
           'accepted_parent_Root_adoption_commit': '7900effba7e44108f80f37c078cb926c44cad5ef',
           'publication_parent': inventory['parent_commit'], 'package': inventory['prefix'],
           'source_manifest': desc('source_manifest.json'), 'plan': desc('plan.json'), 'source_files': len(registry) + 1,
           'programs': [desc(p) for p in inventory['programs']], 'derivation_summary': desc('derivation_summary.json'),
           'material_source_repair_contract': desc('material_source_repair_contract.json'),
           'metadata_validation': desc('metadata/validation_result.json'),
           'metadata_input_reference': desc('metadata/validation_input_reference.json'), 'metadata_comparisons': result['checks'],
           'required_review_fields': required, 'required_review_field_count': len(required),
           'actual_named_dispatch_digest_fields': inventory['dispatch_fields'], 'actual_named_dispatch_digests': dispatch_digests,
           'dynamic_review_field_requirements': old_request['dynamic_review_field_requirements'],
           'review_scope': 'Only the new repair3 source-control derivatives and current bindings. Adopt all accepted repair2, Root API and closed-original results without replay.',
           'coordinator_gate_inventory': desc('metadata/coordinator_current_gate_inventory.json'),
           'history_adoption': desc('accepted_history_adoption.json'), 'current_and_historical_roles': desc('historical_field_roles.json'),
           'decoder_source_review_request_pending_separate_operations_bound_publication': True,
           'independent_operations_review': None, 'independent_decoder_review': None,
           'actual_source_commit': None, 'actual_run_id': None, 'actual_job_id': None, 'actual_attempt': None,
           'actual_workspace': None, 'actual_log_sha256': None, 'actual_log_bytes': None, 'actual_object': None,
           'source_only': True, 'execution_authorized': False, 'subject_calls': 0, 'old_validator_replays': 0,
           'original_calls': 0, 'activation_calls': 0, 'ref_mutations': 0, 'P196': 'UNRESOLVED'}
put('review_request.json', request)
publication = {'schema': 'p196-repair3-frozen-source-publication-plan-v1', 'prefix': inventory['prefix'],
               'parent': inventory['parent_commit'], 'parent_root_tree': inventory['base_root_tree'],
               'donor_base_owned_tree': inventory['base_owned_tree'], 'history_tree_alias': inventory['history_tree_alias'],
               'source_parent_tree_alias': {'path': 'current_source_parent', 'tree': '5085b50d9098b259b8f21a1b148063e75ea8b34b'},
               'checkout_tree': counts['checkout_tree'], 'counts': counts,
               'files': [registry[p] for p in sorted(registry)], 'raw_paths': sorted(raw_paths),
               'critical_paths': ['review_request.json', 'source_manifest.json', 'plan.json', 'run_first_compile.py',
                                  'require_actual_dependencies.py', 'decoder/decode_owned_compile_stdout.js', 'stdout_export_contract.json'],
               'required_review_fields': len(required), 'source_metadata_checks': result['checks'],
               'program_operations': 30, 'program_substitutions': 60}
(H / 'publication_plan.json').write_bytes(encoded(publication))
print(json.dumps({'paths': len(registry), 'raw_paths': len(raw_paths), 'consumer_fields': len(required),
                  'request': desc('review_request.json'), 'manifest': desc('source_manifest.json'), 'plan': desc('plan.json')}))
