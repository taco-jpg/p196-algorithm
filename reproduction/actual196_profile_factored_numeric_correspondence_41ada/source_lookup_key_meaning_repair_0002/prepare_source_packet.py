#!/usr/bin/env python3
"""Construct only new source metadata and immutable publication descriptors.

This script never imports or evaluates Lean, proof helpers, original decoders,
or any accepted validator. The three source replacements were already applied.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
PREFIX = 'reproduction/actual196_profile_factored_numeric_correspondence_41ada/source_lookup_key_meaning_repair_0002'
HISTORY = 'history/lookup_key_meaning_repair1_source'
PARENT = 'c877577359f9f8911268a1ddc3689ac63aa9cd25'
PARENT_TREE = '88e3939c2b347b02e7f03bb917721cead5b6af2c'
OLD_COMMIT = 'e0cf3cfa0209f08182ff85988dc596d33fc457fe'
OLD_TREE = '34c575cb7b223264bd84bead38c5cc75166a78d3'
PEER_COMMIT = '7caee7c40d45fb70f86dc345a543e114cb0fa39e'
STATUS = 'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_LOOKUP_KEY_MEANING_ELABORATION_REPAIR2_SOURCE_API'

def read(name):
    return json.loads((ROOT / name).read_text())

def pin_bytes(raw):
    return {'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def pin(name):
    return pin_bytes((ROOT / name).read_bytes())

def write(name, value):
    p = ROOT / name
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')
    return pin(name)

source = pin('ProfileFactoredNumericCorrespondence.lean.txt')
previous = pin('reference/previous_source.lean.txt')
old_request = read('reference/previous_source_review_request.json')
old_manifest = read('reference/previous_source_manifest.json')
old_ep = read('reference/previous_endpoint_plan.json')
derivation = read('source_derivation.json')
failure = read('original_failure/root_failure_verification.json')
failure_binding = read('original_failure/actual_binding.json')
previous_peer = {'commit': PEER_COMMIT, **pin('reference/prior_source_API_review.json')}
limits = old_request['required_review_fields']['limits']
endpoints = old_ep['qualified_endpoints']

inv = read('reference/previous_dependency_inventory.json')
inv.update(status='UNCOMPILED_ELABORATION_REPAIR2_ORIGINAL_87_ACCEPTED_ROWS_RETAINED',
           source_sha256=source['sha256'], source_bytes=source['bytes'],
           source_repair_index=4, lookup_key_meaning_repair_index=2)
write('dependency_inventory.json', inv)

ep = dict(old_ep)
ep.update(status='UNCOMPILED_LOOKUP_KEY_MEANING_ELABORATION_REPAIR2',
          source_sha256=source['sha256'], source_bytes=source['bytes'],
          previous_source_review=previous_peer,
          previous_failed_source_commit=failure['activation'], source_repair_index=4,
          lookup_key_meaning_repair_index=2)
write('endpoint_plan.json', ep)

progress = read('reference/previous_declaration_progress_contract.json')
progress.update(source=source, actual_emission_observed=False, compiler_calls=0)
for key in ['flush_reference', 'eval_capture_reference', 'harness_reference',
            'option_reference', 'command_reference', 'frontend_reference']:
    progress[key] = HISTORY + '/' + progress[key]
progress['previous_failed_source'] = {
    'source_sha256': previous['sha256'], 'source_bytes': previous['bytes'],
    'custody_commit': '410904548786f31e68ad4201ad032a3f7c1b7a42',
    'log_sha256': pin('original_failure/compiler_log.log')['sha256'],
    'observed_markers': [x['label'] for x in progress['markers']],
    'compiler_status': 'COMPILER_ERROR', 'automatic_sorryAx_reports_rejected': True,
    'successful_elaboration_not_inferred_from_progress': True}
write('declaration_progress_contract.json', progress)
write('resource_limits.json', limits)

evidence = {name: pin('original_failure/' + name) for name in [
    'compiler_log.log', 'compiler_receipt.json', 'root_failure_verification.json',
    'root_diagnosis.json', 'actual_binding.json', 'decoded_inventory.json']}
write('original_failure_binding.json', {
    'schema': 'p196-factored-elaboration-repair2-original-failure-binding-v1',
    'status': 'EXACT_PUBLISHED_FAILED_ORIGINAL_ONLY_NO_REPLAY',
    'custody_commit': '410904548786f31e68ad4201ad032a3f7c1b7a42',
    'custody_tree': 'd5ef724e5ed331bea62a0472b715102115358ca3',
    'custody_prefix': 'reproduction/actual196_profile_factored_numeric_correspondence_41ada/original_lookup_repair_compile_51997610796/original_custody',
    'root_failure_verification_commit': PARENT,
    'actual_source_commit': failure['activation'],
    'actual_run_id': failure['run_id'], 'actual_job_id': failure['job_id'], 'attempt': 1,
    'source': previous, 'published_evidence': evidence,
    'compiler_status': failure['compiler_status'], 'returncode': failure['returncode'],
    'wall_seconds': failure['wall_seconds'], 'max_rss_kib': failure['max_rss_kib'],
    'protected_prior_paths': 2398, 'protected_compile_paths': 2399,
    'all_protections_unchanged': True, 'observed_progress_markers': 24,
    'ordinary_Lean_diagnostics': 4,
    'actual_object': None, 'actual_compiled_report': None, 'accepted_endpoints': 0,
    'error_generated_sorryAx_reports_rejected': True,
    'original_intake_closed': True, 'original_log_requests': 1,
    'original_decoder_invocations': 1, 'original_artifact_reads': 0,
    'root_completed_metadata_checks_adopted': 26,
    'root_failure_checker_replays': 0, 'original_reacquisitions': 0,
    'new_source_compiler_calls': 0, 'P196': 'UNRESOLVED'})

write('diagnostic_edit_mapping.json', {
    'schema': 'p196-factored-elaboration-repair2-diagnostic-edit-map-v1',
    'compiler_log': evidence['compiler_log.log'],
    'compiler_diagnostics': [
        {'line': 57, 'column': 28, 'operation': 0,
         'reason': 'The private premise parsed with an outer equivalence; the equality must imply the entire equivalence.'},
        {'line': 130, 'column': 8, 'operation': 0,
         'reason': 'The unchanged route callback supplies equality followed by an equivalence, matching the corrected private premise.'},
        {'line': 170, 'column': 10, 'operation': 1,
         'reason': 'Reduce nativeKey only in the local Rc equality before rewriting the already explicit Key.rc goal.'},
        {'line': 176, 'column': 10, 'operation': 2,
         'reason': 'Reduce nativeKey only in the local d equality before rewriting the already explicit Key.d goal.'}],
    'public_endpoint_statements_unchanged': True,
    'mathematical_definitions_unchanged': True,
    'private_theorem_statement_changed': 'singleton_pair_alias_meaning',
    'private_theorem_body_unchanged': True,
    'public_proof_body_changed': 'existing_numeric_keys_bound',
    'lookup_key_meaning_body_unchanged': True,
    'later_source_from_marker07_byte_identical': True,
    'new_axioms': 0, 'new_imports': 0, 'new_private_theorems': 0,
    'source_execution': 0, 'successful_elaboration_claimed': False})

write('source_record.json', {
    'schema': 'p196-factored-lookup-key-meaning-elaboration-repair2-source-record-v1',
    'status': 'UNCOMPILED_SOURCE_READY_FOR_INDEPENDENT_API_REVIEW',
    'module': ep['module'], 'namespace': ep['namespace'], 'source': source,
    'previous_source': previous, 'source_repair_index': 4,
    'lookup_key_meaning_repair_index': 2, 'mathematical_parent': OLD_COMMIT,
    'mathematical_parent_owned_tree': OLD_TREE,
    'publication_parent': {'commit': PARENT, 'tree': PARENT_TREE},
    'prior_source_API': previous_peer,
    'exact_source_operations': 3, 'exact_source_substitutions': 3,
    'four_endpoint_statements_byte_identical': True,
    'all_existing_definitions_byte_identical': True,
    'private_helper_parenthesization_corrected': True,
    'existing_numeric_keys_bound_local_equalities_explicit': True,
    'new_declarations': 0, 'new_imports': 0,
    'accepted_dependency_modules': 87, 'prospective_total_module_closure': 88,
    'original_87_import_rows_exact': True,
    'progress_markers': 24, 'maximum_raw_progress_bytes': 1062,
    'resource_limits': limits,
    'current_new_source_compiler_calls': 0,
    'previous_source_compiler_calls': 1,
    'historical_failed_mathematical_source_compiler_calls': 4,
    'historical_HTTP403_call_compiler_calls': 0,
    'latest_failure_binding': pin('original_failure_binding.json'),
    'same_M_rc_z_last_ids_assignment_retained': True,
    'actual_numeric_interpretation_remains_required': True,
    'complete_current_CNF_correspondence_claimed': False,
    'native_enablement_claimed': False, 'P196': 'UNRESOLVED',
    'actual_source_API_review': None, 'actual_new_compile_receipt': None,
    'actual_new_object': None, 'actual_official_acceptance': None,
    'source_only': True, 'execution_authorized': False,
    **{k: 0 for k in ['compiler_calls', 'proof_calls', 'runtime_calls', 'decoder_calls',
                    'fixture_calls', 'original_intake_calls', 'old_validator_calls',
                    'ref_mutations', 'activation_calls']}})

write('api_binding.json', {
    'schema': 'p196-factored-elaboration-repair2-api-binding-v1',
    'parent_source_API': previous_peer,
    'adoption_scope': 'Unchanged statements, definitions, accepted imports and remaining proof bodies by the exact three-edit derivative; no accepted elaboration is inferred.',
    'lookup_definitional_equalities': [
        'nativeKey (.rc index a b) = Key.rc index.val.val a b',
        'nativeKey (.d a letter successor) = Key.d a letter.val successor'],
    'private_premise': 'entries = [(x, y)] -> (meaning (pick x y) <-> meaning fallback)',
    'accepted_route_theorem_reused_unchanged': 'IncomingProfile.Quotient.Table.route_singleton_eq',
    'source_derivation': pin('source_derivation.json'),
    'diagnostic_edit_mapping': pin('diagnostic_edit_mapping.json'),
    'ordered_endpoints': endpoints, 'source_only': True,
    'proof_calls': 0, 'original_calls': 0, 'execution_authorized': False})

(ROOT/'README.md').write_text('''# Factored lookup elaboration repair 2

This is an uncompiled source-only repair of the genuine failed 22,687-byte source. The new source is 22,937 bytes. Its four public endpoint statements, mathematical definitions, 87 accepted imports, 24 progress markers, and strict resource settings are unchanged.

The exact derivative has three replacements: parenthesize the private singleton callback equivalence; expose the local Rc equality before rewriting; expose the local d equality before rewriting. The first correction addresses two diagnostics, and each local equality correction addresses one diagnostic. The full prior source packet remains linked under `history/lookup_key_meaning_repair1_source`.

The latest original compiler call returned an error. All four error-generated axiom reports are rejected. The original log/decoder intake is permanently closed at 1/1, with no archive acquisition. This packet uses only published copies and retained metadata. It does not retry the failed source, run a compiler, or authorize an activation.

Independent source/API review is required before the new compile operations can be finalized. A genuinely new compile remains limited to 60 seconds, 8 GiB address space, one job and a 262144 KiB stack, with warnings fatal. All actual new compile/object/official fields are null. P196 remains unresolved.
''')
(ROOT/'proof_analysis.md').write_text('''# Local proof corrections

The compiler reported four ordinary elaboration diagnostics after emitting all 24 progress markers. Marker completion does not establish a successfully compiled module; the missing object and automatic error-generated `sorryAx` reports remain rejected.

The private helper must accept `entries = [(x, y)]` as an argument and then return the equivalence between the selected and fallback meanings. Parentheses now state exactly that implication. Its proof body and the caller using the accepted `route_singleton_eq` theorem remain unchanged.

The existing numeric-key theorem first changes each goal to an explicit `Key.rc` or `Key.d`. Its agreement premise still displays `nativeKey` on the left. Each repaired branch names the original agreement equality, definitionally exposes that one key in the local hypothesis, and rewrites with the resulting equality. No new premise, table reduction, allocator claim, assignment change, or whole-CNF correspondence is introduced.

These are source-level corrections justified by the published diagnostic contexts. Successful elaboration of the new bytes has not been observed. Root separately reported 16 preliminary delta checks over the local candidate; this packet does not replay those checks or claim their unpublished record as acceptance.
''')
write('metadata/preparation_history.json', {
    'schema': 'p196-factored-elaboration-repair2-preparation-history-v1',
    'source_edits_applied_before_packet_construction': True,
    'existing_three_edit_forward_inverse_result': pin('source_derivation.json'),
    'root_preliminary_delta_check_count_reported': 16,
    'root_preliminary_delta_checks_replayed': False,
    'root_preliminary_record_is_not_publication_acceptance': True,
    'metadata_inspection_incident': 'A display-only inspection initially treated decoded_inventory.json as an object; it is a 23-element list. The inspection stopped with AttributeError. No source or evidence body changed.',
    'old_validators_replayed': False, 'originals_reacquired': False})

# Preserve the entire accepted source history by exact existing Git identities.
old_rows = {r['path']: r for r in old_manifest['files']}
for name, local in [('source_manifest.json','reference/previous_source_manifest.json'),
                    ('review_request.json','reference/previous_source_review_request.json')]:
    old_rows[name] = {'path': name, **pin(local)}
history_rows = [{'path': HISTORY + '/' + name,
                 'sha256': row['sha256'], 'bytes': row['bytes'], 'git_blob': row['git_blob']}
                for name, row in sorted(old_rows.items())]

owned_paths = [
    'ProfileFactoredNumericCorrespondence.lean.txt','source_derivation.json','source_diff.patch',
    'dependency_inventory.json','endpoint_plan.json','declaration_progress_contract.json',
    'resource_limits.json','original_failure_binding.json','diagnostic_edit_mapping.json',
    'source_record.json','api_binding.json','README.md','proof_analysis.md',
    'metadata/preparation_history.json','prepare_source_packet.py',
    'reference/previous_source.lean.txt','reference/prior_source_API_review.json',
    'metadata/previous_math_commit.json','metadata/previous_math_owned_tree.json',
    'metadata/publication_parent_commit.json',
    *['original_failure/'+x for x in evidence]]
rows = [{'path': name, **pin(name)} for name in owned_paths] + history_rows
rows.sort(key=lambda x:x['path'])
manifest = {
    'schema': 'p196-factored-elaboration-repair2-source-manifest-v1',
    'status': 'SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_PENDING',
    'module': ep['module'], 'source': source, 'module_count': 1, 'endpoint_count': 4,
    'source_repair_index': 4, 'lookup_key_meaning_repair_index': 2,
    'accepted_dependency_modules': 87, 'prospective_total_module_closure': 88,
    'parent_commit': PARENT, 'mathematical_parent': OLD_COMMIT,
    'history_subtree': {'path': HISTORY, 'git_tree': OLD_TREE, 'files': len(history_rows)},
    'source_operation_count': 3, 'source_substitution_count': 3,
    'public_endpoint_statements_unchanged': True, 'all_87_import_rows_unchanged': True,
    'target_compiled': False, 'execution_authorized': False,
    'current_target_compiler_calls': 0, 'original_calls': 0, 'old_validator_calls': 0,
    'files': rows, 'manifest_and_request_excluded': True, 'P196': 'UNRESOLVED'}
write('source_manifest.json', manifest)

required = {
    'status': STATUS, 'repair_index': 4, 'lookup_key_meaning_repair_index': 2,
    'module': ep['module'], 'module_count': 1, 'endpoint_count': 4,
    'ordered_endpoints': endpoints,
    'source_sha256': source['sha256'], 'source_git_blob': source['git_blob'], 'source_bytes': source['bytes'],
    'previous_source_sha256': previous['sha256'], 'previous_source_bytes': previous['bytes'],
    'accepted_dependencies': 87, 'target_closure': 88,
    'accepted_dependency_modules': 87, 'prospective_total_module_closure': 88,
    **{name+'_sha256': pin(file)['sha256'] for name,file in [
        ('dependency_inventory','dependency_inventory.json'),('endpoint_plan','endpoint_plan.json'),
        ('source_derivation','source_derivation.json'),('declaration_progress_contract','declaration_progress_contract.json'),
        ('source_manifest','source_manifest.json'),('original_failure_binding','original_failure_binding.json')]},
    'all_endpoint_statements_unchanged': True, 'mathematical_definitions_unchanged': True,
    'original_87_import_rows_unchanged': True, 'later_source_from_marker07_byte_identical': True,
    'private_helper_parenthesization_corrected': True,
    'both_native_key_equalities_explicit_before_rewrite': True,
    'new_declarations': 0, 'new_imports': 0,
    'exact_operations': 3, 'exact_substitutions': 3, 'forward_exact': True, 'inverse_exact': True,
    'observed_failure_source_commit': failure['activation'],
    'observed_failure_run_id': failure['run_id'], 'observed_failure_job_id': failure['job_id'],
    'observed_failure_custody_commit': '410904548786f31e68ad4201ad032a3f7c1b7a42',
    'original_failure_verification_sha256': evidence['root_failure_verification.json']['sha256'],
    'original_failure_receipt_sha256': evidence['compiler_receipt.json']['sha256'],
    'original_failure_log_sha256': evidence['compiler_log.log']['sha256'],
    'original_intake_closed': True, 'original_log_requests': 1,
    'original_decoder_invocations': 1, 'original_artifact_reads': 0,
    'original_failure_status': 'COMPILER_ERROR', 'error_generated_sorryAx_reports_rejected': True,
    'progress_markers': 24, 'maximum_raw_progress_bytes': 1062,
    'resource_limits_unchanged': True, 'limits': limits,
    'same_witness_preserved': True, 'actual_numeric_interpretation_remains_required': True,
    'source_only': True, 'target_elaboration_verified': False, 'execution_authorized': False,
    **{k:0 for k in ['subject_calls','target_compiler_calls','accepted_import_compiles',
                    'old_proof_replays','original_intake_calls','decoder_calls','runtime_calls',
                    'fixture_calls','ref_mutations','old_validator_calls']}}
request = {
    'schema': 'p196-factored-elaboration-repair2-source-api-review-request-v1',
    'status': 'SOURCE_ONLY_READY_FOR_INDEPENDENT_REVIEW', 'requested_status': STATUS,
    'scope': 'Exactly three replacements addressing the four genuine ordinary elaboration diagnostics; unchanged endpoint statements and accepted import inventory.',
    'source_path': 'ProfileFactoredNumericCorrespondence.lean.txt', 'source': source,
    **{name:pin(file) for name,file in [
        ('source_record','source_record.json'),('source_manifest','source_manifest.json'),
        ('source_derivation','source_derivation.json'),('dependency_inventory','dependency_inventory.json'),
        ('endpoint_plan','endpoint_plan.json'),('declaration_progress_contract','declaration_progress_contract.json'),
        ('original_failure_binding','original_failure_binding.json'),('api_binding','api_binding.json')]},
    'parent_commit': PARENT, 'mathematical_parent': OLD_COMMIT,
    'prior_source_API': previous_peer,
    'required_review_fields': required, 'required_review_field_count': len(required),
    'source_commit_bound_by_immutable_publication': True,
    'actual_source_API_review': None, 'actual_compile_receipt': None,
    'actual_object': None, 'actual_official_acceptance': None,
    'required_next_gate': 'Independent source/API review, independently reviewed new-source operations, and Root-owned activation.',
    'execution_authorized': False, 'subject_calls': 0, 'original_intake_calls': 0, 'ref_mutations': 0}
write('review_request.json', request)

publication_rows = rows + [{'path':n, **pin(n)} for n in ['source_manifest.json','review_request.json']]
write('publication_descriptor.json', {
    'repository': 'taco-jpg/p196-algorithm', 'prefix': PREFIX,
    'parent_commit': PARENT, 'base_tree': PARENT_TREE,
    'history_tree': {'path':HISTORY,'sha':OLD_TREE},
    'rows': sorted(publication_rows,key=lambda r:r['path']),
    'local_current_paths': owned_paths+['source_manifest.json','review_request.json']})
print(json.dumps({'source':source,'request':pin('review_request.json'),
                  'manifest':pin('source_manifest.json'),'required_fields':len(required),
                  'history_files':len(history_rows),'current_files':len(owned_paths)+2,
                  'total_paths':len(publication_rows)},indent=2))
