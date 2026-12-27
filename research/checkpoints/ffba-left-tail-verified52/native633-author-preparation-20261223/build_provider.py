"""Author the inactive original632 provider by an exact executed632 delta."""
from common import *

old_spec_text = text(OLD / 'provider/copy631_spec.json')
old_spec = json.loads(old_spec_text)
old_source = text(OLD / 'provider/copy_original631_selected301.py')
inputs = {
    'core644.json': CORE_TEXT,
    'original632_acceptance.json': ACCEPTANCE_TEXT,
    'retained_artifact_metadata.json': text(INTAKE / 'artifacts_api.json'),
    'original632_target_plan.json': OLD_PLAN_TEXT,
    'prior_selected301_pairs.json': OLD_SELECTED_TEXT,
    'prior_copy631_spec.json': old_spec_text,
    'selected309_pairs.json': js(SELECTED),
    'historical_inventory_downloader.py': text(OLD / 'controls/historical_inventory_downloader.py'),
    'evidence/original_workflow.yml.txt': text(OLD / 'controls/workflow.template.yml.txt'),
    'evidence/original_run_new_targets.py.txt': text(OLD / 'controls/run_new_targets.py'),
    'evidence/original_restore_runtime36.py.txt': text(OLD / 'controls/restore_runtime36.py'),
    'evidence/original_candidate_binding.json': CANDIDATE_TEXT,
    'history/copy_original631_selected301.py': old_source,
    'adopted_peers/native632_cap_full_review.json': text(BASE / 'native632_cap_peer/review.json'),
    'adopted_peers/native632_root_gate.json': text(BASE / 'native632_root_peer/review.json'),
    'root_authority/ROOT_SCOPE.json': SCOPE_TEXT,
    'root_authority/accepted309_closure.json': CLOSURE_TEXT,
}
authorization = {
    'schema': 'p196-original632-exact-transport-authorization/v1',
    'status': 'INACTIVE_PREPARATION_ONLY_ROOT_ACTIVATION_REQUIRED',
    'authority': 'Root authorized fixed native633 continuation from the exact original632 artifact. Preserve the artifact-specific enclosing-size expansion rule, all member/type/path/copy checks and native guards. No acquisition or execution during preparation.',
    'artifact_id': ARTIFACT_ID, 'artifact_bytes': ARTIFACT_BYTES, 'artifact_sha256': ARTIFACT_SHA,
    'max_expanded_member_bytes': ARTIFACT_BYTES, 'max_members': 10000, 'proof_member_max_bytes': 67108864,
    'selected_pairs': 309, 'selected_pair_bytes': PAIR_BYTES, 'selected_member_bodies': 619,
    'selected_total_bytes': TOTAL_BYTES, 'proof_guards_unchanged': OLD_PLAN['resources'],
    'upload_only_rule': 'Advance only the existing exact enclosing-ZIP exclusion to the new provider destination; retain all copied inputs, runtime ZIP, controls, complete and partial evidence. No deletion.'}
inputs['transport_bound_authorization.json'] = js(authorization)
artifact = json.loads(inputs['retained_artifact_metadata.json'])['artifacts'][0]
require(artifact == INTAKE_SCOPE['original_artifact'] and artifact['id'] == ARTIFACT_ID and
        artifact['size_in_bytes'] == ARTIFACT_BYTES and artifact['digest'] == 'sha256:' + ARTIFACT_SHA,
        'Exact original632 artifact metadata')
runtime = copy.deepcopy(old_spec['auxiliary_runtime_archive'])
runtime['archive_suffix'] = RUNTIME_SUFFIX
runtime['original_absolute_path'] = '/home/runner/work/_temp/' + RUNTIME_SUFFIX
spec = {
    'schema': 'p196-original632-selected309-byte-provider-spec/v1', 'status': 'INACTIVE_METADATA_ONLY_NOT_EXECUTED',
    'artifact': {'id': ARTIFACT_ID, 'size_in_bytes': ARTIFACT_BYTES, 'sha256': ARTIFACT_SHA, 'workflow_run': artifact['workflow_run']},
    'authority': {'accepted_count': 644, 'core_sha256': CORE_SHA, 'accepted_publication': AUTHORITY_COMMIT},
    'original': {'run': ORIGINAL_RUN, 'job': ORIGINAL_JOB, 'attempt': 1, 'head': ORIGINAL_HEAD, 'tree': ORIGINAL_TREE,
        'original_log_acquisition': 'PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER',
        'acceptance_sha256': identity(ACCEPTANCE_TEXT)['sha256'], 'successful_prefix_ordinals': list(range(637, 645)),
        'failed_target_position': 9, 'no_failed_target_object_selected': True},
    'selected_pairs': 309, 'selected_source_object_members': 618, 'selected_pair_bytes': PAIR_BYTES,
    'selected_manifest': {'path': 'selected309_pairs.json', **identity(inputs['selected309_pairs.json'])},
    'selected_groups': {'ORIGINAL632_SELECTED301_INPUT': 301, 'ORIGINAL632_ACCEPTED_PREFIX_TARGET': 8},
    'auxiliary_runtime_archive': runtime, 'selected_total_bytes': TOTAL_BYTES, 'opened_member_body_limit': 619,
    'member_identity': {**copy.deepcopy(old_spec['member_identity']),
        'reviewed_work_roots': [MAIN_ROOT, RUNTIME_SUFFIX.rsplit('/', 1)[0]],
        'scope': 'Only618 exact accepted source/object bodies and one saved runtime ZIP body may be opened. No original log or other nested archive body is opened.'},
    'guards': {**copy.deepcopy(old_spec['guards']), 'max_archive_expanded_bytes': ARTIFACT_BYTES,
        'transport_disk_free_minimum_bytes': MINIMUM_FREE},
    'explicit_transport_bound_delta': {
        'prior_provider_sha256': identity(old_source)['sha256'],
        'prior_expanded_bytes': old_spec['guards']['max_archive_expanded_bytes'], 'new_expanded_bytes': ARTIFACT_BYTES,
        'new_bound_equals_exact_enclosing_artifact_bytes': True, 'executed_upload_compression_level': 0,
        'authority': authorization['authority'], 'authorization_file': 'transport_bound_authorization.json',
        'excluded_enclosing_original631_zip': {
            'archive_suffix': 'p196_native632_original631_copy301/P196_Original631_52021080606.zip',
            'expected_bytes': 974848941, 'excluded_by_executed_upload': True, 'body_open_or_extraction_allowed': False},
        'proof_guards': copy.deepcopy(old_spec['explicit_transport_bound_delta']['proof_guards'])},
    'input_pins': {name: identity(value) for name, value in inputs.items()},
}
spec_text = js(spec)
strings = {
    'p196_native631_two_zero_following_remaining': 'p196_native632_two_late_zero_remaining',
    'p196_native631_original630_copy300': 'p196_native632_original631_copy301',
    'P196_Original631_52021080606.zip': DOWNLOAD_NAME,
    'prior_selected300_pairs': 'prior_selected301_pairs', 'prior_copy630_spec': 'prior_copy631_spec',
    'ORIGINAL631_SELECTED300_INPUT': 'ORIGINAL632_SELECTED301_INPUT',
    'ORIGINAL631_ACCEPTED_PREFIX_TARGET': 'ORIGINAL632_ACCEPTED_PREFIX_TARGET',
    'selected301': 'selected309', 'Selected301': 'Selected309', 'SELECTED301': 'SELECTED309', 'Exact301': 'Exact309',
    'prior300': 'prior301', 'copy631': 'copy632', 'core636': 'core644',
    'original631': 'original632', 'Original631': 'Original632', 'ORIGINAL631': 'ORIGINAL632',
    'original630': 'original631', 'Original630': 'Original631', 'ORIGINAL630': 'ORIGINAL631',
    'Original18 plan scope': 'Original17 plan scope',
    'ACCEPTED_EXACT_ONE_ORIGINAL_PREFIX_BATCH_FAILED': 'ACCEPTED_EXACT_EIGHT_ORIGINAL_PREFIX_BATCH_FAILED',
    'Exact one appended tuple': 'Exact eight appended tuples',
    old_spec['authority']['core_sha256']: CORE_SHA,
    identity(old_spec_text)['sha256']: identity(spec_text)['sha256'],
    old_spec['artifact']['sha256']: ARTIFACT_SHA, old_spec['original']['head']: ORIGINAL_HEAD,
}
numbers = {
    17940148702: ARTIFACT_ID, 974848941: ARTIFACT_BYTES, 52021080606: ORIGINAL_RUN, 160845363268: ORIGINAL_JOB,
    635: 636, 636: 644, 300: 301, 301: 309, 602: 618, 603: 619,
    202850250: 203501013, 203501013: PAIR_BYTES, 763917591: TOTAL_BYTES, 18: 17, 88: 84,
}
source = integer_map(literal_map(old_source, strings), numbers)
context_edits = {
    'acceptance["accepted_ordinals"] == [644]': 'acceptance["accepted_ordinals"] == [637, 638, 639, 640, 641, 642, 643, 644]',
    'len(originals) == 1': 'len(originals) == 8',
    '[row["position"] for row in originals] == [1]': '[row["position"] for row in originals] == [1, 2, 3, 4, 5, 6, 7, 8]',
    'plan["targets"][:1]': 'plan["targets"][:8]',
    'acceptance["failed_target"]["position"] == 2': 'acceptance["failed_target"]["position"] == 9',
    '"ORIGINAL632_ACCEPTED_PREFIX_TARGET": 1': '"ORIGINAL632_ACCEPTED_PREFIX_TARGET": 8',
}
for before, after in context_edits.items():
    require(before in source, 'Context-specific literal exists: ' + before)
    source = source.replace(before, after)
require('core["pairs"][636:644]' in source and 'ordinal == 636 + origin["position"]' in source, 'Eight exact637-644 tuples')
for literal in ['RUNTIME_SUFFIX = "' + RUNTIME_SUFFIX + '"', 'MAIN_ROOT = "' + MAIN_ROOT + '"',
                'download = work / "' + DOWNLOAD_NAME + '"', 'plan["providers"][0]["id"] == "original631"']:
    require(literal in source, 'Exact historical token: ' + literal)
for name, value in inputs.items():
    put('provider/' + name, value)
put('provider/copy632_spec.json', spec_text)
put('provider/copy_original632_selected309.py', source)
put('provider/source_delta.json', {
    'schema': 'p196-native633-provider-whole-line-delta/v1', 'status': 'INACTIVE_STATIC_PREPARATION_ONLY',
    'baseline': {'commit': ORIGINAL_HEAD, 'source': identity(old_source)}, 'current': identity(source),
    'line_inverse': line_inverse(old_source, source), 'context_specific_eight_prefix_edits': context_edits,
    'actual_changes': 'Current644 authority and exact eight accepted original632 prefix inputs,309 selection, exact original632 artifact/layout, artifact-specific transport bounds and custody labels. Whole-batch False remains literal; copy/native control flow is unchanged.',
    'unchanged_utility_names': ['require', 'sha', 'encoded', 'file_sha', 'canonical_local', 'member_name', 'read_pinned_json', 'safe_error'],
    'runtime_source_suffix_is_historical_literal': RUNTIME_SUFFIX, 'subject_execution': False})
put('provider/README.md', '# Original632 selected309 byte provider\n\nInactive copy-only preparation for one exact original632 artifact. Restore309 accepted644 source/object pairs and one unchanged runtime ZIP, opening only619 selected bodies. Enclosing and total-expanded limits are997355313 bytes. Prefix/CRC discovery remains deferred to the authorized copy. No original log, nested enclosing archive, accepted proof or subject process was executed during preparation.\n')
print(js({'provider': identity(source), 'spec': identity(spec_text), 'selection': identity(inputs['selected309_pairs.json']),
          'changed_lines': len(line_inverse(old_source, source)['edits']), 'pairs': 309, 'proof_bytes': PAIR_BYTES, 'total_bytes': TOTAL_BYTES}))
