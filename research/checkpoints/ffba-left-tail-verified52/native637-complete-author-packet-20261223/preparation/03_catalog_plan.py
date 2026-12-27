from common import *

C = O / 'controls'
old = load(B / 'controls/target_plan.json')
scope = load(C / 'root_authority/ROOT_SCOPE.json')
spec = load(O / 'provider/copy636_spec.json')
other = load(O / 'provider614/copy614_spec.json')
core = load(I / 'core653.json')
closure = load(C / 'accepted319_closure.json')['pairs']
mainrows = load(O / 'provider/selected318_pairs.json')
raw614 = copy.deepcopy(core['pairs'][613])
ck('literal accepted614 tuple', all(raw614[k] == other['pair'][k] for k in ('module', 'imports', 'source_sha256', 'object_sha256')))
raw614.update(ordinal=614, provenance='ORIGINAL614_ACCEPTED_ORDINAL614', original_location='p196_native614_raw_target/lean')
for kind in ('source', 'object'):
    raw614[kind] = copy.deepcopy(other[kind])
    raw614[kind]['mode'] = '0444'
    raw614[kind]['mode_semantics'] = 'COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN'
ck('literal614 size', sum(raw614[k]['bytes'] for k in ('source', 'object')) == 404337)
catalog = {'schema': 'p196-native637-two-provider-exact319-catalog/v1',
    'historical_provider_authorities': {'original636': 653, 'original614': 648},
    'current_tuple_authority': {'accepted_count': 653, 'core_sha256': CORE_SHA},
    'union_pairs': 319, 'selected_pairs': 319, 'excluded_superset_modules': [],
    'providers': {'original636': mainrows, 'original614': [raw614]},
    'join_rule': 'Disjoint exact318 original636 outputs plus the unchanged accepted614 pair; compare every tuple to current653 before staging. Historical614 provider count648 is not the native authority.'}
catpin = put('controls/provider_catalog.json', catalog)
by = {r['module']: r for r in mainrows + [raw614]}
ck('exact319 no overlap', len(by) == 319 and len(mainrows) == 318)
for row in closure:
    ck('catalog current tuple ' + row['module'], all(by[row['module']][k] == row[k] for k in ('module', 'ordinal', 'imports', 'source_sha256', 'object_sha256')))
ck('exact319 proof bytes', sum(r[k]['bytes'] for r in by.values() for k in ('source', 'object')) == UNION_BYTES)
def input_manifest(section, provider_id, directory, python_files):
    folder = O / section
    manifest = {'schema': 'p196-native637-provider-input-manifest/v1', 'provider': provider_id,
        'packet_directory': directory,
        'files': [{'path': p.relative_to(folder).as_posix(), **pin(read(p))}
                  for p in sorted(folder.rglob('*')) if p.is_file() and p.name != 'SECTION_MANIFEST.json'],
        'python_asts': python_files, 'subject_imports_or_execution': False}
    return put('controls/provider_inputs/' + provider_id + '.json', manifest)
inp636 = input_manifest('provider', 'original636', PP, ['copy_original636_selected318.py', 'historical_inventory_downloader.py'])
inp614 = input_manifest('provider614', 'original614', AP, ['copy_original614_pair.py', 'historical_inventory_downloader.py'])
main = copy.deepcopy(old['providers'][0])
main.update(id='original636', packet_directory=PP, script='copy_original636_selected318.py',
    script_sha256=pin(read(O / 'provider/copy_original636_selected318.py'))['sha256'],
    receipt_file='copy636_receipt.json', members_file='selected318_members.json',
    members_sha256_field='selected318_manifest_sha256', pairs=318, bytes=PAIR_BYTES,
    runtime_archive=spec['auxiliary_runtime_archive'],
    input_manifest_file='provider_inputs/original636.json', input_manifest_sha256=inp636['sha256'],
    source_identity={**pin(read(O / 'provider/copy_original636_selected318.py')), 'publication': 'INACTIVE_CURRENT_SOURCE_ROOT_ACTIVATION_PENDING'})
main['receipt_expected'] = {
    'schema': 'p196-original636-selected318-byte-copy-receipt/v1', 'status': 'PASS_BYTE_COPY_ORIGINAL636_SELECTED318_AND_RUNTIME_ONLY',
    'provider_authority_count': 653, 'artifact_id': ARTIFACT_ID, 'artifact_run_id': ORIGINAL_RUN,
    'artifact_head': ORIGINAL_HEAD, 'expected_zip_sha256': ARTIFACT_SHA, 'actual_zip_sha256': ARTIFACT_SHA,
    'expected_zip_bytes': ARTIFACT_BYTES, 'core653_sha256': CORE_SHA,
    'copy_spec_sha256': pin(read(O / 'provider/copy636_spec.json'))['sha256'],
    'historical_downloader_sha256': pin(read(O / 'provider/historical_inventory_downloader.py'))['sha256'],
    'download_attempts': 1, 'download_status': 'DOWNLOADED_EXACT_ZIP', 'copied_pairs': 318,
    'copied_source_files': 318, 'copied_object_files': 318, 'copied_runtime_archives': 1,
    'selected_pair_bytes': PAIR_BYTES, 'selected_bytes': TOTAL_BYTES, 'opened_archive_member_bodies': 637,
    'archive_prefix_previously_observed': False, 'new_acceptance_claim': False,
    'original636_gate_or_intake_reexecuted': False, 'ready_for_new_proof_gate': False,
    'prior_authority_reused_without_reassessment': True}
main['peer'] = {'status': 'CURRENT_FULL_CONTROL_DELTA_PEER_REQUIRED_BEFORE_ROOT_ACTIVATION',
    'prior_full_native636_cap_peer': {'path': 'adopted_peers/native636_cap_review.json',
        **pin(read(C / 'adopted_peers/native636_cap_review.json')), 'checks': 6402,
        'full_code_findings': 26, 'executed_baseline': True},
    'prior_source_preserved': True, 'current_subject_review_recorded_outside_executable_plan': True}
secondary = {'id': 'original614', 'packet_directory': AP, 'commit': None,
    'script': 'copy_original614_pair.py', 'script_sha256': pin(read(O / 'provider614/copy_original614_pair.py'))['sha256'],
    'receipt_file': 'copy_receipt.json', 'members_file': 'selected614_members.json',
    'members_sha256_field': 'selected614_manifest_sha256', 'pairs': 1, 'bytes': 404337,
    'receipt_expected': {
        'schema': 'p196-original614-one-pair-byte-copy-receipt/v1', 'status': 'PASS_BYTE_COPY_ORIGINAL614_PAIR_ONLY',
        'provider_authority_count': 648, 'accepted_original_ordinal': 614, 'artifact_id': 17917252459,
        'artifact_run_id': 51961823804, 'artifact_head': '8a805dbaf1d1691e74715eb29d3ababb530b69e0',
        'expected_zip_sha256': other['artifact']['sha256'], 'actual_zip_sha256': other['artifact']['sha256'],
        'expected_zip_bytes': other['artifact']['size_in_bytes'], 'core648_sha256': other['authority']['sha256'],
        'copy_spec_sha256': pin(read(O / 'provider614/copy614_spec.json'))['sha256'],
        'original_acceptance_sha256': pin(read(O / 'provider614/original614_acceptance.json'))['sha256'],
        'executed614_workflow_sha256': pin(read(O / 'provider614/executed614_workflow.yml.txt'))['sha256'],
        'historical_downloader_sha256': pin(read(O / 'provider614/historical_inventory_downloader.py'))['sha256'],
        'download_attempts': 1, 'download_status': 'DOWNLOADED_EXACT_ZIP', 'copied_pairs': 1,
        'copied_source_files': 1, 'copied_object_files': 1, 'opened_archive_member_bodies': 2,
        'selected_bytes': 404337, 'archive_prefix_previously_observed': False, 'archive_modes_previously_observed': False,
        'then_current_catalog_comparison_required': True, 'new_acceptance_claim': False,
        'original614_gate_or_intake_reexecuted': False, 'ready_for_new_proof_gate': False,
        'prior_authority_reused_without_reassessment': True},
    'zero_counters': ['compiler_calls', 'checker_calls', 'old_intake_calls', 'acceptance_assessments', 'accepted_replays', 'original_evidence_mutations', 'original_log_reads'],
    'input_manifest_file': 'provider_inputs/original614.json', 'input_manifest_sha256': inp614['sha256'],
    'peer': {'status': 'COMPLETE_CAP505_PROVIDER_PEER_ADOPTED_LITERAL_SOURCE_AND_INPUTS',
        'path': 'adopted_peers/original614_cap505_review.json',
        **pin(read(C / 'adopted_peers/original614_cap505_review.json')), 'checks': 505, 'current_merge_consumer_review_required': True},
    'source_identity': pin(read(O / 'provider614/copy_original614_pair.py')),
    'runtime_output': False, 'current_authority_comparison': 653}
plan = copy.deepcopy(old)
plan['schema'] = 'p196-native637-ordered-new-target-plan/v1'
plan['status'] = 'INACTIVE_FIXED40_ROOT_REVIEW_AND_ACTIVATION_REQUIRED'
plan['accepted_catalog_unchanged'] = 653
plan['targets'] = load(O / 'preparation/new_target_records.json')
plan['authority'] = {'core_sha256': CORE_SHA, 'core_git_blob': pin(read(I / 'core653.json'))['git_blob'],
    'core_file_in_packet': 'core653.json', 'closure_file': 'accepted319_closure.json',
    'closure_git_blob': pin(read(C / 'accepted319_closure.json'))['git_blob'],
    'closure_sha256': pin(read(C / 'accepted319_closure.json'))['sha256'], 'closure_original_context': 653,
    'current653_tuple_identity_verified': True, 'accepted_pairs': 319, 'maximum_ordinal': 653,
    'current_native_acceptance_commit': BASE, 'current_native_acceptance_file': 'adopted_authority/current_native_acceptance.json',
    'current_native_acceptance_sha256': pin(read(I / 'acceptance.json'))['sha256'], 'current_assessment_reexecuted': False}
plan['providers'] = [main, secondary]
plan['provider_catalog'] = {'file': 'provider_catalog.json', 'sha256': catpin['sha256'], 'pairs': 319,
    'selected_pairs': 319, 'excluded_pairs': 0, 'selected_bytes': UNION_BYTES,
    'all_provider_output_bytes': UNION_BYTES + RUNTIME_BYTES,
    'coverage': {'original636': {'available': 318, 'selected': 318, 'pair_bytes': PAIR_BYTES, 'runtime_zip_bytes': RUNTIME_BYTES},
                 'original614': {'available': 1, 'selected': 1, 'pair_bytes': 404337, 'runtime_zip_bytes': 0}},
    'selection_rule': 'Exactly319 current653 tuples: all318 selected original636 inputs including admitted653 plus the literal accepted614 pair. No overlapping or extra module; runtime ZIP is separate and never a proof target.'}
plan['runtime']['transport'] = {'kind': 'ORIGINAL636_PROVIDER_SAVED_RUNTIME_ZIP', 'provider_id': 'original636',
    'archive_relative': main['runtime_archive']['relative'], 'transport_artifact_id': ARTIFACT_ID,
    'transport_zip_sha256': ARTIFACT_SHA, 'additional_downloads': 0}
plan['builder']['invocation_count'] = 40
plan['builder']['invocation_scope'] = 'Attempt the exact40 reviewed pending modules once in import order; stop on any failed or incomplete original. Every accepted module, including653 and614, is input-only.'
plan['paths'] = {'base_environment': 'RUNNER_TEMP', 'preflight_work_child': 'p196_native637_preflight',
    'provider_work_children': {'original636': 'p196_native637_original636_copy318', 'original614': 'p196_native637_original614_copy1'},
    'runtime_work_child': 'p196_native637_runtime36_restore', 'new_target_work_child': 'p196_native637_whole_ten_exclusion',
    'accepted_staging': 'lean', 'fresh_each': True, 'separate_provider_roots': True}
plan['activation_branch'] = BRANCH
plan['upload_only_exclusions'] = scope['upload_only_exclusions']
plan['result_rules'] = [
    'Copy only636 accepted proof bodies plus the saved runtime ZIP from original636; copy only the exact two614 proof bodies from its separately reviewed provider. All original consoles remain closed.',
    'Match both providers to current653, reject overlap/extras, and stage exact319 pairs. No accepted module is a compiler/checker target.',
    'Attempt exact40 pending targets with413 theorem bodies and242 audits in the retained reviewed order. Stop on the first failed or incomplete original.',
    'Keep full original results, receipts, source/object snapshots and partial evidence; no retry, automatic acceptance or catalog append.',
    'Rehash319 accepted inputs,40 sources, tools and all same-run verified predecessors before/after targets; bind both provider receipts and all copied bytes.',
    'Project full original result/receipt identities, plan/core/closure/catalog hashes, tools, post-binding flags and original_result.json SHA.',
    'Exclude only the two exact newly downloaded enclosing ZIP paths from upload; preserve upstream artifacts and every copied file, runtime ZIP, receipt, control and partial original evidence.',
    'No Window diagnostic, newer t9/t16 source, accepted replay or unconditional global P196 claim is added.']
plan['reuse_history'] = {'executed_baseline_candidate': ORIGINAL_HEAD,
    'baseline_plan_sha256': pin(read(B / 'controls/target_plan.json'))['sha256'],
    'current653_publication': BASE, 'successful_old_target_reused_without_replay': [653],
    'accepted614_separate_original_byte_provider': True, 'all_native_resources_literal': True,
    'complete_40_source_peers_adopted': True, 'historical_conditional653_plan_now_bound_to_actual_known653_tuple': True}
plan['scope_revision'] = {'old_targets': 1, 'old_audits': 8, 'old_inputs': 317, 'new_targets': 40,
    'new_theorem_bodies': 413, 'new_audits': 242, 'new_inputs': 319, 'proposed_parent': BASE,
    'root_scope_file': 'root_authority/ROOT_SCOPE.json', 'root_scope_sha256': pin(read(C / 'root_authority/ROOT_SCOPE.json'))['sha256'],
    'outside_fixed40_math_excluded': True}
ck('native resources literal', plan['resources'] == old['resources'])
ppin = put('controls/target_plan.json', plan)
put('controls/source_selection.json', {'schema': 'p196-native637-forty-source-selection/v1',
    'status': 'FULL_PEERS_ADOPTED_NATIVE_PENDING', 'accepted_count': 653, 'target_count': 40,
    'theorem_bodies': 413, 'audits': 242, 'source_bytes': sum(t['source_bytes'] for t in plan['targets']),
    'targets': plan['targets'], 'no_accepted_target': True, 'no_source_revision': True})
put('preparation/catalog_plan_author_checks.json', {'status': 'PASS_STATIC_ONLY', 'checks': checks,
    'plan': ppin, 'catalog': catpin, 'provider_input_manifests': {'original636': inp636, 'original614': inp614}, 'subject_execution': False})
print(json.dumps({'plan': ppin, 'catalog': catpin, 'checks': len(checks), 'providers': 2,
    'scope': [40, 413, 242, 319], 'subject_execution': False}, indent=2))
