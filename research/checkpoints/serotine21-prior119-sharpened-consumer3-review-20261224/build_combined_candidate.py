#!/usr/bin/env python3
"""Package frozen source reviews and coordination metadata; no proof execution."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
BATCH = ROOT.parent
BASE_COMMIT = 'bc5679e4b2d95eb608a7912b3373d0d502e73b09'
BASE_TREE = '42a360dcad643d3d55e3e4122c3a3979a0650db5'
PREFIX = 'research/checkpoints/serotine21-prior119-sharpened-consumer3-review-20261224'

def identity(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def read_json(rel, pin=None):
    b = (ROOT / rel).read_bytes()
    if pin:
        assert identity(b)['sha256'] == pin, rel
    return json.loads(b), {'path': rel, **identity(b)}

def write_json(rel, value):
    b = (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()
    p = ROOT / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(b)
    return {'path': rel, **identity(b)}

def copy_exact(source, rel, pin=None):
    b = source.read_bytes()
    if pin:
        assert identity(b)['sha256'] == pin
    p = ROOT / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(b)
    return {'path': rel, **identity(b)}

def main():
    can, can_id = read_json('canonical_actual_review/canonical_actual_review.json', 'b931adec27b10a7821d6ccad0a075e048f4f4b65e91654352a74da3870206869')
    hit, hit_id = read_json('firsthit_review/firsthit_review.json', 'b1a53f3347ae87b72947f9a331b9ba7e96081a78c8afafe4797b9d76dfd2ba7f')
    scope, scope_id = read_json('root_scope_review.json', '5ecdb89ed8220a2f8f9a4b2eec001daaf24e751452fabb8236af5d4cc748805b')
    intake, intake_id = read_json('source_inputs/intake_manifest.json', '368aac0a6290caafe8ce85f72a5703fcf9621680618678e176a09cb68c21f616')
    status, status_id = read_json('source_inputs/STATUS.json')
    comparison, comparison_id = read_json('firsthit_review/type_comparison.json')
    assert can['status'] == 'SOURCE_API_PASS_NATIVE_PENDING'
    assert hit['status'] == 'PASS_SELECTED_FIRSTHIT_SOURCE_API_ONLY_ALL_NATIVE_PENDING'
    assert scope['status'] == 'SOURCE_SCOPE_REVIEW_PASS_NATIVE_PENDING'
    assert can['scope']['reviewed_endpoint_count'] == 2 and hit['reviewed_endpoint_count'] == 1
    assert comparison['checks']['new_example_conjuncts'] == 14
    assert comparison['checks']['original_example_conjuncts'] == 13
    endpoints = can['scope']['reviewed_public_endpoints'] + [hit['reviewed_endpoint']]
    assert endpoints == [status['module'] + '.' + n for n in status['public_endpoints']]
    for f in intake['files']:
        b = (ROOT / 'source_inputs' / f['path']).read_bytes()
        assert identity(b)['sha256'] == f['sha256']
    exported, exported_id = read_json('canonical_actual_review/exported_types.json', '7cfc88e4913c6a7c6cd21325c9047048c263dcaec4e77d7bbf3fcbd5f510a9b2')
    script_data = (ROOT/'canonical_actual_review/check_exported_types.py').read_bytes()
    assert identity(script_data)['sha256'] == 'c4c00e732ab9bf7548daf1f6c43c1e5001ac0e7771f3543aa580638ed67fbb54'
    script_id = {'path': 'canonical_actual_review/check_exported_types.py', **identity(script_data)}
    expectation_id = copy_exact(BATCH/'prior119_native5_review/expectation.json', 'coordination/native5_expectation_original.json', '591fe8dd9ffb9f70607eecca4d279559fcb7d0db4191ead3755c498165ac39d3')
    stopped_id = copy_exact(BATCH/'prior119_consumer/api_inputs/API_HANDOFF.json', 'coordination/stopped_caller_API_HANDOFF.json', '3ef930ad668b56073b57ed2f0c6d69cfb02948543d3c39e036977b8c52f357b9')
    state = json.loads((BATCH/'root_continuation_20261224/RUN_STATE.json').read_text())
    assert state['current_assigned_work']['task_name'] == 'p196-r21-prior119-sharpened-consumer3-source-review'
    assert state['current_native_status']['prior5']['run_id'] == 51680249835
    transfer_id = write_json('coordination/native5_transfer.json', {
      'status': 'PARTIAL_PREPARATION_TRANSFERRED4569_NO_FULL_CONTROL_REVIEW',
      'original_expectation': expectation_id,
      'disposition': state['transferred_work']['native5_control_review'],
      'actual_owner_route': state['current_native_status']['prior5'],
      'qualification': 'Original expectation is retained byte-exact as partial preparation. Root21 released the overlapping control claim; no full control review or PASS by21 exists.'})
    native_status_id = write_json('coordination/current_native_status.json', state['current_native_status'])
    failure = dict(state['owner_currentconsumer10'])
    failure.update({
      'original_run_url': 'https://github.com/taco-jpg/p196-algorithm/actions/runs/51678466009',
      'original_job_url': 'https://github.com/taco-jpg/p196-algorithm/actions/runs/51678466009/job/159747784957',
      'failed_source_bytes': 6805,
      'failed_source_git_blob': 'e303322f7fd45853868e92ac77df027299c24b66',
      'failed_source_url': 'https://github.com/taco-jpg/p196-algorithm/blob/c6efd9326e06fa8deb3a9142b9ded727c92b08fb/lean/P196/Actual196NongrowthAdjacency/OuterElevenMixedNineEarlierWitness.lean',
      'artifact_metadata_from_parent': {'id': 17804919653, 'bytes': 1578768,
        'upload_sha256': '76604384bf16078b5f8b38a8223fe1288a8e566ea131072bff20c19402277d94',
        'downloaded_by21': False},
      'failed_endpoint': 'realized_with_earlier_predecessor', 'failed_output_contains_sorryAx': True,
      'repair_full_source_sha256': None, 'repair_source_path_intaken': None,
      'repair_identity_qualification': 'Commit, source prefix75d7214d and6940B were reported by owner95; full repaired source hash/path were not intaken. No full identity is invented.',
      'root21_unapplied_suggestion': 'simp only [he]',
      'job_log_copied': False,
    })
    failure_id = write_json('coordination/currentconsumer10_failure_and_repair.json', failure)
    continuation = []
    for name in ['RUN_CONTINUATION.md', 'RUN_STATE.json']:
        continuation.append(copy_exact(BATCH/'root_continuation_20261224'/name, 'continuation/'+name))
    source = next(f for f in intake['files'] if f['path'] == 'sources/OuterElevenNineActualSecondCorrelations.lean.txt')
    audit = next(f for f in intake['files'] if f['path'] == 'sources/ImportedAudit.lean.txt')
    source = {**source, 'original_packet_relative_path': source['path'], 'path': 'source_inputs/' + source['path']}
    audit = {**audit, 'original_packet_relative_path': audit['path'], 'path': 'source_inputs/' + audit['path']}
    summary = {
      'schema': 'p196-r21-prior119-sharpened-consumer3-combined-source-review-v1',
      'status': 'SOURCE_API_PASS_NATIVE_PENDING',
      'publication_status': 'SOURCE_REVIEW_CHECKPOINT',
      'source_owner': 'researcher95', 'native_owner_and_sole_actual_collector': 'researcher95 verification_access',
      'source_commit': 'a4037654fbf5cdd1e1071375f134c1ef74f01fbe',
      'source_prefix': intake['source_prefix'],
      'module': status['module'], 'public_endpoint_count': 3, 'endpoint_names': endpoints,
      'source': source, 'fully_expanded_imported_audit': audit,
      'component_reports': {'canonical_actual2': can_id, 'selected_firsthit1': hit_id, 'root_scope': scope_id},
      'full_type_evidence': {'canonical_actual_exported_types': exported_id,
                             'comparison_script': script_id,
                             'firsthit_complete_types': hit_id,
                             'firsthit_binder_and_conjunction_comparison': comparison_id},
      'source_review_findings': {
        'same_original_rows_widths_and_carry_clocks': True,
        'generic100_retains_both_second_triples': scope['unchanged_generic_second_triples_100'],
        'actual_time_guard': '8 <= t; U is the SAME canonical row at t-6 >= 2.',
        'removed_actual_second_case': scope['removed_actual_second_triple'],
        'retained_actual_second_triples': scope['retained_actual_second_triples'],
        'old_Earlier119Clock_retained_as_first_conjunct': True,
        'firsthit_supplied_premise_types_unchanged': 12,
        'firsthit_original_fields_retained': 13,
        'expanded_firsthit_audit_conjuncts': 14,
        'additional_result': 'One conditional sharpened conclusion; the original Complete119FirstHit record remains intact.',
        'incoming_gW_reidentified_as_postgrowth_eL': False,
        'sufficiency_realization_or_global_branch_deletion': False,
        'source_corrections_required': [],
      },
      'source_packet_intake': intake_id,
      'reused_input_policy': {
        'wrapper3_review_commit': BASE_COMMIT,
        'wrapper3_review_prefix': 'research/checkpoints/serotine21-prior119-wrapper3-review-20261224',
        'prior_wrapper_source_commit': '6a917a6c490a4d2b7d25eab24fd90975665f0124',
        'generic_correlation_ancestry_source_commit': 'dc68a25898e29ec87a9d70f3432336c0288ac784',
        'dependency_identities': intake['reused_dependencies'],
        'upstream_later5_source_review_owner': 'researcher118',
        'upstream_proofs_re_reviewed': False,
        'large_old_inputs_rearchived': False,
        'original_a403_provider_snapshots_preserved': True,
      },
      'historical_and_current_native_status': {
        'historical_component_reports': 'The exact reports retain their earlier UNCOMPILED labels as historical snapshots; no report bytes were edited.',
        'current_owner_update': native_status_id,
        'prior5': 'CI_SUCCESS_RECEIPT_REVIEW_PENDING on run51680249835/job159753678218; original receipts/full outcome not intaken by21, with NO_ACCEPTANCE inferred.',
        'later5': 'UNCOMPILED; execution packet UNFROZEN.',
        'consumer3': 'UNCOMPILED; execution packet UNFROZEN.',
        'new_theorem_acceptance': 0,
      },
      'coordination': {'native5_partial_preparation_and_transfer': transfer_id,
                       'stopped_caller_intake': stopped_id,
                       'separate_currentconsumer10_failure_repair': failure_id,
                       'continuation_files': continuation},
      'publication_plan': {'parent_commit': BASE_COMMIT, 'base_tree': BASE_TREE, 'prefix': PREFIX,
                           'additional_parents': [], 'ref_or_main_registry_workflow_changes': False},
      'activity': {'native_calls': 0, 'review_scripts_reexecuted_by_packaging': 0,
                   'proof_source_edits': 0, 'new_proof_or_control_implementation': False,
                   'remote_operations_by_packaging': 0, 'accepted_object_operations': 0},
      'P196_verdict': None,
    }
    summary_id = write_json('COMBINED_REVIEW.json', summary)
    readme = '''# Sharpened prior119 consumer3 — combined source review

**All three new endpoints PASS source/API review. Zero new native theorem acceptance is claimed.** This SOURCE_API_PASS_NATIVE_PENDING checkpoint preserves the exact researcher95 source packet at `a4037654fbf5cdd1e1071375f134c1ef74f01fbe`: module `P196.Actual196NongrowthAdjacency.OuterElevenNineActualSecondCorrelations`, source11064B/SHA`f224e048…`, fully expanded audit10299B/SHA`4a41f067…`.

The canonical/actual2 report is `b931adec…`; selected FirstHit1 is `b1a53f33…`; the separate root scope review is `5ecdb89e…`. Original reports, complete types, comparison scripts, source/audit bytes, argument, dependency record, 和 provider snapshots remain unchanged. `COMBINED_REVIEW.json` gives full identities; `FILE_MANIFEST.json` covers every payload.

## Reviewed mathematical scope

The generic canonical result retains both `100` second triples `(7,9,9)` 和 `(16,9,9)`. The actual196 result requires `8 ≤ t`, so the same U row at `t−6` satisfies the existing two-step ancestry guard. It removes only actual `100/(16,9,9)`, retaining these seven necessary alternatives:

| Clock | Retained actual second triples |
| --- | --- |
| `000` | `(4,9,9)`, `(7,14,9)`, `(8,17,14)` |
| `010` | `(2,4,9)`, `(6,13,9)`, `(9,18,14)` |
| `100` | `(7,9,9)` |

Original clocks, outer coefficients, physical widths, 和 canonical rows remain intact. `Earlier119SharpenedSecondClock` retains the complete old `Earlier119Clock`. The selected first-hit endpoint keeps all12 original premise types 和 the complete13-field `Complete119FirstHit` record. Its expanded audit has14 conjuncts: the old13 plus one conditional sharpened conclusion. Incoming `g,W` remains distinct in the specification from postgrowth `e,L`. No sufficiency, realization, or deletion of the whole119 branch is claimed.

## Current versus historical native status

The component reports preserve their earlier UNCOMPILED labels byte-exact. Parent's22:45UTC actual run/jobs observation records **prior119 native5 CI_SUCCESS_RECEIPT_REVIEW_PENDING**, run51680249835/job159753678218 on execution commit`b6dffb96c4c740c9e3ab6d3b01c48106ecf7e4b2`, completed SUCCESS at22:44:20UTC with all job steps successful. Original receipts/full outcome have not been intaken by21. Original six source/audit pins remain6a917; owner reports186 original accepted dependencies,3 new modules/5 endpoints,0 old-native calls. **No native5 theorem acceptance is inferred.** Researcher95 `verification_access` remains the sole actual collector; this packet does not independently consume controls or outcome.

Later correlation2/ancestry3 和 this new consumer3 remain UNCOMPILED, with their execution packets UNFROZEN. Researcher118 owns the upstream later5 source review. References to `bc5679e4…` 和 `dc68a258…` preserve old evidence without archiving old large inputs again.

## Coordination retained

The native5 expectation is preserved only as partial preparation. Root21's overlapping control claim was **BLOCKED / TRANSFERRED4569** after4554: **NO_FULL_CONTROL_REVIEW**, no frozen controller fetched, 和 no PASS by21. Owner95 retains the single route 和 existing internal reviewer. The stopped candidate-caller API handoff preserves the owner4492 boundary without adding a proof.

Separate currentconsumer10 run51678466009/job159747784957 failed at line87 of immutable head`c6efd9326e06fa8deb3a9142b9ded727c92b08fb`; its failed target contains`sorryAx` 和 is not accepted. Metadata references the original run/source/artifact without copying the large job log. Owner repair`7c460c07…` uses a case split; reported source prefix`75d7214d`/6940B is still pending its rerun after the current prior5 gate. The full repair source hash/path was not intaken. Root21 suggestion4534 was not applied. A parent-observed temporal-stage3 pass is retained as a partial observation, without broader acceptance.

`continuation/` records active frontier ledger fence3 和 consumer3 review fence1, both parent-renewed22:37:46→22:52:46UTC. Completed review4450/native4 handoff4293 和 transferred native5 claim must not be reclaimed.

This is a **SOURCE_API_PASS_NATIVE_PENDING source-review checkpoint**, based on parent`bc5679e4b2d95eb608a7912b3373d0d502e73b09` / tree`42a360dcad643d3d55e3e4122c3a3979a0650db5`. No new native, proof/control implementation, ref/main/registry/workflow operation, accepted-object operation, or private session/token material is introduced. P196 remains unresolved.
'''
    (ROOT/'README.md').write_text(readme)
    files = []
    for p in sorted(ROOT.rglob('*')):
        if not p.is_file() or p.name == 'FILE_MANIFEST.json' or '__pycache__' in p.parts:
            continue
        assert p.suffix not in {'.olean', '.ilean', '.zip', '.gz', '.xz', '.log'}
        b = p.read_bytes()
        b.decode('utf-8')
        files.append({'path': str(p.relative_to(ROOT)), **identity(b)})
    manifest_id = write_json('FILE_MANIFEST.json', {
      'schema': 'p196-r21-prior119-consumer3-combined-source-review-file-manifest-v1',
      'status': 'SOURCE_API_PASS_NATIVE_PENDING',
      'summary': summary_id, 'files': files, 'payload_files_excluding_manifest': len(files),
      'payload_bytes_excluding_manifest': sum(f['bytes'] for f in files),
      'publication_authorized': True,
    })
    print(json.dumps({'summary': summary_id, 'manifest': manifest_id,
                      'payload_files': len(files), 'payload_bytes': sum(f['bytes'] for f in files),
                      'native_acceptance_claimed': False, 'prior5': 'CI_SUCCESS_RECEIPT_REVIEW_PENDING_NO_ACCEPTANCE',
                      'later5_consumer3': 'UNCOMPILED_EXECUTION_PACKETS_UNFROZEN'}))

if __name__ == '__main__':
    main()
