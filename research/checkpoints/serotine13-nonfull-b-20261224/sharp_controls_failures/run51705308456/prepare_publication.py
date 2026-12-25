"""Prepare immutable evidence publication from an audited actual 12/50 run."""
from pathlib import Path
import argparse
import hashlib
import json

ap = argparse.ArgumentParser()
ap.add_argument('--directory', required=True)
ap.add_argument('--commit', required=True)
ap.add_argument('--tree', required=True)
ap.add_argument('--run', required=True, type=int)
a = ap.parse_args()
root = Path(a.directory).resolve()
work = Path('/workspace/scratch/4b38b451f007')
sha = lambda raw: hashlib.sha256(raw).hexdigest()
report = json.loads((root / 'evidence/receipt.json').read_text())
pins = json.loads((root / 'evidence/pins.json').read_text())
review = json.loads((root / 'evidence_review.json').read_text())
assert review['status'] == 'ORIGINAL_NATIVE_EVIDENCE_AUDIT_PASSED'
assert review['original_run_id'] == a.run and review['new_native_processes'] == 0
assert report['workflow_commit'] == a.commit
assert pins['schema'] == 'p196-r13-sharp-controls-v1'
assert pins['module_count'] == 12
assert sum(len(row['audited_endpoints']) for row in pins['modules']) == 50
assert len(pins['accepted_fourteenth_prefix_modules']) == 3
accepted = review['original_modules_accepted']
success = report['all_requested_module_gates_passed'] is True
assert not success and accepted == 1
assert success == (accepted == 12)
kind = 'sharp_controls_verified' if success else 'sharp_controls_failures'
prefix = 'research/checkpoints/serotine13-nonfull-b-20261224/' + kind + '/run' + str(a.run)
known = set()
for path in [
    'nonfull_b_fourteenth_center_run51702638104/publication_input.json',
    'nonfull_b_sharp_controls_v1/ci/publication_input.json',
    'nonfull_b_sharp_controls_release_v1/ci/publication_input.json',
]:
    known.update(row['git_blob'] for row in json.loads((work / path).read_text())['rows'])
summary = dict(
    status='ACTUAL_HOSTED_PARTIAL_EVIDENCE_PRESERVED', original_aggregate_status=report['status'],
    original_run_id=a.run, original_source_commit=a.commit,
    newly_completed_module_interfaces=accepted, newly_completed_public_endpoints=2,
    fresh_native_processes=report['native_processes_started'],
    fresh_compilations=report['proof_module_compilations'],
    fresh_official_replays=report['mathematical_module_replays'],
    fresh_imported_audits=report['imported_audit_compilations'],
    original_requested_modules=12, original_requested_public_endpoints=50,
    failed_module='P196Research13.BOriginalTime113',
    failed_log_sha256='627170a8c1b60be3953f0a10efd836e84190273624c96c09acedc21653962120',
    failed_diagnostic_sorryAx_not_accepted=True,
    remaining_modules=11, remaining_public_endpoints=48,
    accepted_prerequisite_closure=183, accepted_dependencies_repeated=0,
    original_failed_aggregates_preserved=True,
    original_missing_post_failed_audit_hash_caveat_preserved=True,
    p196_resolved=False, publication_native_processes=0, ref_mutations=0)
(root / 'publication_scope.json').write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
(root / 'README.md').write_text("""# Actual sharp-width continuation: accepted From100 result and retained failure

This checkpoint preserves the complete original artifact from run51705308456 at be7afc82b3140a1742ed58f67edf11231b4c1ec1, including its raw FAILED receipt, pins, all frozen sources and full-type audits, native logs, and saved accepted object. Data inspection and publication run no Lean compiler or checker.

P196Research13.BOriginalFrom100WidthBounds genuinely passed strict compilation, official replay of the same object, and its imported two-endpoint full-type audit. Its source is 1014a6c13e5f356cd05bb7e772de8fe8f810fee9900f915c399389805d2c6d4f; its 1013688-byte object is 8dc74fba4e28f8bfb4750f571ff7b068417c2f39f2c2ec756019ebb6c22d5039. The endpoints are numeric196_from100_terminal_width_bounds and actual_delta_one_from100_time_window. Their original canonical-history and frontier assumptions remain exactly those in the source.

The second module, P196Research13.BOriginalTime113, failed compilation at three uses of list-membership simplification: residual membership in the empty list remained in a disjunction, while an equality or shorter disjunction was required. Its raw compiler diagnostic is preserved unchanged. The failed compiler printed sorryAx in failed declarations; those declarations and that module are explicitly not accepted. No replay or imported audit was attempted for Time113. Eleven modules and forty-eight public endpoints therefore remain unaccepted in this packet.

All 183 previously accepted prerequisite identities were reused without native repetition. Earlier failed aggregates, original stage attribution, and the missing post-failed-audit object hash in the historical Profiles record remain unchanged. Root and controller data reviews independently verify original bytes, commands, logs, and the accepted From100 pair. These conditional width/time bounds do not prove or disprove P196.
""")
artifact = review['artifact_pin']['artifact_id']
names = [
    'README.md', 'publication_scope.json', 'artifact' + str(artifact) + '.zip',
    'run_metadata.json', 'jobs_metadata.json', 'artifact_metadata.json', 'workflow_job.log',
    'initial_run_metadata.json', 'initial_jobs_metadata.json', 'extraction_receipt.json',
    'evidence_review.json', 'accepted_tuples.json', 'audit_actual_run.py',
    'intake_actual_artifact.py', 'prepare_publication.py',
    'data_audit.stdout', 'data_audit.stderr', 'data_audit_execution.json',
    'evidence/receipt.json', 'evidence/pins.json', 'evidence/packet_intake.json',
]
names += ['evidence/frozen_packet/' + name for name in [
    'runner.py', 'accepted_objects.py', 'accepted_research.py', 'accepted_phase.py',
    'runtime_reuse.py', 'prior_compile_replay.py', 'accepted_fourteenth_prefixes.py', 'memory_continuation.py', 'center_continuation.py', 'sharp_context.py',
]]
for row in pins['modules']:
    names += ['evidence/frozen_packet/' + row['source_file'],
              'evidence/frozen_packet/' + row['audit_file']]
for dirname in ['evidence/logs', 'evidence/candidate_objects']:
    names += [str(path.relative_to(root)) for path in sorted((root / dirname).rglob('*')) if path.is_file()]
names += ['evidence/frozen_packet/' + identity['path']
          for identity in pins['prior_control_failure']['files'].values()]
names += ['evidence/frozen_packet/' + identity['path']
          for identity in pins['prior_memory_failure']['files'].values()]
names += ['evidence/frozen_packet/' + identity['path']
          for identity in pins['prior_center_failure']['files'].values()]
names += ['evidence/frozen_packet/' + identity['path']
          for identity in pins['prior_history_acceptance']['files'].values()]
names += [str(path.relative_to(root)) for path in sorted(root.glob('root*review*')) if path.is_file()]
assert len(names) == len(set(names))
rows = []
for name in names:
    path = root / name
    raw = path.read_bytes()
    blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    row = dict(path=prefix + '/' + name, relative_path=name, local=str(path), bytes=len(raw),
               sha256=sha(raw), git_blob=blob)
    if blob in known:
        row['encoding'] = 'existing_git_blob'
    elif name.endswith(('.zip', '.olean')):
        row['encoding'] = 'base64'
    else:
        row.update(encoding='utf-8', content=raw.decode())
    rows.append(row)
result = dict(repository='taco-jpg/p196-algorithm', prefix=prefix,
    parent_sha=a.commit, base_tree_sha=a.tree,
    status='GENUINE_ACTUAL_HOSTED_EVIDENCE_ONLY', original_aggregate_status=report['status'],
    accepted_modules=accepted, original_native_processes=report['native_processes_started'],
    new_native_processes=0, ref_mutations=0, rows=rows)
(root / 'publication_input.json').write_text(json.dumps(result, sort_keys=True) + '\n')
print(json.dumps(dict(rows=len(rows), input_bytes=(root / 'publication_input.json').stat().st_size,
    binary_rows=sum(row['encoding'] == 'base64' for row in rows),
    binary_bytes=sum(row['bytes'] for row in rows if row['encoding'] == 'base64'),
    original_status=report['status'], accepted_modules=accepted)))
