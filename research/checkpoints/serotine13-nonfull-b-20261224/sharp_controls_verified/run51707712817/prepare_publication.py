"""Prepare immutable evidence publication from an audited actual selective 11/48 run."""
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
assert pins['schema'] == 'p196-r13-sharp-continuation-v2'
assert pins['module_count'] == 11
assert sum(len(row['audited_endpoints']) for row in pins['modules']) == 48
assert len(pins['accepted_fourteenth_prefix_modules']) == 3
accepted = review['original_modules_accepted']
success = report['all_requested_module_gates_passed'] is True
assert 0 <= accepted <= 11
assert success == (accepted == 11)
kind = 'sharp_controls_verified' if success else 'sharp_controls_failures'
prefix = 'research/checkpoints/serotine13-nonfull-b-20261224/' + kind + '/run' + str(a.run)
known = set()
for path in [
    'nonfull_b_sharp_controls_run51705308456/publication_input.json',
    'nonfull_b_sharp_continuation_v2/ci/publication_input.json',
    'nonfull_b_sharp_continuation_release_v2/ci/publication_input.json',
]:
    known.update(row['git_blob'] for row in json.loads((work / path).read_text())['rows'])
summary = dict(
    status='ACTUAL_HOSTED_EVIDENCE_PRESERVED', original_aggregate_status=report['status'],
    original_run_id=a.run, original_source_commit=a.commit,
    newly_completed_module_interfaces=accepted,
    newly_completed_public_endpoints=sum(len(row['audited_endpoints']) for row in review['accepted_modules']),
    fresh_native_processes=report['native_processes_started'],
    fresh_compilations=report['proof_module_compilations'],
    fresh_official_replays=report['mathematical_module_replays'],
    fresh_imported_audits=report['imported_audit_compilations'],
    original_requested_modules=11, original_requested_public_endpoints=48,
    remaining_modules=11-accepted,
    remaining_public_endpoints=48-sum(len(row['audited_endpoints']) for row in review['accepted_modules']),
    accepted_prerequisite_closure=184, accepted_dependencies_repeated=0,
    original_failed_sharp_aggregate51705308456_preserved=True,
    accepted_from100_native_stages_repeated=0,
    original_failed_aggregates_preserved=True,
    original_missing_post_failed_audit_hash_caveat_preserved=True,
    p196_resolved=False, publication_native_processes=0, ref_mutations=0)
(root / 'publication_scope.json').write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
(root / 'README.md').write_text("""# Actual selective sharp-width continuation evidence

This checkpoint preserves the complete original hosted artifact and its raw receipt, pins, all frozen sources and full-type audits, saved objects and native logs. The actual aggregate and completed subset are recorded in publication_scope.json and accepted_tuples.json. Unreached or failed stages remain unaccepted. Data inspection and publication execute no Lean compiler or checker.

The native scope contains exactly eleven remaining modules and forty-eight full-type imported endpoints. The same accepted From100 object from the original failed run51705308456 is reused, with all three original native stages attributed to that earlier run. No accepted dependency is compiled, replayed or audited again.

Time113 has only the three independently reviewed list-membership normalizations matching its original actual diagnostic. Time119 has only the reviewed analogous normalization at one previously unattempted site, explicitly labelled a predictive correction. All forty-eight theorem statements and full imported audits, nine other source files, runtime safeguards and the native verification loop are retained unchanged. The exact184 prerequisite identities preserve all prior failures and historical evidence caveats.

The statements concern conditional original196 width/time bounds, physically complete predecessor restrictions and separately retained ordinary controls and finite-core specifications. Their exact hypotheses remain in the complete source and imported type audits. No checkpoint here is a proof or disproof of P196, a whole-project acceptance claim or an unconditional claim excluding a retained control.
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
    'runtime_reuse.py', 'prior_compile_replay.py', 'accepted_fourteenth_prefixes.py', 'memory_continuation.py', 'center_continuation.py', 'sharp_context.py', 'sharp_continuation.py',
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
names += ['evidence/frozen_packet/' + identity['path']
          for identity in pins['prior_sharp_failure']['files'].values()]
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
