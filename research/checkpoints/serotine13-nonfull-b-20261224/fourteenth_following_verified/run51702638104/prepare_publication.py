"""Prepare immutable evidence publication from an audited actual 7/13 run."""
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
assert pins['schema'] == 'p196-r13-fourteenth-center-continuation-v6'
assert pins['module_count'] == 7
assert sum(len(row['audited_endpoints']) for row in pins['modules']) == 13
assert len(pins['accepted_fourteenth_prefix_modules']) == 3
accepted = review['original_modules_accepted']
success = report['all_requested_module_gates_passed'] is True
assert success == (accepted == 7)
kind = 'fourteenth_following_verified' if success else 'fourteenth_following_failures'
prefix = 'research/checkpoints/serotine13-nonfull-b-20261224/' + kind + '/run' + str(a.run)
known = set()
for path in [
    'nonfull_b_fourteenth_remaining_run51700223923/publication_input.json',
    'nonfull_b_fourteenth_center_continuation_v6/ci/publication_input.json',
    'nonfull_b_fourteenth_center_continuation_release_v6/ci/publication_input.json',
]:
    known.update(row['git_blob'] for row in json.loads((work / path).read_text())['rows'])
summary = dict(
    status='ACTUAL_HOSTED_EVIDENCE_PRESERVED', original_aggregate_status=report['status'],
    original_run_id=a.run, original_source_commit=a.commit,
    newly_completed_module_interfaces=accepted,
    fresh_native_processes=report['native_processes_started'],
    fresh_compilations=report['proof_module_compilations'],
    fresh_official_replays=report['mathematical_module_replays'],
    fresh_imported_audits=report['imported_audit_compilations'],
    earlier_fourteenth_dependencies_reused=3, additional_completed_fourteenth_dependencies_reused=7,
    accepted_dependencies_repeated=0,
    original_failed_aggregate51700223923_preserved=True,
    completed_unused_v5_interfaces=3, completed_unused_v5_native_stages=0,
    original_failed_aggregate51696656971_preserved=True, original_failed_aggregate51693959393_preserved=True,
    original_failed_aggregate51691883935_preserved=True,
    original_missing_post_failed_audit_hash_caveat_preserved=True,
    p196_resolved=False, publication_native_processes=0, ref_mutations=0)
(root / 'publication_scope.json').write_text(json.dumps(summary, indent=2, sort_keys=True) + '\n')
(root / 'README.md').write_text('''# Actual fourteenth-history continuation evidence

This checkpoint preserves the complete original hosted artifact and its raw receipt, pins, source files, full-type audits, saved objects, native logs and independent data reviews. The original aggregate status and accepted subset are recorded in publication_scope.json and accepted_tuples.json. Failed stages remain failures.

The packet contains seven fresh module targets and thirteen full-type audits. Three already completed fourteenth interfaces are restored from the exact original failed run51693959393 without repeating compilation, replay or imported audits. The first of those dependencies retains its earlier compile/replay attribution to failed run51691883935; the original missing post-failed-audit hash remains absent in that earlier record.

Only the failed center-spec proof changes from the prior seven pending sources. Two parentheses group the entire Boolean conjunction before comparison with true. All three public theorem statements, executable definitions, and the full imported audit remain unchanged. Six other sources and their ten imported types are unchanged. Three genuinely completed modules from failed run51700223923 are preserved as prior results and are not required by this continuation, so none is restored or rerun. The exact remaining import closure also omits two unused prior research objects; all required accepted tuples retain their original identities.


The mathematics concerns correlated fourteenth predecessor histories, physical prefix obstructions, separately retained local controls, and conditional original196 width/time bounds. The requested actual-history interfaces retain the same canonical predecessors and full joins. Their sharp-frontier assumptions and all local-versus-actual196 distinctions remain explicit in the source. These results do not prove or disprove P196.

Evidence inspection and publication execute no Lean compiler or checker locally. Actual hosted native stages, previously accepted dependencies and any unreached pending modules are distinguished in the original records.
''')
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
    'runtime_reuse.py', 'prior_compile_replay.py', 'accepted_fourteenth_prefixes.py', 'memory_continuation.py', 'center_continuation.py',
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
