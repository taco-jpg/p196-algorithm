"""Publish actual evidence only after its genuine data audit passes."""
from pathlib import Path
import hashlib, json

ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
sha = lambda data: hashlib.sha256(data).hexdigest()
report = json.loads((ROOT / 'evidence/receipt.json').read_text())
pins = json.loads((ROOT / 'evidence/pins.json').read_text())
review = json.loads((ROOT / 'evidence_review.json').read_text())
assert review['status'] == 'ORIGINAL_NATIVE_EVIDENCE_AUDIT_PASSED'
assert review['original_run_id'] == 51693959393 and review['new_native_processes'] == 0
assert report['workflow_commit'] == '719b265f3b41366ca11309c28ad88d79f6f8683b'
assert pins['module_count'] == 21 and sum(len(r['audited_endpoints']) for r in pins['modules']) == 43
accepted = review['original_modules_accepted']
success = report['all_requested_module_gates_passed'] is True
assert success == (accepted == 21)
kind = 'fourteenth_following_verified' if success else 'fourteenth_following_failures'
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/' + kind + '/run51693959393'
known = set()
for path in ['nonfull_b_fourteenth_provenance_run51691883935/publication_input.json',
    'nonfull_b_fourteenth_audit_continuation_v3/ci/publication_input.json',
    'nonfull_b_fourteenth_audit_continuation_release_v3/ci/publication_input.json']:
    known.update(row['git_blob'] for row in json.loads((WORK / path).read_text())['rows'])
summary = dict(status='ACTUAL_HOSTED_EVIDENCE_PRESERVED', original_aggregate_status=report['status'],
    original_run_id=51693959393, original_source_commit=report['workflow_commit'],
    newly_completed_module_interfaces=accepted, fresh_native_processes=report['native_processes_started'],
    fresh_compilations=report['proof_module_compilations'], fresh_official_replays=report['mathematical_module_replays'],
    fresh_imported_audits=report['imported_audit_compilations'],
    historical_compilations_reused=report['partial_compilations_reused'],
    historical_replays_reused=report['partial_replays_reused'],
    accepted_dependencies_repeated=0, p196_resolved=False,
    original_failure51691883935_preserved=True,
    original_missing_post_failed_audit_hash_caveat_preserved=True,
    publication_native_processes=0, ref_mutations=0)
(ROOT / 'publication_scope.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
(ROOT / 'README.md').write_text('''# Actual fourteenth-history selective verification evidence

This checkpoint preserves the complete original hosted artifact and its genuine raw receipt, pins, source files, full-type audits, saved objects, native logs and independent data reviews. The original aggregate status and accepted subset are recorded in publication_scope.json and accepted_tuples.json; no failed stage is relabeled.

The first module reuses the exact compilation and official replay from FAILED run51691883935. Its current imported audit is recorded separately. The original missing post-failed-audit object hash remains explicitly absent from the earlier evidence. No already successful compilation or replay is repeated.

The mathematical scope is the frozen21-module,43-endpoint packet: correlated fourteenth predecessor profiles and histories, physical prefix obstructions, separately retained local controls, and conditional original196 width/time bounds. The requested final actual-history interface retains the SAME canonical predecessors and full joins. Its sharp-frontier assumptions concern a canonical target row of width2m+9 with B-prefix, carry1 and an ordinary palindrome successor. The final time-window conclusion is conditional on those hypotheses. This does not prove or disprove P196.

All complete theorem types, ordinary-orbit hypotheses and local-versus-actual196 distinctions remain in the published source/audit bytes. The packet uses only the standard accepted axiom allowlist. The source/receipt/command/log identities were examined without executing Lean or a checker locally. The hosted native results and historical reused stages are distinguished in the raw records.
''')
artifact_id = review['artifact_pin']['artifact_id']
names = ['README.md', 'publication_scope.json', 'artifact' + str(artifact_id) + '.zip',
    'run_metadata.json', 'jobs_metadata.json', 'artifact_metadata.json', 'workflow_job.log',
    'initial_run_metadata.json', 'initial_jobs_metadata.json', 'extraction_receipt.json',
    'evidence_review.json', 'accepted_tuples.json', 'audit_actual_run.py',
    'intake_actual_artifact.py', 'prepare_publication.py',
    'data_audit.stdout', 'data_audit.stderr', 'data_audit_execution.json',
    'evidence/receipt.json', 'evidence/pins.json', 'evidence/packet_intake.json']
names += ['evidence/frozen_packet/' + name for name in ['runner.py', 'accepted_objects.py',
    'accepted_research.py', 'accepted_phase.py', 'runtime_reuse.py', 'prior_compile_replay.py']]
for row in pins['modules']:
    names += ['evidence/frozen_packet/' + row['source_file'], 'evidence/frozen_packet/' + row['audit_file']]
names += [str(path.relative_to(ROOT)) for directory in ['evidence/logs', 'evidence/candidate_objects']
          for path in sorted((ROOT / directory).rglob('*')) if path.is_file()]
names += ['evidence/frozen_packet/' + identity['path'] for identity in pins['prior_compile_replay']['files'].values()]
names += [str(path.relative_to(ROOT)) for path in sorted(ROOT.glob('root*review*')) if path.is_file()]
assert len(names) == len(set(names))
rows = []
for name in names:
    path = ROOT / name
    raw = path.read_bytes()
    blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    row = dict(path=PREFIX + '/' + name, relative_path=name, local=str(path), bytes=len(raw),
               sha256=sha(raw), git_blob=blob)
    if blob in known:
        row['encoding'] = 'existing_git_blob'
    elif name.endswith(('.zip', '.olean')):
        row['encoding'] = 'base64'
    else:
        row.update(encoding='utf-8', content=raw.decode())
    rows.append(row)
result = dict(repository='taco-jpg/p196-algorithm', prefix=PREFIX,
    parent_sha='719b265f3b41366ca11309c28ad88d79f6f8683b',
    base_tree_sha='6748559431591a53562e05aeb2f3a8359cdae62a',
    status='GENUINE_ACTUAL_HOSTED_EVIDENCE_ONLY', original_aggregate_status=report['status'],
    accepted_modules=accepted, original_native_processes=report['native_processes_started'],
    new_native_processes=0, ref_mutations=0, rows=rows)
(ROOT / 'publication_input.json').write_text(json.dumps(result,sort_keys=True)+'\n')
print(json.dumps(dict(rows=len(rows), input_bytes=(ROOT/'publication_input.json').stat().st_size,
    binary_rows=sum(row['encoding']=='base64' for row in rows),
    binary_bytes=sum(row['bytes'] for row in rows if row['encoding']=='base64'),
    original_status=report['status'], accepted_modules=accepted)))
