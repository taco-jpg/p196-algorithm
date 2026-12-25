"""Inspect the genuine pre-native failure using only original bytes."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, zipfile

ROOT = Path(__file__).resolve().parent
E = ROOT / 'evidence'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
load = lambda name: json.loads((ROOT / name).read_text())
run, jobs, artifacts = load('run_metadata.json'), load('jobs_metadata.json'), load('artifact_metadata.json')
assert run['id'] == 51690293759 and run['head_sha'] == '16c3ddecb825b3534a20c0d815f51cbe5ee95480'
assert run['status'] == 'completed' and run['conclusion'] == 'failure' and run['run_attempt'] == 1
assert len(jobs) == 1 and jobs[0]['id'] == 159786819805
assert jobs[0]['run_id'] == run['id'] and jobs[0]['status'] == 'completed' and jobs[0]['conclusion'] == 'failure'
artifact = next(row for row in artifacts if row['id'] == 17810309575)
archive = ROOT / 'artifact17810309575.zip'
assert artifact['workflow_run']['id'] == run['id'] and artifact['workflow_run']['head_sha'] == run['head_sha']
assert archive.stat().st_size == artifact['size_in_bytes'] == 1795705
archive_sha = sha(archive.read_bytes())
assert artifact['digest'] == 'sha256:' + archive_sha
assert archive_sha == 'b9d2dba5c882e5a320687b5bfa15c0460380f7a6df37e0eaf61299b530229a94'
raw, pins_raw = (E / 'receipt.json').read_bytes(), (E / 'pins.json').read_bytes()
report, pins = json.loads(raw), json.loads(pins_raw)
assert sha(raw) == '8f7e061b389f461e84c2fa5eaeefcff2d9aa9033e89e990872304d2533fa50c9'
assert report['workflow_commit'] == run['head_sha'] and str(report['workflow_run']) == str(run['id'])
assert str(report['workflow_attempt']) == '1'
assert report['pins_sha256'] == sha(pins_raw) == 'a90b1fa3cbe438461c79b627b07872aa0d8ee45ba67a09fab70dc65affe7b0fe'
assert report['runner_sha256'] == sha((E / 'frozen_packet/runner.py').read_bytes()) == '5e5012930ea20d0682fc6f70a5883f346761bc004def958aaf16ddff4122ba98'
assert report['status'] == 'FAILED' and report['phase'] == 'accepted_dependency_identity'
assert report['error'] == 'ValueError: only the two observed unused original-job provenance records'
assert report['steps'] == report['modules'] == []
for key in ['native_processes_started', 'proof_module_compilations',
            'mathematical_module_replays', 'imported_audit_compilations', 'prior_compilations_reused']:
    assert report[key] == 0
assert not report['all_requested_module_gates_passed'] and not report['complete_certificate_verified']
assert not report['canonical_whole_project_pass'] and not report.get('p196_proved_or_disproved', False)
assert pins['module_count'] == len(pins['modules']) == 21
assert sum(len(row['audited_endpoints']) for row in pins['modules']) == 43
assert [len(pins['dependencies']), len(pins['accepted_research_modules']), len(pins['accepted_phase_modules'])] == [93, 68, 7]
assert pins['accepted_sharp_guard_module']['module'] == 'P196Research70.BSharpFrontierTime'
assert pins['original_job_provenance_only_dependencies'] == [] and pins['original_job_provenance_compatibility'] == {}
assert report['exact_transitive_dependency_count'] == 169
assert len(pins['prepared_files']) == 134
for name, identity in pins['prepared_files'].items():
    assert sha((E / 'frozen_packet' / name).read_bytes()) == identity
intake = json.loads((E / 'packet_intake.json').read_text())
assert intake['status'] == 'EXACT_REVIEWED_PACKET_MATERIALIZED' and intake['member_count'] == 136
assert intake['native_processes_started'] == 0
extraction = load('extraction_receipt.json')
with zipfile.ZipFile(archive) as incoming:
    names = [m.filename for m in incoming.infolist() if not m.is_dir()]
    assert len(names) == len(set(names)) == 146
    assert {row['path'] for row in extraction['members']} == set(names)
    for row in extraction['members']:
        original = incoming.read(row['path'])
        assert len(original) == row['bytes'] and sha(original) == row['sha256']
        if row['extracted']:
            assert (E / row['path']).read_bytes() == original
assert sum(row['extracted'] for row in extraction['members']) == 137
log = (ROOT / 'workflow_job.log').read_bytes()
assert report['error'].encode() in log
record = dict(status='ORIGINAL_ZERO_NATIVE_FAILURE_DATA_AUDIT_PASSED',
    reviewed_at_utc=datetime.now(timezone.utc).isoformat(), original_run_id=run['id'],
    original_job_id=jobs[0]['id'], original_source_commit=run['head_sha'],
    original_aggregate_status='FAILED', original_phase=report['phase'], original_error=report['error'],
    original_new_native_processes=0, original_accepted_new_modules=0,
    artifact_id=artifact['id'], zip_bytes=len(archive.read_bytes()), zip_sha256=archive_sha,
    original_receipt_sha256=sha(raw), original_pins_sha256=sha(pins_raw),
    original_runner_sha256=report['runner_sha256'], original_job_log_sha256=sha(log),
    all_archive_members_checked=146, exact_extracted_members_checked=137,
    frozen_prepared_files_checked=134, unchanged_mathematical_scope=[21, 43],
    accepted_closure_required=[93, 68, 7, 1], new_native_processes=0,
    ref_mutations=0, mathematical_failure_observed=False, p196_resolved=False)
(ROOT / 'evidence_review.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
print(json.dumps(record))
