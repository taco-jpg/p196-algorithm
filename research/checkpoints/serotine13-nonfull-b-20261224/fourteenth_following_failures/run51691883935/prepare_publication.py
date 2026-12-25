from pathlib import Path
import hashlib, json, shutil

ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
PREFIX = 'research/checkpoints/serotine13-nonfull-b-20261224/fourteenth_following_failures/run51691883935'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
partial = json.loads((ROOT / 'partial_compile_replay.json').read_text())
assert partial['fully_accepted_module'] is False
known = set()
for file in ['nonfull_b_fourteenth_following_v1/ci/publication_input.json',
    'nonfull_b_fourteenth_following_provenance_v2/ci/publication_input.json',
    'nonfull_b_fourteenth_following_provenance_release_v2/ci/publication_input.json']:
    known.update(row['git_blob'] for row in json.loads((WORK / file).read_text())['rows'])
readme = '''# Original first-audit failure with two genuine passed stages

Run51691883935/job159792045292 at1268a53b5c781a4727255ad7fc3e87cf37d551cd restored the complete accepted prerequisite closure, then strictly compiled P196Research13.BDeltaOneFourteenthProfiles 和 replayed the exact resulting object successfully. The separate complete-type imported audit failed under warnings-as-errors because three unused Pi binder names were present in its type annotation: ha, hL, hp.

The original aggregate remains FAILED. Exactly three native processes ran: compilation0, official same-object replay0, imported audit1. No new module completed all three gates. The source is a8a084ecf4c3ee3a5737fe36504a96ccc3f078f7648af2cf869ff1571eee94d3; the203224-byte object is8be391d63910d1472edf568bda54e6c8789487f71a8739b009505b560a8f4053 before 和 after replay. The original receipt did not record an object hash after the failed audit; that caveat is preserved explicitly.

The complete original artifact, raw receipt/pins/controller, mathematical source, original full-type audit, saved object, all three original native logs, metadata 和 data-only reviews are retained. The successful compilation 和 replay must be reused by a selective continuation. The imported audit remains pending. No source theorem is changed by this evidence checkpoint, no accepted prerequisite stage is repeated, no ref is mutated, 和 P196 remains unresolved.
'''
(ROOT / 'README.md').write_text(readme)
cleanup = WORK / 'nonfull_b_fourteenth_following_provenance_v2/ci/own_identity_copy_cleanup.json'
shutil.copyfile(cleanup, ROOT / 'original93_identity_copy_cleanup.json')
names = ['README.md', 'artifact17811735655.zip', 'run_metadata.json', 'jobs_metadata.json',
    'artifact_metadata.json', 'initial_observed_metadata.json', 'workflow_job.log',
    'extraction_receipt.json', 'evidence_review.json', 'accepted_tuples.json',
    'partial_compile_replay.json', 'audit_partial_compile_replay.py', 'audit_actual_run.py',
    'intake_actual_artifact.py', 'data_audit.stdout', 'data_audit.stderr', 'data_audit_execution.json',
    'prepare_publication.py', 'original93_identity_copy_cleanup.json',
    'evidence/receipt.json', 'evidence/pins.json', 'evidence/packet_intake.json',
    'evidence/frozen_packet/runner.py', 'evidence/frozen_packet/accepted_objects.py',
    'evidence/frozen_packet/accepted_research.py', 'evidence/frozen_packet/accepted_phase.py',
    'evidence/' + partial['source_file_in_artifact'],
    'evidence/' + partial['object_file_in_artifact'],
    'evidence/' + partial['original_audit_file_in_artifact']]
names += ['evidence/logs/' + row['label'] + '.log' for row in
    partial['original_successful_native_steps'] + [partial['original_failed_imported_audit_step']]]
names += [str(p.relative_to(ROOT)) for p in sorted(ROOT.glob('root*review*')) if p.is_file()]
assert len(names) == len(set(names))
rows = []
for name in names:
    local = ROOT / name
    raw = local.read_bytes()
    blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
    row = dict(path=PREFIX + '/' + name, relative_path=name, local=str(local), bytes=len(raw),
        sha256=sha(raw), git_blob=blob)
    if blob in known:
        row['encoding'] = 'existing_git_blob'
    elif name.endswith(('.zip', '.olean')):
        row['encoding'] = 'base64'
    else:
        row.update(encoding='utf-8', content=raw.decode())
    rows.append(row)
packet = dict(repository='taco-jpg/p196-algorithm', prefix=PREFIX,
    parent_sha='1268a53b5c781a4727255ad7fc3e87cf37d551cd',
    base_tree_sha='7d15f5cb800906c88d31402a2a51ad2372238d4a',
    original_native_processes=3, original_passed_compilation_replay_stages=2,
    original_accepted_new_modules=0, new_native_processes=0, ref_mutations=0, rows=rows)
(ROOT / 'publication_input.json').write_text(json.dumps(packet, sort_keys=True) + '\n')
print(json.dumps(dict(files=len(rows), input_bytes=(ROOT / 'publication_input.json').stat().st_size,
    binary_files=sum(r['encoding']=='base64' for r in rows),
    input_sha256=sha((ROOT / 'publication_input.json').read_bytes()))))
