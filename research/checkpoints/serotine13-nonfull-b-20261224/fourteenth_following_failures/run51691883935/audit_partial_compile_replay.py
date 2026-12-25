"""Preserve actual passed compilation/replay without accepting the failed audit."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re, zipfile

ROOT = Path(__file__).resolve().parent
E = ROOT / 'evidence'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
raw, pins_raw = (E / 'receipt.json').read_bytes(), (E / 'pins.json').read_bytes()
report, pins = json.loads(raw), json.loads(pins_raw)
assert sha(raw) == 'a5d98661be1d98148ba12694b01b676f91e9767431d8226538dccbaa5e25e951'
assert report['status'] == 'FAILED' and report['native_processes_started'] == 3
assert report['proof_module_compilations'] == report['mathematical_module_replays'] == 1
assert report['imported_audit_compilations'] == 0 and len(report['modules']) == 1
module = 'P196Research13.BDeltaOneFourteenthProfiles'
target, state = pins['modules'][0], report['modules'][0]
assert target['module'] == state['module'] == module
assert state['status'] == 'STARTING' and state['compile_status'] == 'FRESH_COMPILE_PASSED'
assert state['compile_mode'] == 'fresh_compile'
source_path = 'frozen_packet/' + target['source_file']
object_path = 'candidate_objects/' + module.replace('.', '/') + '.olean'
audit_path = 'frozen_packet/' + target['audit_file']
source, obj, audit = [(E / name).read_bytes() for name in [source_path, object_path, audit_path]]
assert len(source) == target['source_bytes'] and sha(source) == target['source_sha256'] == state['source_sha256']
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', source.decode())
assert sha(obj) == state['object_sha256_before_replay'] == state['object_sha256_after_replay']
assert 'object_sha256_after_audit' not in state and 'same_object' not in state
assert len(audit) == target['audit_bytes'] and sha(audit) == target['audit_sha256']
with zipfile.ZipFile(ROOT / 'artifact17811735655.zip') as original:
    assert original.read(source_path) == source and original.read(object_path) == obj and original.read(audit_path) == audit
successful = []
for i, phase in enumerate(['compile', 'replay']):
    step = report['steps'][i]
    label = '00_' + module + '_' + phase
    log = (E / 'logs' / (label + '.log')).read_bytes()
    assert step['label'] == label and step['status'] == 'PASSED' and step['exit'] == 0
    assert not step['wall_timeout'] and step['limits'] == pins['resource_limits']
    assert sha(log) == step['log_sha256']
    command = step['command']
    if phase == 'compile':
        assert Path(command[0]).name == 'lean' and '-j1' in command and '-DwarningAsError=true' in command
        assert '-o' in command and command[-1].endswith(module.replace('.', '/') + '.lean')
        assert command[command.index('-o') + 1].endswith(module.replace('.', '/') + '.olean')
    else:
        assert len(command) == 2 and Path(command[0]).name == 'lean4checker' and command[1] == module
    successful.append(step)
failed = report['steps'][2]
failed_path = 'logs/00_' + module + '_imported_audit.log'
failed_log = (E / failed_path).read_bytes()
assert failed['label'] == report['phase'] == '00_' + module + '_imported_audit'
assert failed['status'] == 'FAILED' and failed['exit'] == 1 and not failed['wall_timeout']
assert failed['limits'] == pins['resource_limits'] and sha(failed_log) == failed['log_sha256']
assert '-DwarningAsError=true' in failed['command'] and '-o' not in failed['command']
errors = [line for line in failed_log.decode().splitlines() if ': error:' in line]
assert len(errors) == 3
assert [re.search(r"unused variable `([^`]+)`", line)[1] for line in errors] == ['ha', 'hL', 'hp']
assert len(re.findall(r'^example\b', audit.decode(), re.M)) == 3
assert re.findall(r'^#print axioms ([^\s]+)$', audit.decode(), re.M) == target['audited_endpoints']
review = json.loads((ROOT / 'evidence_review.json').read_text())
assert review['original_modules_accepted'] == 0 and review['original_native_steps_checked'] == 3
record = dict(status='ORIGINAL_COMPILE_AND_REPLAY_PASSED_IMPORTED_AUDIT_PENDING',
    reviewed_at_utc=datetime.now(timezone.utc).isoformat(), artifact_pin=review['artifact_pin'],
    module=module, source_file_in_artifact=source_path, source_bytes=len(source), source_sha256=sha(source),
    object_file_in_artifact=object_path, object_bytes=len(obj), object_sha256=sha(obj),
    original_audit_file_in_artifact=audit_path, original_audit_bytes=len(audit), original_audit_sha256=sha(audit),
    audited_endpoints=target['audited_endpoints'], original_successful_native_steps=successful,
    original_failed_imported_audit_step=failed, original_failed_imported_audit_log=failed_path,
    original_failed_imported_audit_log_sha256=sha(failed_log), observed_unused_type_binders=['ha', 'hL', 'hp'],
    original_state_status='STARTING', original_object_hash_recorded_before_and_after_replay=True,
    original_post_failed_audit_hash_recorded=False,
    saved_object_is_exact_original_compilation_replay_object=True,
    fully_accepted_module=False, original_failed_aggregate_preserved=True,
    remaining_imported_full_type_audit_required=True, compile_replay_must_not_repeat=True,
    new_native_processes=0, p196_resolved=False, ref_mutations=0)
(ROOT / 'partial_compile_replay.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
print(json.dumps(dict(status=record['status'], source_sha256=record['source_sha256'],
    object_sha256=record['object_sha256'], object_bytes=record['object_bytes'],
    successful_native_steps=2, failed_native_steps=1, fully_accepted_module=False,
    partial_receipt_sha256=sha((ROOT / 'partial_compile_replay.json').read_bytes()), new_native_processes=0)))
