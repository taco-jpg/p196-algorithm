from pathlib import Path
from datetime import datetime, timezone
from types import SimpleNamespace
import hashlib, json, sys

BASE = Path(__file__).resolve().parents[1]
CI = BASE / 'ci'
GATE = BASE / 'gate'
sys.path.insert(0, str(GATE))
from runner import Gate

sha = lambda raw: hashlib.sha256(raw).hexdigest()
started = datetime.now(timezone.utc).isoformat()
local = CI / 'partial_local_inputs.json'
local.write_text(json.dumps({'prior_compile_replay': str(BASE.parent /
    'nonfull_b_fourteenth_provenance_run51691883935/artifact17811735655.zip')}) + '\n')
args = SimpleNamespace(pins=str(GATE / 'pins.json'),
    work=str(CI / 'partial_identity_work'), output=str(CI / 'partial_identity_evidence'),
    identity_only=True, local_inputs=str(local))
gate = Gate(args)
def forbidden(*args, **kwargs):
    raise AssertionError('This data-only exercise cannot call native tools or the network')
gate.run_native = gate.api = gate.download = forbidden
gate.preflight()
gate.restore_prior_compile_replay()
assert gate.report['native_processes_started'] == 0
assert gate.report['steps'] == gate.report['modules'] == []
assert gate.report['partial_compilations_reused'] == gate.report['partial_replays_reused'] == 1
assert gate.prior_partial_object.stat().st_size == 203224
assert sha(gate.prior_partial_object.read_bytes()) == gate.p['prior_compile_replay']['object_sha256']
gate.report.update(status='ORIGINAL_COMPILE_REPLAY_BYTE_IDENTITY_ONLY_PASSED',
    phase='complete', finished_at_utc=datetime.now(timezone.utc).isoformat())
gate.save()
record = dict(status='PASSED', started_at_utc=started,
    finished_at_utc=datetime.now(timezone.utc).isoformat(),
    script_sha256=sha(Path(__file__).read_bytes()),
    runner_sha256=sha((GATE / 'runner.py').read_bytes()),
    helper_sha256=sha((GATE / 'prior_compile_replay.py').read_bytes()),
    pins_sha256=sha((GATE / 'pins.json').read_bytes()),
    raw_original_receipt_sha256=gate.p['prior_compile_replay']['artifact_pin']['receipt_sha256'],
    original_zip_sha256=gate.p['prior_compile_replay']['artifact_pin']['zip_sha256'],
    original_members_compared=len(gate.prior_partial_raw),
    restored_object_bytes=203224, restored_object_sha256=sha(gate.prior_partial_object.read_bytes()),
    original_aggregate_preserved='FAILED', original_native_stage_exits=[0, 0, 1],
    actual_native_processes=0, network_requests=0, old_prerequisite_copies=0,
    receipt_sha256=sha((CI / 'partial_identity_evidence/receipt.json').read_bytes()))
(CI / 'partial_identity_execution.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps(record))
