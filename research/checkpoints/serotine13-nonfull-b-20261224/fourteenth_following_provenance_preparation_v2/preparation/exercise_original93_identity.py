"""Exercise the repaired original-archive restoration path without Lean/checker."""
from argparse import Namespace
from datetime import datetime, timezone
from pathlib import Path
import hashlib, importlib.util, json, sys, zipfile

ROOT = Path(__file__).resolve().parents[1]
GATE, CI = ROOT / 'gate', ROOT / 'ci'
sha = lambda raw: hashlib.sha256(raw).hexdigest()
sys.dont_write_bytecode = True
sys.path.insert(0, str(GATE))
spec = importlib.util.spec_from_file_location('reviewed_following_runner', GATE / 'runner.py')
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
started = datetime.now(timezone.utc).isoformat()
pins = json.loads((GATE / 'pins.json').read_text())
original93 = GATE / 'provenance/required_original93_pins.json'
carrier_pin = pins['accepted_research_artifacts']['accepted_twelfth_control']
carrier = ROOT.parent / 'nonfull_b_twelfth_final_run51678333356/artifact17806057316.zip'
assert sha(carrier.read_bytes()) == carrier_pin['zip_sha256']
with zipfile.ZipFile(carrier) as original:
    raw_pins, raw_receipt = original.read('pins.json'), original.read('receipt.json')
    assert raw_pins == original93.read_bytes() and sha(raw_pins) == carrier_pin['pins_sha256']
    assert sha(raw_receipt) == carrier_pin['receipt_sha256']
    old = json.loads(raw_receipt)
    assert old['status'] == carrier_pin['aggregate_status'] == 'TWELFTH_TARGET_PHASE_AND_CONTROL_GATES_PASSED'
    assert old['workflow_commit'] == carrier_pin['source_commit']
    assert str(old['workflow_run']) == str(carrier_pin['run_id'])
    assert old['all_requested_module_gates_passed'] is True
args = Namespace(pins=str(GATE / 'pins.json'), work=str(CI / 'original93_identity_work'),
    output=str(CI / 'original93_identity_evidence'), identity_only=True,
    local_inputs=str(ROOT / 'intake/local_inputs.json'), validate_only=False)
gate = module.Gate(args)

def prohibit_native(*_args, **_kwargs):
    raise AssertionError('native execution is forbidden in this original-byte identity exercise')

gate.run_native = prohibit_native
gate.preflight()
gate.restore_p196()
assert gate.report['dependency_count'] == 93 and gate.report['accepted_dependencies'] == pins['dependencies']
assert gate.report['required_original93_closure_bound'] is True
assert gate.report['required_original93_pins_sha256'] == sha(raw_pins)
assert gate.report['original_job_provenance_only_dependencies'] == []
assert gate.validated_provenance_only_dependencies == {}
assert gate.report['provenance_only_objects_materialized'] == gate.report['provenance_only_native_stages'] == 0
names = {row['module'] for row in pins['dependencies']}
assert {'P196.Direct196Overflow.ZeroGapBValue', 'P196.Foundations.IncomingCarry'} <= names
triples = []
for row in pins['dependencies']:
    for entry in row['files']:
        assert entry['path'].startswith('lean/')
        local = gate.object_root / entry['path'][5:]
        raw = local.read_bytes()
        assert len(raw) == entry['bytes'] and sha(raw) == entry['sha256']
        triples.append(dict(module=row['module'], path=entry['path'], bytes=len(raw), sha256=sha(raw)))
assert len(triples) == 279
assert gate.report['native_processes_started'] == 0 and gate.report['steps'] == gate.report['modules'] == []
assert gate.report['dependency_proof_compilations'] == gate.report['dependency_replays'] == 0
assert gate.report['prior_restoration_failure_preserved'] is True
assert not gate.report['ledger_created_or_modified'] and not gate.report['all_requested_module_gates_passed']
gate.report.update(status='LOCAL_ORIGINAL93_BYTE_IDENTITY_ONLY_PASSED', phase='complete',
    finished_at_utc=datetime.now(timezone.utc).isoformat(), identity_only_original_archives=True,
    old_theorem_native_stages_repeated=0, installed_file_count=279)
gate.save()
record = dict(status='GENUINE_ORIGINAL93_RESTORATION_PATH_PASSED_WITHOUT_NATIVE',
    started_at_utc=started, finished_at_utc=datetime.now(timezone.utc).isoformat(),
    command=[sys.executable, '-B', str(Path(__file__).resolve())], cwd=str(Path.cwd()),
    source_script_sha256=sha(Path(__file__).read_bytes()),
    runner_sha256=sha((GATE / 'runner.py').read_bytes()),
    helper_sha256=sha((GATE / 'accepted_objects.py').read_bytes()),
    pins_sha256=sha((GATE / 'pins.json').read_bytes()),
    original93_carrier_pin=carrier_pin, original93_pin_bytes_match_actual_archive=True,
    actual_original_archives=gate.report['artifacts'], installed_original_modules=93,
    installed_original_files=triples, current_provenance_exceptions=[],
    original_failed_run_preserved=51690293759, new_native_processes=0,
    accepted_native_stages_repeated=0, mathematical_candidates_verified=0, ref_mutations=0)
(CI / 'original93_identity_execution.json').write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
print(json.dumps(dict(status=record['status'], installed_modules=93, installed_files=279,
    runner_sha256=record['runner_sha256'], helper_sha256=record['helper_sha256'],
    new_native_processes=0, receipt_sha256=sha((CI / 'original93_identity_evidence/receipt.json').read_bytes()))))
