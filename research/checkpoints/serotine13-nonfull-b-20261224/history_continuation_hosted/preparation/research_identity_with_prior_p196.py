"""Check44 original research objects; explicitly reuse prior unchanged91 identity evidence."""
from argparse import Namespace
from pathlib import Path
import hashlib
import json
import sys

base = Path('/tmp/p196-r13-history-continuation-v2')
sys.path.insert(0, str(base / 'gate'))
from runner import Gate, utc_now
from runtime_reuse import require, save_json

args = Namespace(pins=str(base / 'gate/pins.json'), work=str(base / 'research-identity-work'),
    output=str(base / 'ci/research-identity-evidence'), identity_only=True,
    local_inputs=str(base / 'ci/local-inputs.json'))
gate = Gate(args)
try:
    gate.preflight()
    workspace = Path('/workspace/scratch/4b38b451f007')
    previous_pins_file = workspace / 'nonfull_b_history_hosted_v1/pins.json'
    previous_receipt_file = workspace / 'nonfull_b_history_ci_v1/identity-evidence/receipt.json'
    previous_raw = previous_receipt_file.read_bytes()
    previous = json.loads(previous_raw)
    previous_pins_raw = previous_pins_file.read_bytes()
    previous_pins = json.loads(previous_pins_raw)
    require(previous['status'] == 'LOCAL_BYTE_IDENTITY_ONLY_NO_NATIVE' and
            previous['native_processes_started'] == 0, 'genuine previous complete identity gate')
    require(hashlib.sha256(previous_raw).hexdigest() ==
            'ccd28575a6a0dd763e2357ac2237168b2552b314962137d8d4b08f1a73902f64',
            'exact original identity receipt')
    require(hashlib.sha256(previous_pins_raw).hexdigest() == previous['pins_sha256'] ==
            '60ead0cfd2250ec2885602664022ce4b6f556762459487695cd7784ad5e77bab',
            'exact previous identity pins')
    for key in ['dependencies', 'accepted_A6', 'accepted_Gate12', 'accepted_Gate5',
                'runtime', 'toolchain', 'resource_limits']:
        require(previous_pins[key] == gate.p[key], 'unchanged original identity binding: ' + key)
    require(previous_pins['prepared_files']['accepted_objects.py'] ==
            gate.p['prepared_files']['accepted_objects.py'], 'unchanged accepted91 restoration code')
    gate.object_root = gate.work / 'objects'
    gate.object_root.mkdir()
    gate.restore_accepted_research()
    gate.report.update(status='RESEARCH44_IDENTITY_PASSED_PRIOR_P19691_IDENTITY_REUSED',
        phase='complete', prior_P196_identity_receipt_sha256=hashlib.sha256(previous_raw).hexdigest(),
        prior_P196_identity_pins_sha256=hashlib.sha256(previous_pins_raw).hexdigest(),
        P196_local_transport_repeated=False, current_P196_transport_unavailable=True,
        previous_P196_dependency_count=91, current_research_object_count=44,
        hosted_P196_transport_gate_retained=True, finished_at_utc=utc_now())
    (gate.output / 'prior_P196_identity_receipt.json').write_bytes(previous_raw)
    (gate.output / 'prior_P196_identity_pins.json').write_bytes(previous_pins_raw)
    gate.save()
    print(gate.report['status'])
except Exception as exc:
    gate.report.update(status='FAILED', error=type(exc).__name__ + ': ' + str(exc),
        finished_at_utc=utc_now())
    gate.save()
    raise
