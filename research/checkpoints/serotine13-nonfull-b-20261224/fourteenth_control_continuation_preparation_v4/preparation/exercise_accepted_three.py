from pathlib import Path
from datetime import datetime,timezone
from types import SimpleNamespace
import hashlib,json,sys

BASE=Path(__file__).resolve().parents[1]
GATE,CI=BASE/'gate',BASE/'ci'
sys.path.insert(0,str(GATE))
from runner import Gate
sha=lambda raw:hashlib.sha256(raw).hexdigest()
started=datetime.now(timezone.utc).isoformat()
local=CI/'accepted_three_local_inputs.json'
local.write_text(json.dumps({'accepted_fourteenth_prefixes':str(BASE.parent/
    'nonfull_b_fourteenth_selective_run51693959393/artifact17811897390.zip')})+'\n')
args=SimpleNamespace(pins=str(GATE/'pins.json'),work=str(CI/'accepted_three_identity_work'),
    output=str(CI/'accepted_three_identity_evidence'),identity_only=True,local_inputs=str(local))
gate=Gate(args)
def forbidden(*args,**kwargs):
    raise AssertionError('This data-only exercise cannot call native tools or the network')
gate.run_native=gate.api=gate.download=forbidden
gate.preflight()
gate.object_root=gate.work/'objects'
gate.object_root.mkdir(exist_ok=False)
gate.restore_accepted_fourteenth_prefixes()
assert gate.report['native_processes_started']==0 and gate.report['steps']==gate.report['modules']==[]
assert len(gate.report['accepted_fourteenth_prefix_objects'])==3
assert gate.report['prior_compilations_reused']==3
for row in gate.p['accepted_fourteenth_prefix_modules']:
    dest=gate.object_root/Path(*row['module'].split('.'))
    assert sha(dest.with_suffix('.lean').read_bytes())==row['source_sha256']
    assert sha(dest.with_suffix('.olean').read_bytes())==row['object_sha256']
gate.report.update(status='SELECTED_THREE_ORIGINAL_BYTE_IDENTITY_ONLY_PASSED',phase='complete',
    finished_at_utc=datetime.now(timezone.utc).isoformat())
gate.save()
record=dict(status='PASSED',started_at_utc=started,finished_at_utc=datetime.now(timezone.utc).isoformat(),
    script_sha256=sha(Path(__file__).read_bytes()),runner_sha256=sha((GATE/'runner.py').read_bytes()),
    helper_sha256=sha((GATE/'accepted_fourteenth_prefixes.py').read_bytes()),
    pins_sha256=sha((GATE/'pins.json').read_bytes()),
    original_zip_sha256=gate.p['accepted_fourteenth_prefix_artifact']['zip_sha256'],
    original_raw_receipt_sha256=gate.p['accepted_fourteenth_prefix_artifact']['receipt_sha256'],
    restored_objects=gate.report['accepted_fourteenth_prefix_objects'],
    original_failed_aggregate_preserved=True,original_historical_stage_attribution_preserved=True,
    other_169_prerequisites_materialized=0,actual_native_processes=0,network_requests=0,
    receipt_sha256=sha((CI/'accepted_three_identity_evidence/receipt.json').read_bytes()))
(CI/'accepted_three_identity_execution.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps(record))
