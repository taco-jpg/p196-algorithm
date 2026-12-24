from pathlib import Path
from types import SimpleNamespace
import sys,json,hashlib
from datetime import datetime,timezone
root=Path('/workspace/scratch/4b38b451f007')
packet=root/'nonfull_b_twelfth_growth_hosted_v1'
ci=root/'nonfull_b_twelfth_growth_ci_v1'
sys.path.insert(0,str(packet))
from runner import Gate
inputs=ci/'phase_identity_inputs.json'
inputs.write_text(json.dumps({'accepted_phase70':str(root/'nonfull_b_phase70_intake/artifact17800857807.zip')},indent=2)+'\n')
g=Gate(SimpleNamespace(pins=str(packet/'pins.json'),work=str(ci/'phase_identity_work'),output=str(ci/'phase_identity_evidence'),identity_only=True,local_inputs=str(inputs)))
g.object_root=g.work/'objects';g.object_root.mkdir()
start=datetime.now(timezone.utc).isoformat()
try:
 g.restore_accepted_phase()
 assert g.report['native_processes_started']==0
 g.report.update(status='PHASE_ORIGINAL_SEVEN_OBJECTS_IDENTITY_PASSED_NO_NATIVE',finished_at_utc=datetime.now(timezone.utc).isoformat(),data_audit_started_at_utc=start)
 g.save()
 print(json.dumps({'status':g.report['status'],'objects':len(g.report['accepted_phase_objects']),'native_processes_started':0,'receipt_sha256':hashlib.sha256((g.output/'receipt.json').read_bytes()).hexdigest()}))
except Exception as e:
 g.report.update(status='DATA_IDENTITY_FAILED_NO_NATIVE',error=type(e).__name__+': '+str(e),finished_at_utc=datetime.now(timezone.utc).isoformat())
 g.save();raise
