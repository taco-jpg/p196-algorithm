"""Decode Root-collected immutable custody only; no provider or native calls."""
import base64, hashlib, json
from pathlib import Path, PurePosixPath

ROOT=Path(__file__).parent
raw=(ROOT/'ORIGINAL_INLET_R1_CUSTODY.json').read_bytes()
assert len(raw)==2850539
assert hashlib.sha256(raw).hexdigest()=='2e824691d9ddab77bbd0bec59cf35900e5080226e20b28d6b155992e6b9a4543'
custody=json.loads(raw)
def pin(b):
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
out=ROOT/'original_inlet_r1'
out.mkdir(exist_ok=True)
inventory={}
for name,row in custody['files'].items():
    p=PurePosixPath(name)
    assert not p.is_absolute() and '..' not in p.parts and p.as_posix()==name
    decoded=b''.join(base64.b64decode(s,validate=True) for s in row['base64_chunks'])
    if row['text'] is not None:
        assert row['text'].encode()==decoded
    assert len(decoded)==row['bytes'] and hashlib.sha256(decoded).hexdigest()==row['sha256']
    destination=out/name
    destination.parent.mkdir(parents=True,exist_ok=True)
    if destination.exists(): assert destination.read_bytes()==decoded
    else: destination.write_bytes(decoded)
    inventory[name]=pin(decoded)
obj='r91-mirrored-inlet-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredInletCore.olean'
assert inventory[obj]['git_blob']=='6bd16ab5d3df26adb5f903c02756ab459c520339'
prepared='r91-mirrored-inlet-prepare/packet/control.json'
run='r91-mirrored-inlet-run/control.json'
p=(out/prepared).read_bytes(); r=(out/run).read_bytes()
assert p!=r and json.loads(p)==json.loads(r)
assert (json.dumps(json.loads(p),indent=2)+'\n').encode()==r
report=dict(schema='p196-q5-nine-collected-inlet-extraction-v1',status='EXACT_ROOT_COLLECTED_ORIGINAL_BYTES_DECODED_NO_PROVIDER_NO_NATIVE',custody=pin(raw),candidate=custody['candidate'],run_id=custody['run_id'],job_id=custody['job_id'],members=inventory,member_count=len(inventory),explicitly_absent=custody['explicitly_absent'],prepared_vs_run_control=dict(raw_equal=False,json_equal=True,ascii_serialization_reproduces_run=True,prepared=inventory[prepared],run=inventory[run]),provider_acquisitions=0,native_executions=0,acceptance_decision_by_this_program=False)
assert len(inventory)==30
text=json.dumps(report,ensure_ascii=False,indent=2)+'\n'
(ROOT/'ORIGINAL_EXTRACTION_REPORT.json').write_text(text)
print(json.dumps(dict(status=report['status'],members=len(inventory),object=inventory[obj],report=pin(text.encode())),sort_keys=True))
