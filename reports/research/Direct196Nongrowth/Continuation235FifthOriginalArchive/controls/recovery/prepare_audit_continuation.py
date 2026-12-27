from pathlib import Path
import argparse,json,hashlib,os
R=Path('/workspace/scratch/ab208c869d0b')
p=argparse.ArgumentParser();p.add_argument('--original',required=True);p.add_argument('--output',required=True);p.add_argument('--activation',required=True);p.add_argument('--cpu',type=int,required=True);v=p.parse_args()
def pin(p):
 b=p.read_bytes();return dict(local_path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
d=R/v.original;r=json.loads((d/'RESULT.json').read_text());a=json.loads((d/'ACTIVATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==3
assert all(s['exit_code']==0 and s['status']=='PASS' for s in r['stages'][:2]) and r['stages'][2]['status']=='TIMEOUT' and r['stages'][2]['exit_code']==124
assert v.cpu in os.sched_getaffinity(0);out=R/v.output;assert not out.exists();source=(d/'work'/a['module'].replace('.','/')).with_suffix('.lean')
j=dict(schema='p196-same-object-audit-continuation-activation-v1',module=a['module'],original_result=pin(d/'RESULT.json'),original_activation=pin(d/'ACTIVATION.json'),source=pin(source),object=pin(source.with_suffix('.olean')),audit=pin(d/'ImportedAudit.lean'),endpoints=pin(d/'ENDPOINTS.json'),original_dependency_reuse=pin(d/'evidence/dependency-reuse.json'),runtime_control=pin(Path(a['runtime_control'])),driver_sha256=pin(R/'recovery/run_bound_audit_continuation.py')['sha256'],output=str(out),cpu=v.cpu,source_checkpoint='f22f88475fc3791651e3d83034880b5a985e092e',scope=dict(new_native=1,new_compilations=0,new_replays=0,old_native=0,unchanged_complete_audit=True),qualification='Retry only the timed-out complete imported audit. Original source, object, full statement, runtime, result, and successful compile/replay records remain unchanged.')
dest=R/'recovery'/v.activation;assert not dest.exists();dest.write_text(json.dumps(j,indent=2)+'\n');print(json.dumps(dict(pin=pin(dest),module=j['module'],cpu=j['cpu'],output=str(out),scope=j['scope'])))
