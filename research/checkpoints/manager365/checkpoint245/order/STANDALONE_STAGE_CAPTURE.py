#!/usr/bin/env python3
"""Disabled proposal: capture one already terminated native stage; never launches proof work."""
from pathlib import Path
import base64,hashlib,json,os,sys,traceback,zlib
KEYS=('bytes','sha256','git_blob')
def identity(raw):
 return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
def fid(p):return identity(Path(p).read_bytes())
def load(p):return json.loads(Path(p).read_bytes())
def save(p,x):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True);raw=(json.dumps(x,indent=2)+'\n').encode()
 pending=p.with_name(p.name+'.pending')
 with pending.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
 os.link(pending,p);fd=os.open(p.parent,os.O_RDONLY|os.O_DIRECTORY)
 try:os.fsync(fd)
 finally:os.close(fd)
 pending.unlink();fd=os.open(p.parent,os.O_RDONLY|os.O_DIRECTORY)
 try:os.fsync(fd)
 finally:os.close(fd)
assert len(sys.argv)==3
B=Path(sys.argv[1]).resolve();sid=sys.argv[2];ND=B/'stage_custody'
I=load(B/'INPUT.json');P=load(B/'NATIVE_PLAN.json');A=load(B/'ACTIVATION.json')
assert A['authorized'] is True and A['execution_protocol']=='DURABLE_ACKNOWLEDGED_STAGE_V1'
assert A['plan_git_blob']==fid(B/'NATIVE_PLAN.json')['git_blob']
assert A['stage_capture_script']==fid(__file__)
source_path=Path(P['source']['path']);audit_path=Path(P['audit']['path'])
assert fid(source_path)['git_blob']==I['selected']['source'] and fid(audit_path)['git_blob']==I['selected']['audit']
N=dict(module=I['module'],source=P['source'],audit=P['audit'],arities=I['arities'],audit_example_arities=I['audit_example_arities'],
 audit_examples=I['combined_audit_examples'],audit_arguments=I['total_audit_arguments'],expected=I['expected'],compile_expected=I['compile_expected'])
MID=I.get('batch_manifest')
M=dict(runtime=P['runtime'],blobs={
 P['source']['git_blob']:dict(identity=fid(source_path),encoding='utf-8',body=source_path.read_bytes().decode('utf-8')),
 P['audit']['git_blob']:dict(identity=fid(audit_path),encoding='utf-8',body=audit_path.read_bytes().decode('utf-8'))})
P=load(B/'NATIVE_PLAN.json')
job=next(x for x in P['jobs'] if x['id']==sid);SD=B/'attempts'/sid
assert SD.is_dir()
records={};errors={}
def packed_stage(p):
 raw=p.read_bytes();encoded=base64.b64encode(zlib.compress(raw,9)).decode()
 assert zlib.decompress(base64.b64decode(encoded))==raw
 return dict(identity=identity(raw),encoding='base64+zlib',body=encoded)
def stage_json(name):
 p=SD/name
 if not p.exists():return None
 try:return load(p)
 except Exception:errors[name]=traceback.format_exc();return None
stage_result=stage_json('RESULT.json')
process=stage_json('PROCESS_OUTCOME.json');started=stage_json('STARTED.json')
names=('PRELAUNCH.json','STARTED.json','PROCESS_OUTCOME.json','stdout','stderr','CONTEXT_AFTER.json','DURABILITY.json','RESULT.json')
identities={}
for name in names:
 path=SD/name;identities[name]=fid(path) if path.exists() else None
 if path.exists():records['attempt/'+name]=packed_stage(path)
for rel in ('INPUT.json','NATIVE_PLAN.json','ACTIVATION.json','ACTIVATION_PUBLICATION.json','RECOVERY_ENVELOPE.json'):
 records['target/'+rel]=packed_stage(B/rel)
sap=B/'stage_authorizations'/(sid+'.json')
for path in (sap,sap.with_name(sid+'.publication.json')):
 records['target/stage_authorizations/'+path.name]=packed_stage(path)
products=[]
for output in job['outputs']:
 p=Path(output)
 if p.exists():products.append(dict(path=str(p),**packed_stage(p)))
source=M['blobs'][N['source']['git_blob']];audit=M['blobs'][N['audit']['git_blob']]
capsule=dict(schema='p196-original-native-stage-capture-v1',node=N,manifest=MID,stage_id=sid,job=job,
 records=records,record_identities=identities,new_products=products,original_stage_result=stage_result,
 original_process_outcome=process,original_started=started,original_json_decode_errors=errors,
 source=source,audit=audit,support_metadata=P['support'],runtime_metadata=P['runtime'],
 global_ACT=fid(B/'ACTIVATION.json'),stage_authorization=fid(sap),plan=fid(B/'NATIVE_PLAN.json'),
 authority=load(sap),native_aggregate_claim=False,admission='PENDING',original29='UNBOUND',P196='UNDECIDED')
out=ND/'stages'/sid/'COMPLETE_STAGE.json';save(out,capsule)
print(json.dumps(dict(status='CAPTURED_ONE_ORIGINAL_STAGE',path=str(out),identity=fid(out),stage_id=sid)));sys.exit(0)
