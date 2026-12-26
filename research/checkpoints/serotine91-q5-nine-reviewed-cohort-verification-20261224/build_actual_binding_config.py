"""Bind exact original bytes to Root's published immutable custody paths."""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).parent
def pin(raw):
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest())
carrier='52364b279ba8eef70240cef5fd325932b71b4fa3'
prefix='reports/research/Direct196Nongrowth/FiveFourMirroredInletCore/51895828876_1'
approval_raw=(ROOT/'ROOT_ACCEPTANCE.json').read_bytes(); approval=json.loads(approval_raw)
assert pin(approval_raw)==dict(bytes=20799,sha256='9b11ca61e0fbaad8a19be541f264e2b3661f2fdc65a2bb6f65bb63d29885c0a2',git_blob='5230be7fda3e87218237f5711491f4c67a92f1da')
entry=approval['entry']
assert entry['status']=='ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT'
assert entry['source_owner_commit']=='78ec6ae1df63807fca5860406eaccdb2e60c8632'
assert entry['run']==51895828876 and entry['module']=='P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore'
rolemap=json.loads((ROOT/'ORIGINAL_TRANSPORT_ROLE_MAP.json').read_text())['roles']
files={}
for role,name in rolemap.items():
    if role=='root_acceptance':
        files[role]=dict(commit=carrier,path=prefix+'/ACCEPTANCE.json',**pin(approval_raw))
    else:
        raw=(ROOT/'original_inlet_r1'/name).read_bytes()
        files[role]=dict(commit=carrier,path=prefix+'/original/'+name,original_console_path=name,**pin(raw))
config=dict(schema='p196-q5-nine-root-published-inlet-original-binding-v1',status='ROOT_PUBLISHED_ORIGINAL_INLET_R1_ACCEPTANCE',carrier=carrier,repository_tree='f47d5dedc511b458d63ded2eb861af29796fce52',source_candidate=entry['source_owner_commit'],workflow_run=str(entry['run']),files=files,identity=dict(status='ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT',source_sha256=entry['source_sha256'],object_sha256=entry['object_sha256']),root_acceptance_local_path=str(ROOT/'ROOT_ACCEPTANCE.json'),root_acceptance_json=approval,approval_binding=dict(artifact=files['root_acceptance'],schema=approval['schema'],group=approval['group'],entry_status=entry['status'],source_candidate=entry['source_owner_commit'],workflow_run=str(entry['run']),source_sha256=entry['source_sha256'],object_sha256=entry['object_sha256'],audit_sha256=entry['audit_sha256'],full_endpoints=len(entry['endpoints']),native_reruns=entry['proof_reruns'],authority='Root published acceptance; this program only binds exact original records'),collection=dict(provider_calls=0,native_calls=0,original_custody_blob='76fcc0377875fda937144b1a2abea12960de920b'))
raw=(json.dumps(config,ensure_ascii=False,indent=2)+'\n').encode()
(ROOT/'ACTUAL_BINDING_CONFIG.json').write_bytes(raw)
print(json.dumps(dict(status=config['status'],config=pin(raw),original_roles=len(files),carrier=carrier),sort_keys=True))
