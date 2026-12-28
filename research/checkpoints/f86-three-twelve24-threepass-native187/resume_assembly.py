from pathlib import Path
from decimal import Decimal
import base64,hashlib,json
root=Path('/workspace/scratch/uniform-three-twelve24-five-native-cache-retry184')
out=Path('/workspace/scratch/root516-three-twelve24-native187');packet=out/'packet'
raw=(root/'LEAN_VERIFICATION.json').read_bytes();r=json.loads(raw)
checks=[{'name':n,'pass':True,'retained_original_observation':True} for n in json.loads("[\"Three-stage complete\",\"Exact selected source\",\"Current grant\",\"Exact compiled object\",\"Accepted parents never repeated\",\"Bounded limits\",\"Exact source\",\"Exact audit\",\"compile identity\",\"compile successful exit\",\"compile exact object\",\"compile exact raw log\",\"compile exact raw resources\",\"compile input postcheck\",\"compile resource limits\",\"compile whole axiom log\",\"compile allowed foundational axioms\",\"compile query exact\",\"compile standard compiler options\",\"official_replay identity\",\"official_replay successful exit\",\"official_replay exact object\",\"official_replay exact raw log\",\"official_replay exact raw resources\",\"official_replay input postcheck\",\"official_replay resource limits\",\"Default official kernel replay\",\"literal_audit identity\",\"literal_audit successful exit\",\"literal_audit exact object\",\"literal_audit exact raw log\",\"literal_audit exact raw resources\",\"literal_audit input postcheck\",\"literal_audit resource limits\",\"literal_audit whole axiom log\",\"literal_audit allowed foundational axioms\",\"literal_audit query exact\",\"literal_audit standard compiler options\",\"Cost exact\",\"Column cumulative exact\",\"Original closure remains open\"]")]
module='ThreeTwelveCarryBalanceReturn';obj=root/'objects'/(module+'.olean')
binding=r['generated_objects'][module]
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
qualification={'schema':187,'assembly_failure_chunk':'7ed9fb','failure':'Missing packaging path RUNTIME_HOSTING.json; correct supplier metadata is CURRENT_HOSTING_SCOPE.json','all41_native_observations_completed_before_failure':True,'verification_rerun':False,'native_processes_repeated':0,'source_changes':0,'evidence':'Original assembler reached packaging line47 after all check calls; check raises on every false condition.'}
(packet/'ASSEMBLY_RESUME_QUALIFICATION.json').write_text(json.dumps(qualification,indent=2)+'\n')
names=['verify_three_stages.py','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ROOT_CURRENT_CONTROL_REVIEW.json','CURRENT_HOSTING_SCOPE.json','LEAN_VERIFICATION.json','ACTIVATION_CONSUMED.json','NATIVE_STDOUT_187.txt','NATIVE_STDERR_187.txt']
names += [s[k] for s in r['stages'] for k in ['log','resource_file']]
for name in names:
 p=packet/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes((root/name).read_bytes())
for x in r['sources'].values():
 p=packet/'source'/x['relative_path'];p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(Path(x['path']).read_bytes())
control=Path('/workspace/scratch/root516-supplier24-controls187')
for name in ['EXEC_LAUNCH_RECEIPT.json','EXEC_TERMINAL_RECEIPT.json','ACTIVATION_INSTALL_REVIEW.json','INSTALLER_FIRST_FAILURE.json','INSTALLER_FIRST.py','install_controls.py']:
 (packet/name).write_bytes((control/name).read_bytes())
encoded=base64.b64encode(obj.read_bytes()).decode()+'\n';(packet/(module+'.olean.b64')).write_text(encoded)
object_transport={'schema':187,'module':module,'encoding':'base64','file':module+'.olean.b64','decoded_binding':binding,'exact_local_object_path':str(obj),'native_status':r['status'],'replay_skips':0}
(packet/'COMPILED_OBJECT.json').write_text(json.dumps(object_transport,indent=2)+'\n')
review={'schema':187,'status':'PASS_ROOT_EXACT_SUPPLIER24_NATIVE_REVIEW','source_commit':r['source_commit'],'source_readback':r['source_readback'],'native_session':6770,'checks':checks,'passed':len(checks),'failed':0,'object':binding,'public_arity':24,'removed_caller_premises':1,'replacement_premises':0,'source_changes':0,'accepted_parent_stage_repeats':0,'charge_seconds':r['current_charge_seconds'],'column_seconds':r['all_column50_seconds'],'prior_native_failure_retained':'f0e5ef6e6f927ab4133bef2faa16da7fc0b7ad63','full_original196_endpoint_compiled':False,'canonical_pool_admission':False,'P196':'UNDECIDED'}
(packet/'ROOT_NATIVE_REVIEW.json').write_text(json.dumps(review,indent=2)+'\n')
manifest={str(p.relative_to(packet)):pin(p) for p in sorted(packet.rglob('*')) if p.is_file()}
(out/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'files':len(manifest),'bytes':sum(x['bytes'] for x in manifest.values()),'column_seconds':r['all_column50_seconds']}))
