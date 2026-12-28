from pathlib import Path
import hashlib,json,shutil,re
B=Path(__file__).resolve().parent;P=B/'pending_packet'
D=B.parent/'cap-normal-sixteen-upper-four-successor-diagnostic-0001'
parent=B.parent/'cap-normal-sixteen-five-upper-four-0001';M='NormalSixteenUpperFourSuccessor'
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def put(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_text(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def copy(p,n):
 t=P/n;t.parent.mkdir(parents=True,exist_ok=True);assert not t.exists();shutil.copyfile(p,t)
assert not P.exists();P.mkdir()
own=[M+'.lean',M+'Audit.lean','NEW_HELPERS.lean.txt','PUBLIC_PROOF.lean.txt','BUILD_SOURCE.py','BUILD_PROGRESS_DIAGNOSTIC.py','INPUT_OBJECT_BINDINGS.json','EXACT_PRIVATE_COPIES.json','PARENT_BOUNDARY_BINDING.json','PREEXECUTION.json','NEW_ARITHMETIC_CHECK.py','NEW_ARITHMETIC_CHECK.json','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','SEAL_PENDING.py']
diag=[M+'.lean',M+'Audit.lean','ORIGINAL_SOURCE.lean.txt','INSTRUMENTATION_DELTA.json','PREEXECUTION.json','INPUT_OBJECT_BINDINGS.json','verify_diagnostic.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json']
for n in own:copy(B/n,n)
for n in diag:copy(D/n,'diagnostic/'+n)
refs={'PARENT_SOURCE.lean':parent/'NormalSixteenFiveUpperFour.lean','PARENT_AUDIT.lean':parent/'NormalSixteenFiveUpperFourAudit.lean','PARENT_LEAN_VERIFICATION.json':parent/'LEAN_VERIFICATION.json','PARENT_SOURCE_READBACK.json':parent/'readback/SOURCE_READBACK.json','PARENT_PUBLICATION_COMPLETE.json':parent/'PUBLICATION_COMPLETE.json','FUTURE_NINE_FRAME_SOURCE.lean':Path('/workspace/scratch/uniform-future-nine-frame-0001/FutureNineFrame.lean'),'TERMINAL_ROOM_SOURCE.lean':Path('/workspace/scratch/root64-uniform-one-boundary/UniformOneBoundary.lean')}
for n,p in refs.items():copy(p,'references/'+n)
put('REFERENCE_BINDINGS.json',dict(schema=1,parent_commit='acebaf87da9f71c9973b98e4e0caa7c9a3f01c28',parent_readback='db0840da1a703f04b79859ffaf4c73dc4aecdeca',rows={n:fp(p.read_bytes()) for n,p in refs.items()}))
r=json.loads((B/'LEAN_VERIFICATION.json').read_text());d=json.loads((D/'LEAN_VERIFICATION.json').read_text())
assert r['status']==d['status']=='FAILED' and len(r['stages'])==len(d['stages'])==1
assert r['native_processes_started']==d['native_processes_started']==1
assert not (B/(M+'.olean')).exists() and not (D/(M+'.olean')).exists()
put('PENDING_COMPONENT_REPORT.json',dict(schema=1,status='PENDING_NO_OBJECT_TWO_BOUNDED_TIMEOUTS',source=r['source'],audit=r['audit'],diagnostic_source=d['source'],arguments=51,new_public_assumptions=[],whole_parent_source_and_expanded_literal_conclusions_retained=True,source_compile_accepted=False,official_replay_runs=0,expanded_audit_runs=0,object=None,original_source_attempt=dict(report='LEAN_VERIFICATION.json',report_binding=fp((B/'LEAN_VERIFICATION.json').read_bytes()),stage=r['stages'][0]),diagnostic_attempt=dict(report='diagnostic/LEAN_VERIFICATION.json',report_binding=fp((D/'LEAN_VERIFICATION.json').read_bytes()),stage=d['stages'][0],markers_present=d['physical_markers_present'],declaration_identified=None),total_native_processes=2,total_compile_wait_seconds=sum(x['stages'][0]['wait_seconds'] for x in [r,d]),total_compile_combined_seconds=sum(x['stages'][0]['seconds'] for x in [r,d]),total_child_cpu={k:sum(x['stages'][0]['child_cpu_delta'][k] for x in [r,d]) for k in ['user_seconds','system_seconds']},failure_causes='UNESTABLISHED',same_49_dependency_objects_unchanged=True,full5145_runtime_equivalence_established=False,accepted_pool_change=0,provider_calls=0,old_stage_reruns=0,historical_enumeration_repeats=0,new_arithmetic=dict(report='NEW_ARITHMETIC_CHECK.json',triple_ports=80,ancestor_ports=20,executions=1,Lean_acceptance=False),native_launch_hold='No further native launches until Root full147 is terminal; diagnostic was already running when the hold arrived.',next_action='Keep the source pending; no proof hotspot is established by a diagnostic which emitted no first marker.',P196='UNDECIDED'))
print(json.dumps(dict(files=len([p for p in P.rglob('*') if p.is_file()]),source=r['source'],audit=r['audit'],total_native_processes=2,status='PENDING')))
