from pathlib import Path
import json,re,hashlib,gzip,base64,shutil
B=Path(__file__).resolve().parent;P=B/'packet';P.mkdir(exist_ok=False);M='NormalSixteenEighteenAncestors';E='same_u26_nine_one_nine_eighteen_ancestor_ports'
parent=Path('/workspace/scratch/cap-normal-sixteen-eighteen-nine-exclusion-0002');old=Path('/workspace/scratch/cap-normal-sixteen-eighteen-ancestors-0001');ret=Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002')
def fp(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def put(n,d):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def cp(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(s,p)
def statement(s,name):
 i=s.index('theorem '+name);end=s.index(':=',i);return s[i:end].rstrip()
for n in [M+'.lean','BUILD_SOURCE.py','SEAL_COMPONENT.py','verify_three_stages.py','INPUT_OBJECT_BINDINGS.json','EXACT_PRIVATE_COPIES.json','PARENT_BOUNDARY_BINDING.json','PREEXECUTION.json','EXACT_ATTEMPT2_REPAIR.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json']:cp(n,B/n)
cp(M+'Audit.lean',B/'audit_repair'/(M+'Audit.lean'))
for n in ['VERIFY_AUDIT_ONLY.py','EXACT_AUDIT_NAMESPACE_REPAIR.json','AUDIT_ONLY_VERIFICATION.json']:
 cp('audit_repair/'+n,B/'audit_repair'/n)
for n in ['imported_audit.log','imported_audit.resource.json']:cp(n,B/'audit_repair'/n)
for p in sorted(old.iterdir()):
 if p.is_file() and p.suffix!='.olean':cp('history/attempt1/'+p.name,p)
for n in [M+'Audit.lean','LEAN_VERIFICATION.json','imported_audit.log','imported_audit.resource.json']:cp('history/attempt2_initial_audit/'+n,B/n)
cp('history/initial_selected_verification.json',B/'audit_repair/SELECTED_VERIFICATION.json')
refs={
 'PARENT_SOURCE.lean':parent/'NormalSixteenEighteenNineExclusion.lean',
 'PARENT_AUDIT.lean':parent/'NormalSixteenEighteenNineExclusionAudit.lean',
 'PARENT_LEAN_VERIFICATION.json':parent/'LEAN_VERIFICATION.json',
 'PARENT_COMPONENT_REPORT.json':parent/'packet/COMPONENT_REPORT.json',
 'PARENT_PUBLICATION_COMPLETE.json':parent/'PUBLICATION_COMPLETE.json',
 'PARENT_SOURCE_READBACK.json':parent/'publication_readback/SOURCE_READBACK.json',
 'RETURN_SOURCE.lean':ret/'NormalSixteenNineReturn.lean',
 'NAMESPACE_OVERLAY.json':ret/'NAMESPACE_OVERLAY.json',
 'ORIGINAL49_SOURCE.lean':Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean'),
 'MATCHED_TRANSFER_SOURCE.lean':Path('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.lean'),
 'MATCHED_TERMINAL_ROOM_SOURCE.lean':Path('/workspace/scratch/root64-uniform-one-boundary/UniformOneBoundary.lean')}
for n,p in refs.items():cp('references/'+n,p)
source=(P/(M+'.lean')).read_text();audit=(P/(M+'Audit.lean')).read_text();bound=json.loads((P/'PARENT_BOUNDARY_BINDING.json').read_text())
interface={'schema':1,'endpoint':'P196.Research.'+M+'.'+E,'source_header':statement(source,E),'literal_audit_header':statement(audit,'literal_'+E),'argument_names':bound['arguments'],'argument_count':51,'entire_parent_conclusion_retained':True,'new_public_assumptions':[]}
put('PUBLIC_INTERFACES.json',interface)
selected=json.loads((B/'audit_repair/SELECTED_VERIFICATION.json').read_text());assert selected['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
selected['original_driver_launch_attempts']=selected['launch_attempts'];selected['original_driver_native_processes_started']=selected['native_processes_started'];selected['launch_attempts']=4;selected['native_processes_started']=4;selected['selected_successful_stages']=3;selected['total_all_attempts_processes']=5;selected['report_kind']='CURRENT_SELECTED_EVIDENCE_WITH_HONEST_CUMULATIVE_PROCESS_COUNTERS';selected['counter_qualification']='The original failed-audit driver launched three processes. One corrected audit-only process was added. Its successful compile and replay were reused without repetition; the earlier source attempt contributes one additional failed compile.'
assert selected['source']==fp(source) and selected['audit']==fp(audit)
put('LEAN_VERIFICATION.json',selected)
obj=(B/(M+'.olean')).read_bytes();assert selected['object']==fp(obj);z=gzip.compress(obj,mtime=0);parts=[]
for idx,start in enumerate(range(0,len(z),300000)):
 b=z[start:start+300000];t=base64.b64encode(b).decode()+'\n';name=f'object_segments/part-{idx:04d}.txt';p=P/name;p.parent.mkdir(exist_ok=True);p.write_text(t);parts.append({'index':idx,'offset':start,'path':name,'encoded':fp(t),'decoded':fp(b)})
put('OBJECT_ENCODING.json',{'schema':1,'format':'ordered-base64-chunks-of-one-gzip-member','object':fp(obj),'gzip':fp(z),'parts':parts})
put('REFERENCE_BINDINGS.json',{'schema':1,'parent':{'commit':'4148902a127bd38ade971a74198f8e6ec0eeb33f','root':'research/checkpoints/f86-general-normal-sixteen-eighteen-nine-exclusion','readback_commit':'e369dac8d2927712b679773af21b494d794e7db7','readback_root':'research/checkpoints/f86-general-normal-sixteen-eighteen-nine-exclusion-readback'},'return_parent':'795fb5306286ec20566128ddfab7f41b0fcf8f1f','original49_source':'15ea64a76d9641bc547817268a071e334e83b16a','rows':{n:fp(p.read_bytes()) for n,p in refs.items()}})
put('COMPONENT_REPORT.json',{'schema':1,'status':selected['status'],'source':selected['source'],'audit':selected['audit'],'object':selected['object'],'module':M,'endpoint':interface['endpoint'],'public_interfaces':interface,'actual_arguments':51,'original49_plus_hOne_hNine':True,'new_public_assumptions':[],'whole_parent_source_and_expanded_literal_conclusions_retained':True,'new_private_proofs':3,'exact_private_copies':7,'new_public_actual_join':1,'dependency_count':37,'axioms':selected['axioms'],'selected_stage_seconds':[x['seconds'] for x in selected['stages']],'mathematical_consequence':{'guard':'Q30=9 and U31=9 and Q32=18 in the existing SAME A/P/U history','bounds':'12<=U33<=14; U33=P33+10; lowP33=1; backP33=0','ports':[{'U33':12,'P33':2,'A33':9,'backA32':1,'backA33':0,'backA34':0,'lowA34':1,'new_width_claim':False},{'U33':13,'P33':3,'A33':'9*backA33','lowA34':'backA33','V_lower_bound':35,'L_lower_bound':37},{'U33':14,'P33':4,'A33':'1+9*backA33','lowA34':'backA33','V_lower_bound':35,'L_lower_bound':37}],'no_new_room_assumption':True,'lower_wrap_terminal_case_not_excluded':True},'failures':[{'path':'history/attempt1/LEAN_VERIFICATION.json','stage':'compile','seconds':31.9093158939977,'returncode':1,'timed_out':False,'error':'The lower u bound was not closed by broad omega; the selected proof explicitly splits u=10/11 and the one reflected bit before linear arithmetic.','new_object':None},{'path':'history/attempt2_initial_audit/LEAN_VERIFICATION.json','stage':'imported_audit','seconds':1.541731837001862,'returncode':1,'timed_out':False,'error':'The new endpoint call was unqualified in the inherited audit namespace. Only that call was fully qualified for the successful audit. Source/object/complete literal statement unchanged.'}],'selected_successful_stages':3,'selected_source_sequence_actual_processes':4,'total_component_actual_processes':5,'accepted_compile_or_replay_reruns':0,'old_Lean_or_DATA_suite_reruns':0,'provider_calls':0,'finite_enumerations':0,'independent_review':None,'full_original196_endpoint_compiled':False,'accepted_pool_change':0,'P196':'UNDECIDED'})
put('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED','module':M,'actual_arguments':51,'original49_plus_hOne_hNine':True,'exact_private_copies':7,'new_private_proofs':3,'public_join':1,'new_public_assumptions':[],'new_actual_width_premises':0,'whole_parent_conclusion_retained':True,'scope':'Owned normal Q16 / U29nine history; conditional Q30nine,U31nine,Q32eighteen branch only.','generic_transfer_and_terminal_room_reproofs':0,'no_uniform_corridor_or_realizability_assumption':True,'lower_wrap_room_not_invented':True,'native_gate_approval':False,'full_original196_endpoint_acceptance':False,'historical_full5145_runtime_equivalence_established':False,'original_provider_calls':0,'build_recipe':'BUILD_SOURCE.py reconstructs the selected proof source and the retained initial audit. Apply the exact call qualification in audit_repair/EXACT_AUDIT_NAMESPACE_REPAIR.json to obtain the selected literal audit.','preexecution_fields_are_historical_snapshots':True,'selected_stage_report':'LEAN_VERIFICATION.json','current_driver_and_failed_reports_retained':True,'P196':'UNDECIDED'})
print(json.dumps({'files_before_DATA':len([x for x in P.rglob('*') if x.is_file()]),'carrier_parts':len(parts),'object':selected['object'],'stages':[s['seconds'] for s in selected['stages']]}))
