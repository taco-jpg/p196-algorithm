from pathlib import Path
import json,gzip,base64,zlib,shutil
from CHECK_COMPONENT_DATA import fp,interface,names
B=Path(__file__).resolve().parent;P=B/'packet'
M='NormalSixteenFiveNextPorts';E='same_u26_nine_one_nine_five_next_ports';G='nine_after_five_next_support'
parent=Path('/workspace/scratch/cap-normal-sixteen-eighteen-five-return-0002')
boundary=Path('/workspace/scratch/root64-uniform-one-boundary')
def put(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_text(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def copy(src,dst):
 p=P/dst;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();shutil.copyfile(src,p)
run=json.loads((B/'SELECTED_THREE_STAGE_VERIFICATION.json').read_text());assert run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXACT_INSTRUMENTED_EXPANDED_LITERAL_AUDIT' and len(run['stages'])==3
s=(B/(M+'.lean')).read_text();a=(B/(M+'Audit.lean')).read_text();raw=(B/(M+'.olean')).read_bytes()
assert fp(s)==run['source'] and fp(a)==run['audit'] and fp(raw)==run['object']
own=[M+'.lean',M+'Audit.lean','NEW_HELPERS.lean.txt','PUBLIC_PROOF.lean.txt','BUILD_SOURCE.py','PREPARE_METADATA.py','SEAL_COMPONENT.py','CHECK_COMPONENT_DATA.py','verify_three_stages.py','INPUT_OBJECT_BINDINGS.json','EXACT_PRIVATE_COPIES.json','PARENT_BOUNDARY_BINDING.json','PREEXECUTION.json','NEW_PORT_ENUMERATION.py','NEW_PORT_ENUMERATION.json','SELECTED_THREE_STAGE_VERIFICATION.json','PREPARE_AFTER_DIAGNOSTIC.py','CURRENT_SEAL_COMPONENT.py','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json']
refs={'PARENT_SOURCE.lean':parent/'NormalSixteenEighteenFiveReturn.lean','PARENT_AUDIT.lean':parent/'NormalSixteenEighteenFiveReturnAudit.lean','PARENT_LEAN_VERIFICATION.json':parent/'packet/LEAN_VERIFICATION.json','PARENT_COMPONENT_REPORT.json':parent/'packet/COMPONENT_REPORT.json','PARENT_PUBLICATION_COMPLETE.json':parent/'PUBLICATION_COMPLETE.json','PARENT_SOURCE_READBACK.json':parent/'publication_readback/SOURCE_READBACK.json','ORIGINAL49_SOURCE.lean':parent/'packet/references/ORIGINAL49_SOURCE.lean','TERMINAL_ROOM_SOURCE.lean':boundary/'UniformOneBoundary.lean','TERMINAL_ROOM_LEAN_VERIFICATION.json':boundary/'LEAN_VERIFICATION.json'}
assert all((B/n).is_file() for n in own) and all(p.is_file() for p in refs.values())
P.mkdir(exist_ok=False)
for n in own:copy(B/n,n)
copy(B/'SELECTED_THREE_STAGE_VERIFICATION.json','LEAN_VERIFICATION.json')
for n in ['LEAN_VERIFICATION.json','imported_audit.log','imported_audit.resource.json']:
 copy(B/n,'history/attempt1/'+n)
D=Path('/workspace/scratch/cap-normal-sixteen-five-next-audit-diagnostic-0001')
for p in sorted(D.rglob('*')):
 if p.is_file():copy(p,'diagnostic/'+str(p.relative_to(D)))
for p in sorted((B/'author_preparation_history').iterdir()):copy(p,'history/author_preparation/'+p.name)
for n,p in refs.items():copy(p,'references/'+n)
put('REFERENCE_BINDINGS.json',dict(schema=1,parent=dict(commit='0f92c0924e10fea3c6a455529502c3a460f435f2',root='research/checkpoints/f86-general-normal-sixteen-eighteen-five-return',readback_commit='b0e3e74f8546c1ec53bf1227be8fc2aa8d7aca70',readback_root='research/checkpoints/f86-general-normal-sixteen-eighteen-five-return-readback'),terminal_room=dict(module='UniformOneBoundary',endpoint='matched_terminal_room',scope='Exact previously checked public endpoint, reused without a native rerun.'),rows={n:fp(p.read_bytes()) for n,p in refs.items()}))
z=gzip.compress(raw,compresslevel=9,mtime=0);parts=[]
for i,off in enumerate(range(0,len(z),300000)):
 block=z[off:off+300000];t=base64.b64encode(block).decode()+'\n';n=f'object_segments/part-{i:04d}.txt';put(n,t);parts.append(dict(index=i,offset=off,path=n,encoded=fp(t),decoded=fp(block)))
put('OBJECT_ENCODING.json',dict(schema=1,encoding='ordered-gzip-base64-parts',object=fp(raw),raw_crc32=f'{zlib.crc32(raw)&0xffffffff:08x}',gzip=fp(z),gzip_crc32=f'{zlib.crc32(z)&0xffffffff:08x}',parts=parts,parts_count=len(parts),complete_gzip_members=1))
gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E);assert gs==ga and len(names(gs))==51
gg,cg,hg=interface(s,G);gag,cag,hag=interface(a,'literal_'+G);assert gg==gag and len(names(gg))==16
api=dict(schema=1,actual=dict(endpoint='P196.Research.'+M+'.'+E,source_header=hs,literal_audit_header=ha,argument_names=names(gs),argument_count=51),generic=dict(endpoint='P196.Research.'+M+'.'+G,source_header=hg,literal_audit_header=hag,argument_names=names(gg),argument_count=16),whole_parent_source_and_expanded_literal_conclusions_retained=True,new_actual_public_assumptions=[])
put('PUBLIC_INTERFACES.json',api)
enumeration=json.loads((B/'NEW_PORT_ENUMERATION.json').read_text())
put('COMPONENT_REPORT.json',dict(schema=1,status=run['status'],module=M,endpoint=api['actual']['endpoint'],source=run['source'],audit=run['audit'],object=run['object'],public_interfaces=api,mathematical_consequence=dict(guard='Q30=9,U31=9,Q32=18,U33=12,Q34=18,Q35=5 in the SAME original49+hOne+hNine history',row37_alternatives=enumeration['triple_rows'],U37_support=[0,1,4,9],Q37_support=[7,9,10,11,14,15,16],P37_support=[9,10,11,14],normal_matching='P37<=11 implies Matched A37 base(P37-4)',upper_wrap='P37=14 implies A37=9,lowA38=0,backA36=0,backA37=backA38=1',V_lower_bound=39,L_lower_bound=41,lowP38='P37/10',lowB37=1,Q37_nine='backQ37=1,B37=9,lowC37=1',standard_future_nine_frame_at37=False,whole_parent_retained=True,actual_room='At36 the generic uses inherited L>=40. Normal matched A37 or the explicit upper-wrap lowA38=0 excludes V=38, yielding V>=39 and L>=41.',arbitrary_iteration_claimed=False,realizability_claimed=False),saved_arithmetic_report=fp((B/'NEW_PORT_ENUMERATION.json').read_bytes()),selected_stages=run['stages'],current_source_actual_processes=4,total_component_actual_processes=4,failed_attempts=[dict(stage='imported_audit',report='history/attempt1/LEAN_VERIFICATION.json',processes=1,timeout=True)],effective_audit=run['effective_audit'],original_uninstrumented_audit_remains_failed=True,original_timeout_cause='UNESTABLISHED',authorized_marker_diagnostic_processes=1,successful_stage_repetitions=0,exact_private_copies=6,new_private_proofs=8,new_private_definitions=0,new_public_theorems=2,new_public_definitions=2,accepted_pool_change=0,provider_calls=0,old_Lean_or_DATA_suite_reruns=0,external_finite_enumeration_runs=1,external_finite_enumeration_repeated=False,full_original196_endpoint_compiled=False,independent_review_pending=True,P196='UNDECIDED'))
put('SOURCE_SCOPE.json',dict(schema=1,status='CHECKED_CONDITIONAL_COMPONENT_WITH_EXACT_INSTRUMENTED_AUDIT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED',actual_arguments=51,generic_arguments=16,new_actual_public_assumptions=[],whole_parent_source_and_expanded_literal_conclusions_retained=True,exact_private_copies=6,new_private_proofs=8,new_private_definitions=0,new_public_theorems=2,new_public_definitions=2,total_declarations=18,all_native_limits=run['limits'],stage_metrics=run['metrics_contract'],affinity_selection=run['affinity_selection'],full5145_runtime_equivalence_established=False,native_gate_approval=False,original_provider_calls=0,P196='UNDECIDED'))
print(json.dumps(dict(files=len([p for p in P.rglob('*') if p.is_file()]),source=run['source'],audit=run['audit'],object=run['object'],parts=len(parts))))
