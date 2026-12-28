from pathlib import Path
import base64,gzip,json,shutil,zlib
from CHECK_COMPONENT_DATA import fp,interface,names,spans
B=Path(__file__).resolve().parent;P=B/'packet'
M='NormalSixteenFiveUpperFour';E='same_u26_nine_one_nine_five_upper_four';G='nine_with_next_carry_one_support'
parent=Path('/workspace/scratch/cap-normal-sixteen-five-next-ports-0001')
def put(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_text(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def copy(p,n):
 t=P/n;t.parent.mkdir(parents=True,exist_ok=True);assert not t.exists();shutil.copyfile(p,t)
run=json.loads((B/'LEAN_VERIFICATION.json').read_text());assert run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and run['native_processes_started']==3
s=(B/(M+'.lean')).read_text();a=(B/(M+'Audit.lean')).read_text();raw=(B/(M+'.olean')).read_bytes()
assert fp(s)==run['source'] and fp(a)==run['audit'] and fp(raw)==run['object']
gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E);gg,cg,hg=interface(s,G);gl,cl,hl=interface(a,'literal_'+G)
assert gs==ga and len(names(gs))==51 and gg==gl and len(names(gg))==16
bound=json.loads((B/'PARENT_BOUNDARY_BINDING.json').read_text())
bound['generic_frame_expansion']='''(q (i + 1) = 9 ∧ carry q (i + 1) = 0 ∧ carry q (L - (i + 1)) = 1 ∧
        nextColumns q L (i + 1) = 9 ∧ carry (nextColumns q L) (i + 1) = 1 ∧
        carry (nextColumns (nextColumns q L) (L + 1)) (i + 1) = 0)'''
bound['actual_frame_expansion']='''(Q U L 38 = 9 ∧ carry (Q U L) 38 = 0 ∧ carry (Q U L) (L - 38) = 1 ∧
            nextColumns (Q U L) L 38 = 9 ∧ carry (nextColumns (Q U L) L) 38 = 1 ∧
            carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 38 = 0)'''
assert cg.replace('P196.Research.FutureNineFrame.Frame q L (i + 1)',bound['generic_frame_expansion'])==cl
refs={'PARENT_SOURCE.lean':parent/'NormalSixteenFiveNextPorts.lean','PARENT_AUDIT.lean':parent/'NormalSixteenFiveNextPortsAudit.lean','PARENT_LEAN_VERIFICATION.json':parent/'packet/LEAN_VERIFICATION.json','PARENT_COMPONENT_REPORT.json':parent/'packet/COMPONENT_REPORT.json','PARENT_PUBLICATION_COMPLETE.json':parent/'PUBLICATION_COMPLETE.json','PARENT_SOURCE_READBACK.json':parent/'readback/SOURCE_READBACK.json','ORIGINAL49_SOURCE.lean':parent/'packet/references/ORIGINAL49_SOURCE.lean','UPPER_ONE_SOURCE.lean':Path('/workspace/scratch/uniform-upper-one-successor-0001/UpperMismatchOneSuccessor.lean'),'FOUR_TRANSITION_SOURCE.lean':Path('/workspace/scratch/uniform-future-nine-four-transition-0001/FutureNineFourTransition.lean')}
own=[M+'.lean',M+'Audit.lean','NEW_HELPERS.lean.txt','PUBLIC_PROOF.lean.txt','BUILD_SOURCE.py','CHECK_COMPONENT_DATA.py','SEAL_COMPONENT.py','verify_three_stages.py','INPUT_OBJECT_BINDINGS.json','EXACT_PRIVATE_COPIES.json','PREEXECUTION.json','NEW_ARITHMETIC_CHECK.py','NEW_ARITHMETIC_CHECK.json','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']
assert all((B/n).is_file() for n in own) and all(p.is_file() for p in refs.values())
P.mkdir(exist_ok=False)
for n in own:copy(B/n,n)
put('PARENT_BOUNDARY_BINDING.json',bound)
for n,p in refs.items():copy(p,'references/'+n)
put('REFERENCE_BINDINGS.json',dict(schema=1,parent=dict(commit='e81bdd8c2abd5573ad7b4d4cb32066c69d6e089d',root='research/checkpoints/f86-general-normal-sixteen-five-next-ports',readback_commit='22d1669e1f6a3cf4eee9349d5a6b7aff4819da56',readback_root='research/checkpoints/f86-general-normal-sixteen-five-next-ports-readback'),parent_audit_qualification='The exact parent object passed compilation and official replay; its first plain expanded audit timed out with cause unestablished. A separately authorized five-marker audit preserved all types/applications by exact stripping inverse and completed. Current source uses the identical object; no parent stage is repeated.',supplier_applicability=dict(upper_one='The saved UpperMismatchOneSuccessor theorem requires U_i=1 and a distinct StateFrame, so it is not applicable to current U37=4.',four_transition='The saved FourTransition next state has lowR=0/highR=1, while the actual current row38 has lowR=1/highR=0. No direct application or claimed equivalence.'),rows={n:fp(p.read_bytes()) for n,p in refs.items()}))
z=gzip.compress(raw,compresslevel=9,mtime=0);parts=[]
for i,off in enumerate(range(0,len(z),300000)):
 block=z[off:off+300000];t=base64.b64encode(block).decode()+'\n';n=f'object_segments/part-{i:04d}.txt';put(n,t);parts.append(dict(index=i,offset=off,path=n,encoded=fp(t),decoded=fp(block)))
put('OBJECT_ENCODING.json',dict(schema=1,encoding='ordered-gzip-base64-parts',object=fp(raw),raw_crc32=f'{zlib.crc32(raw)&0xffffffff:08x}',gzip=fp(z),gzip_crc32=f'{zlib.crc32(z)&0xffffffff:08x}',parts=parts,parts_count=len(parts),complete_gzip_members=1))
api=dict(schema=1,actual=dict(endpoint='P196.Research.'+M+'.'+E,source_header=hs,literal_audit_header=ha,argument_names=names(gs),argument_count=51),generic=dict(endpoint='P196.Research.'+M+'.'+G,source_header=hg,literal_audit_header=hl,argument_names=names(gg),argument_count=16),whole_parent_source_and_expanded_literal_conclusions_retained=True,new_actual_public_assumptions=[])
put('PUBLIC_INTERFACES.json',api)
math=dict(guard='Q30=9,U31=9,Q32=18,U33=12,Q34=18,Q35=5 in the SAME original49+hOne+hNine history',Q37_nine_consequence=dict(Q38_support=[9,10,11,14,15,16],lowB38=1,nine_next='Q38=9 implies backQ38=1,B38=9 and lowC38=1-backB39.',existing_frame_entry='Q38=9 and reflected B39=1 imply the exact existing FutureNineFrame at38; this carry guard is not assumed.'),U37_four_consequence=dict(P37=14,row38=[4,9,9,9],low_UTR38=[0,1,1],back_UTR39=[1,0,0],A38=9,P38=9,lowA39=0,backA38=1,backA39=1,lowP39=1,backP38=0,backP39=0,V_lower_bound=40,L_lower_bound=42,U39='(P39+1)%10+9',U39_lower_bound=9),whole_parent_retained=True,other_nine_row37_alternatives_retained=True,actual_room='Inherited V>=39,L>=41 permits all row38 equations. Actual lowA39=0 contradicts growth at the only possible boundary V=39; hence V>=40,L>=42, supplying row39 room without a public width premise.',arbitrary_iteration_claimed=False,realizability_claimed=False)
put('COMPONENT_REPORT.json',dict(schema=1,status=run['status'],module=M,endpoint=api['actual']['endpoint'],source=run['source'],audit=run['audit'],object=run['object'],public_interfaces=api,mathematical_consequence=math,selected_stages=run['stages'],current_source_actual_processes=3,total_component_actual_processes=3,failed_attempts=[],exact_private_copies=8,new_private_proofs=7,new_private_definitions=0,new_public_theorems=2,new_public_definitions=0,accepted_pool_change=0,provider_calls=0,old_Lean_or_DATA_suite_reruns=0,external_finite_enumeration_runs=1,external_finite_enumeration_repeated=False,saved_arithmetic_report=fp((B/'NEW_ARITHMETIC_CHECK.json').read_bytes()),full_original196_endpoint_compiled=False,independent_review_pending=True,P196='UNDECIDED'))
put('SOURCE_SCOPE.json',dict(schema=1,status='CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED',actual_arguments=51,generic_arguments=16,new_actual_public_assumptions=[],whole_parent_source_and_expanded_literal_conclusions_retained=True,exact_private_copies=8,new_private_proofs=7,new_private_definitions=0,new_public_theorems=2,new_public_definitions=0,total_declarations=17,all_native_limits=run['limits'],stage_metrics=run['metrics_contract'],affinity_selection=run['affinity_selection'],full5145_runtime_equivalence_established=False,native_gate_approval=False,original_provider_calls=0,P196='UNDECIDED'))
print(json.dumps(dict(files=len([p for p in P.rglob('*') if p.is_file()]),source=run['source'],audit=run['audit'],object=run['object'],parts=len(parts))))
