from pathlib import Path
import json,re,hashlib,gzip,base64,zlib,shutil
B=Path(__file__).resolve().parent;P=B/'packet'
M='NormalSixteenZeroSuccessorAncestors';E='same_u26_nine_one_nine_zero_successor_ancestors'
parent=Path('/workspace/scratch/cap-normal-sixteen-zero-return-recurrence-0001')
ancestor=Path('/workspace/scratch/cap-normal-sixteen-next-ancestor-0002')
future=Path('/workspace/scratch/cap-normal-sixteen-eighteen-future-support-0002')
failed=Path('/workspace/scratch/cap-normal-sixteen-zero-return-successor-0001')
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def put(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();p.write_text(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def copy(src,dst):
 p=P/dst;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists();shutil.copyfile(src,p)
def span(s,n):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s))
 for i,m in enumerate(ms):
  if m.group(1)==n:return s[m.start():ms[i+1].start() if i+1<len(ms) else s.index('#print axioms',m.start())]
 raise ValueError(n)
def interface(s,n):
 h=span(s,n).split(':=',1)[0].rstrip();i=h.index('(');groups=[]
 while i<len(h):
  if h[i]==':':return groups,h[i+1:].strip(),h
  if h[i]!='(':i+=1;continue
  a=i;i+=1;d=1
  while d:d+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[a:i])
 raise ValueError(n)
run=json.loads((B/'LEAN_VERIFICATION.json').read_text());assert run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and len(run['stages'])==3
s=(B/(M+'.lean')).read_text();a=(B/(M+'Audit.lean')).read_text();raw=(B/(M+'.olean')).read_bytes()
assert fp(s)==run['source'] and fp(a)==run['audit'] and fp(raw)==run['object'];P.mkdir(exist_ok=False)
for n in [M+'.lean',M+'Audit.lean','NEW_HELPERS.lean.txt','PUBLIC_PROOF.lean.txt','BUILD_SOURCE.py','SEAL_COMPONENT.py','CHECK_COMPONENT_DATA.py','verify_three_stages.py','INPUT_OBJECT_BINDINGS.json','EXACT_PRIVATE_COPIES.json','PARENT_BOUNDARY_BINDING.json','PREEXECUTION.json','ATTEMPT2_PREPARATION.json','EXACT_ATTEMPT2_REPAIR.json','ENUMERATE_CURRENT.py','CURRENT_ENUMERATION.json','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']:copy(B/n,n)
refs={
 'PARENT_SOURCE.lean':parent/'NormalSixteenZeroReturnRecurrence.lean',
 'PARENT_AUDIT.lean':parent/'NormalSixteenZeroReturnRecurrenceAudit.lean',
 'PARENT_LEAN_VERIFICATION.json':parent/'packet/LEAN_VERIFICATION.json',
 'PARENT_COMPONENT_REPORT.json':parent/'packet/COMPONENT_REPORT.json',
 'PARENT_PUBLICATION_COMPLETE.json':parent/'PUBLICATION_COMPLETE.json',
 'PARENT_SOURCE_READBACK.json':parent/'publication_readback/SOURCE_READBACK.json',
 'ORIGINAL49_SOURCE.lean':parent/'packet/references/ORIGINAL49_SOURCE.lean',
 'ANCESTOR_SOURCE.lean':ancestor/'NormalSixteenNextAncestor.lean',
 'ANCESTOR_LEAN_VERIFICATION.json':ancestor/'packet/LEAN_VERIFICATION.json',
 'ANCESTOR_FINAL_HANDOFF.json':ancestor/'publication_readback/FINAL_HANDOFF.json',
 'FUTURE_SOURCE.lean':future/'NormalSixteenEighteenFutureSupport.lean',
 'FUTURE_LEAN_VERIFICATION.json':future/'packet/LEAN_VERIFICATION.json',
 'FUTURE_FINAL_HANDOFF.json':future/'readback/FINAL_HANDOFF.json',
 'ENUMERATION_INPUT_REPORT.json':Path('/workspace/scratch/cap-normal-sixteen-zero-future-return-0001/packet/COMPONENT_REPORT.json')}
for n,p in refs.items():copy(p,'references/'+n)
put('REFERENCE_BINDINGS.json',dict(schema=1,parent=dict(commit='1bc66dbd24de1786078fa4eefc3528d72f3249b1',root='research/checkpoints/f86-general-normal-sixteen-zero-return-recurrence',readback_commit='76a5135188112487776bc99d417d4e83b871ab91',readback_root='research/checkpoints/f86-general-normal-sixteen-zero-return-recurrence-readback'),ancestor=dict(commit='92d4934d1c07a1324915a5ec3f834efde9fcb23b',readback_commit='a6e3926a9c7d741a5fb7e994fe0ddbec687a6302'),future=dict(commit='46981b757278e5ff93c91e85c31f596ea9ebc63e',readback_commit='53202fea43050285994af2180dc1edae7534f1c5'),rows={n:fp(p.read_bytes()) for n,p in refs.items()}))
oldnames=[M+'.lean',M+'Audit.lean','NEW_HELPERS.lean.txt','PUBLIC_PROOF.lean.txt','BUILD_SOURCE.py','verify_three_stages.py','INPUT_OBJECT_BINDINGS.json','EXACT_PRIVATE_COPIES.json','PARENT_BOUNDARY_BINDING.json','PREEXECUTION.json','LEAN_VERIFICATION.json','compile.log','compile.resource.json']
for n in oldnames:copy(failed/n,'history/attempt1/'+n)
prior=json.loads((failed/'LEAN_VERIFICATION.json').read_text());assert prior['status']=='FAILED' and prior['native_processes_started']==1 and len(prior['stages'])==1 and 'object' not in prior
put('FAILED_ATTEMPT_BINDINGS.json',dict(schema=1,attempt=1,directory=str(failed),complete_preserved_paths={n:fp((failed/n).read_bytes()) for n in oldnames},actual_processes=1,stages=prior['stages'],object_created=False,official_replay_started=False,imported_audit_started=False,observed='The first proof left valid ZeroNextShape leaves unopened and four selected p equalities were not discharged by omega. Compiler rc1, not timeout; sorryAx print rejected.',no_rerun=True))
z=gzip.compress(raw,compresslevel=9,mtime=0);parts=[]
for i,off in enumerate(range(0,len(z),300000)):
 block=z[off:off+300000];t=base64.b64encode(block).decode()+'\n';n=f'object_segments/part-{i:04d}.txt';put(n,t);parts.append(dict(index=i,offset=off,path=n,encoded=fp(t),decoded=fp(block)))
put('OBJECT_ENCODING.json',dict(schema=1,encoding='ordered-gzip-base64-parts',object=fp(raw),raw_crc32=f'{zlib.crc32(raw)&0xffffffff:08x}',gzip=fp(z),gzip_crc32=f'{zlib.crc32(z)&0xffffffff:08x}',parts=parts,parts_count=len(parts),complete_gzip_members=1))
gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E)
names=lambda groups:[n for g in groups for n in g[1:g.index(':')].split()]
assert gs==ga and len(names(gs))==51
api=dict(schema=1,actual=dict(endpoint='P196.Research.'+M+'.'+E,source_header=hs,literal_audit_header=ha,argument_names=names(gs),argument_count=51),whole_parent_source_and_expanded_literal_conclusions_retained=True,new_actual_public_assumptions=[],new_public_predicate='AncestorReturnPorts; fully expanded in literal audit')
put('PUBLIC_INTERFACES.json',api)
put('COMPONENT_REPORT.json',dict(schema=1,status=run['status'],module=M,endpoint=api['actual']['endpoint'],source=run['source'],audit=run['audit'],object=run['object'],public_interfaces=api,mathematical_consequence=dict(guard='Q30=9,U31=9,Q32=18,U33=12 in the SAME original49+hOne+hNine history',remaining_previous_rows=[[4,9,9,9,0,1,0],[5,12,4,9,1,0,0],[6,14,8,18,1,0,1]],ports_columns=['U34','Q34_if_fixed','U35','P35','matched_base35'],ports=[[4,None,5,3,2],[5,None,10,7,5],[6,18,9,5,2],[6,18,12,8,5]],same_ancestors='Matched A V 35 (P35-A34)',V_lower_bound=37,L_lower_bound=39,lowP36=0,backP35=0,Q34_eighteen_retained=True,conditional_return='If Q35=0, the checked ZeroReturnFrame recurrence applies at36: separate Q37 supports and Q37=0 implies ZeroReturnFrame at38.',actual_room='matched_terminal_room derives V>=37/L>=39 from the SAME matched A35 witness; 38<L follows.',arbitrary_iteration_claimed=False,realizability_claimed=False),selected_stages=run['stages'],current_source_actual_processes=3,total_component_actual_processes=4,failed_attempts=[dict(attempt=1,report='history/attempt1/LEAN_VERIFICATION.json',processes=1)],exact_private_copies=9,new_private_proofs=3,new_private_definitions=1,new_public_theorems=1,new_public_definitions=1,accepted_pool_change=0,provider_calls=0,old_Lean_or_DATA_suite_reruns=0,external_finite_enumeration_runs=1,external_finite_enumeration_repeated=False,full_original196_endpoint_compiled=False,independent_review_pending=True,P196='UNDECIDED'))
put('SOURCE_SCOPE.json',dict(schema=1,status='CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED',actual_arguments=51,new_actual_public_assumptions=[],whole_parent_source_and_expanded_literal_conclusions_retained=True,exact_private_copies=9,new_private_proofs=3,new_private_definitions=1,new_public_theorems=1,new_public_definitions=1,total_declarations=15,all_native_limits=run['limits'],stage_metrics=run['metrics_contract'],full5145_runtime_equivalence_established=False,native_gate_approval=False,original_provider_calls=0,P196='UNDECIDED'))
print(json.dumps(dict(files=len([p for p in P.rglob('*') if p.is_file()]),source=run['source'],audit=run['audit'],object=run['object'],parts=len(parts))))
