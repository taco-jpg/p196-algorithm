from pathlib import Path
import json,re,hashlib,gzip,base64,zlib,shutil
B=Path(__file__).resolve().parent;P=B/'packet'
M='NormalSixteenZeroNextNineExclusion';E='same_u26_nine_one_nine_zero_next_excludes_nine';G='eighteen_nine_with_high_B_forces_eighteen'
parent=Path('/workspace/scratch/cap-normal-sixteen-zero-return-successor-0002')
future=Path('/workspace/scratch/audit-complementary-future-nine-eighteen-nine-0001')
exclusion=Path('/workspace/scratch/cap-normal-sixteen-eighteen-nine-exclusion-0002')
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
names=lambda groups:[n for g in groups for n in g[1:g.index(':')].split()]
run=json.loads((B/'LEAN_VERIFICATION.json').read_text());assert run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and len(run['stages'])==3
s=(B/(M+'.lean')).read_text();a=(B/(M+'Audit.lean')).read_text();raw=(B/(M+'.olean')).read_bytes()
assert fp(s)==run['source'] and fp(a)==run['audit'] and fp(raw)==run['object']
own=[M+'.lean',M+'Audit.lean','NEW_HELPERS.lean.txt','PUBLIC_PROOF.lean.txt','BUILD_SOURCE.py','SEAL_COMPONENT.py','CHECK_COMPONENT_DATA.py','verify_three_stages.py','INPUT_OBJECT_BINDINGS.json','EXACT_PRIVATE_COPIES.json','PARENT_BOUNDARY_BINDING.json','PREEXECUTION.json','EXISTING_SUPPLIER_APPLICABILITY.json','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']
refs={
 'PARENT_SOURCE.lean':parent/'NormalSixteenZeroSuccessorAncestors.lean',
 'PARENT_AUDIT.lean':parent/'NormalSixteenZeroSuccessorAncestorsAudit.lean',
 'PARENT_LEAN_VERIFICATION.json':parent/'packet/LEAN_VERIFICATION.json',
 'PARENT_COMPONENT_REPORT.json':parent/'packet/COMPONENT_REPORT.json',
 'PARENT_PUBLICATION_COMPLETE.json':parent/'PUBLICATION_COMPLETE.json',
 'PARENT_SOURCE_READBACK.json':parent/'publication_readback/SOURCE_READBACK.json',
 'ORIGINAL49_SOURCE.lean':parent/'packet/references/ORIGINAL49_SOURCE.lean',
 'FUTURE_SOURCE.lean':future/'ComplementaryFutureNineEighteenNine.lean',
 'FUTURE_LEAN_VERIFICATION.json':future/'LEAN_VERIFICATION.json',
 'FUTURE_FINAL_HANDOFF.json':Path('/workspace/scratch/audit-u26-one-complementary-convergence34-components-0001/readback/FINAL_HANDOFF.json'),
 'EXCLUSION_SOURCE.lean':exclusion/'NormalSixteenEighteenNineExclusion.lean',
 'EXCLUSION_LEAN_VERIFICATION.json':exclusion/'packet/LEAN_VERIFICATION.json',
 'EXCLUSION_PUBLICATION_COMPLETE.json':exclusion/'PUBLICATION_COMPLETE.json'}
assert all((B/n).is_file() for n in own) and all(p.is_file() for p in refs.values())
P.mkdir(exist_ok=False)
for n in own:copy(B/n,n)
for n,p in refs.items():copy(p,'references/'+n)
put('REFERENCE_BINDINGS.json',dict(schema=1,parent=dict(commit='7df3fd4c9f3607f8a0ee1aa2a4b43e5378456a4d',root='research/checkpoints/f86-general-normal-sixteen-zero-successor-ancestors',readback_commit='6ab1c5276ff905b7e4b57fffe8a49d9d40ece2da',readback_root='research/checkpoints/f86-general-normal-sixteen-zero-successor-ancestors-readback'),future=dict(commit='70b215a6e9cbea71716d1f46552d29d154a1203d',root='research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-u26-one-convergence34-20261225',source='future_9_18_9/ComplementaryFutureNineEighteenNine.lean',readback_commit='85b281ab63e1f3b31807748d09e25322ce696748'),exclusion=dict(commit='4148902a127bd38ade971a74198f8e6ec0eeb33f',root='research/checkpoints/f86-general-normal-sixteen-eighteen-nine-exclusion',readback_commit='e369dac8d2927712b679773af21b494d794e7db7'),rows={n:fp(p.read_bytes()) for n,p in refs.items()}))
z=gzip.compress(raw,compresslevel=9,mtime=0);parts=[]
for i,off in enumerate(range(0,len(z),300000)):
 block=z[off:off+300000];t=base64.b64encode(block).decode()+'\n';n=f'object_segments/part-{i:04d}.txt';put(n,t);parts.append(dict(index=i,offset=off,path=n,encoded=fp(t),decoded=fp(block)))
put('OBJECT_ENCODING.json',dict(schema=1,encoding='ordered-gzip-base64-parts',object=fp(raw),raw_crc32=f'{zlib.crc32(raw)&0xffffffff:08x}',gzip=fp(z),gzip_crc32=f'{zlib.crc32(z)&0xffffffff:08x}',parts=parts,parts_count=len(parts),complete_gzip_members=1))
gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E);gg,cg,hg=interface(s,G);gag,cag,hag=interface(a,'literal_'+G)
assert gs==ga and len(names(gs))==51 and gg==gag and cg==cag and len(names(gg))==10
api=dict(schema=1,actual=dict(endpoint='P196.Research.'+M+'.'+E,source_header=hs,literal_audit_header=ha,argument_names=names(gs),argument_count=51),generic=dict(endpoint='P196.Research.'+M+'.'+G,source_header=hg,literal_audit_header=hag,argument_names=names(gg),argument_count=10),whole_parent_source_and_expanded_literal_conclusions_retained=True,new_actual_public_assumptions=[],new_public_predicate='EighteenReturnNextRows; fully expanded in literal audit')
put('PUBLIC_INTERFACES.json',api)
put('COMPONENT_REPORT.json',dict(schema=1,status=run['status'],module=M,endpoint=api['actual']['endpoint'],source=run['source'],audit=run['audit'],object=run['object'],public_interfaces=api,mathematical_consequence=dict(guard='Q30=9,U31=9,Q32=18,U33=12 in the SAME original49+hOne+hNine history',excluded=['Q35=9','U35=9'],Q34_eighteen_retained=True,eighteen_branch=dict(U35=12,P35=8,Matched_A_V_35_base=5,row_columns=['T35','R35','Q35','backU36','backT36','backR36'],rows=[[4,10,0,0,1,0],[5,12,5,1,1,1]]),generic='q_i=18,q_(i+1)=9 and the SAME growing B high cut1 force q_(i+2)=18.',generic_strict_room='i+2<L',actual_room='Inherited V>=37,L>=39 supplies36<L for the actual generic application at34.',contradiction='Q35=9 would force Q36=18 while SAME R35=9 gives lowR36=0 and highR36=1; the exact checked zero-low/high-one scalar excludes18.',arbitrary_iteration_claimed=False,realizability_claimed=False),selected_stages=run['stages'],current_source_actual_processes=3,total_component_actual_processes=3,failed_attempts=[],exact_private_copies=12,new_private_proofs=2,new_private_definitions=0,new_public_theorems=2,new_public_definitions=1,accepted_pool_change=0,provider_calls=0,old_Lean_or_DATA_suite_reruns=0,external_finite_enumeration_runs=0,external_finite_enumeration_repeated=False,full_original196_endpoint_compiled=False,independent_review_pending=True,P196='UNDECIDED'))
put('SOURCE_SCOPE.json',dict(schema=1,status='CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED',actual_arguments=51,generic_arguments=10,new_actual_public_assumptions=[],whole_parent_source_and_expanded_literal_conclusions_retained=True,exact_private_copies=12,new_private_proofs=2,new_private_definitions=0,new_public_theorems=2,new_public_definitions=1,total_declarations=17,all_native_limits=run['limits'],stage_metrics=run['metrics_contract'],affinity_selection=run['affinity_selection'],full5145_runtime_equivalence_established=False,native_gate_approval=False,original_provider_calls=0,P196='UNDECIDED'))
print(json.dumps(dict(files=len([p for p in P.rglob('*') if p.is_file()]),source=run['source'],audit=run['audit'],object=run['object'],parts=len(parts))))
