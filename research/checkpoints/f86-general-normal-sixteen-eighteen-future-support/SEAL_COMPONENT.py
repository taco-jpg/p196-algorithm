from pathlib import Path
import json,re,hashlib,gzip,base64,zlib,shutil
B=Path(__file__).resolve().parent;P=B/'packet';P.mkdir(exist_ok=False)
M='NormalSixteenEighteenFutureSupport';E='same_u26_nine_one_nine_eighteen_future_support'
parent=Path('/workspace/scratch/cap-normal-sixteen-eighteen-ancestors-0002')
first=Path('/workspace/scratch/cap-normal-sixteen-eighteen-future-support-0001')
generic=Path('/workspace/scratch/audit-complementary-future-nine-eighteen-nine-0001')
older=Path('/workspace/scratch/cap-normal-sixteen-eighteen-nine-exclusion-0002')
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def put(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists()
 p.write_text(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n')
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
assert fp(s)==run['source'] and fp(a)==run['audit'] and fp(raw)==run['object']
for n in [M+'.lean',M+'Audit.lean','BUILD_SOURCE.py','SEAL_COMPONENT.py','verify_three_stages.py','INPUT_OBJECT_BINDINGS.json','EXACT_PRIVATE_COPIES.json','PARENT_BOUNDARY_BINDING.json','EXACT_INDEX_NORMALIZATION_REPAIR.json','PREEXECUTION.json','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']:copy(B/n,n)
for p in sorted(first.iterdir()):
 if p.is_file():copy(p,'history/attempt1/'+p.name)
refs={'PARENT_SOURCE.lean':parent/( 'NormalSixteenEighteenAncestors.lean'),'PARENT_AUDIT.lean':parent/'audit_repair/NormalSixteenEighteenAncestorsAudit.lean','PARENT_LEAN_VERIFICATION.json':parent/'packet/LEAN_VERIFICATION.json','PARENT_COMPONENT_REPORT.json':parent/'packet/COMPONENT_REPORT.json','PARENT_PUBLICATION_COMPLETE.json':parent/'PUBLICATION_COMPLETE.json','PARENT_SOURCE_READBACK.json':parent/'readback/SOURCE_READBACK.json','ORIGINAL49_SOURCE.lean':parent/'packet/references/ORIGINAL49_SOURCE.lean','GENERIC_NINE_EIGHTEEN_NINE_SOURCE.lean':generic/'ComplementaryFutureNineEighteenNine.lean','OLDER_EXCLUSION_SOURCE.lean':older/'NormalSixteenEighteenNineExclusion.lean'}
for n,p in refs.items():copy(p,'references/'+n)
put('REFERENCE_BINDINGS.json',dict(schema=1,parent=dict(commit='53e349fbe4537d127ba07b9e345178dd244fcf90',root='research/checkpoints/f86-general-normal-sixteen-eighteen-ancestors',readback_commit='8ffd0855eaadbb40132d3a9fd23577a8b5d4912e',readback_root='research/checkpoints/f86-general-normal-sixteen-eighteen-ancestors-readback'),generic_supplier=dict(commit='70b215a6e9cbea71716d1f46552d29d154a1203d',readback='85b281ab63e1f3b31807748d09e25322ce696748',root='research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-u26-one-convergence34-20261225',path='future_9_18_9/ComplementaryFutureNineEighteenNine.lean'),older_source='4148902a127bd38ade971a74198f8e6ec0eeb33f',rows={n:fp(p.read_bytes()) for n,p in refs.items()}))
z=gzip.compress(raw,compresslevel=9,mtime=0);parts=[]
for i,off in enumerate(range(0,len(z),300000)):
 block=z[off:off+300000];t=base64.b64encode(block).decode()+'\n';n=f'object_segments/part-{i:04d}.txt';put(n,t);parts.append(dict(index=i,offset=off,path=n,encoded=fp(t),decoded=fp(block)))
put('OBJECT_ENCODING.json',dict(schema=1,encoding='ordered-gzip-base64-parts',object=fp(raw),raw_crc32=f'{zlib.crc32(raw)&0xffffffff:08x}',gzip=fp(z),gzip_crc32=f'{zlib.crc32(z)&0xffffffff:08x}',parts=parts,parts_count=len(parts),complete_gzip_members=1))
gp,cp,hp=interface(s,E);ga,ca,ha=interface(a,'literal_'+E);gg,cg,hg=interface(s,'future_nine_eighteen_successor_support');gga,cga,hga=interface(a,'literal_future_nine_eighteen_successor_support')
args=lambda groups:[n for g in groups for n in g[1:g.index(':')].split()]
assert gp==ga and gg==gga and cg==cga and len(args(gp))==51 and len(args(gg))==15
api=dict(schema=1,actual=dict(endpoint='P196.Research.'+M+'.'+E,source_header=hp,literal_audit_header=ha,argument_names=args(gp),argument_count=51),generic=dict(endpoint='P196.Research.'+M+'.future_nine_eighteen_successor_support',source_header=hg,literal_audit_header=hga,argument_names=args(gg),argument_count=15),whole_parent_conclusion_retained=True,new_actual_public_assumptions=[])
put('PUBLIC_INTERFACES.json',api)
failed=json.loads((first/'LEAN_VERIFICATION.json').read_text());assert failed['status']=='FAILED' and len(failed['stages'])==1 and failed['stages'][0]['returncode']==1 and not (first/(M+'.olean')).exists()
rows=json.loads((B/'PREEXECUTION.json').read_text())['rows']
put('COMPONENT_REPORT.json',dict(schema=1,status=run['status'],module=M,endpoint=api['actual']['endpoint'],source=run['source'],audit=run['audit'],object=run['object'],public_interfaces=api,mathematical_consequence=dict(guard='Q30=9, U31=9, Q32=18 in the retained SAME original49+hOne+hNine history',Q33_allowed=[0,5,6,7,8,14,15,16,17],correlated_rows_columns=['U33','T33','R33','Q33','backU34','backT34','backR34'],correlated_rows=rows,future_back_B33=1,future_back_C33=1,future_low_B33=0,future_low_C33=0,generic_scope='Uniform i, q_i=9/q_(i+1)=18, lowq_i=1, B_i=0, lowB_i=0, exact original future three-row assumptions; no uniform Q9 corridor assumption.'),selected_stages=run['stages'],current_source_actual_processes=3,total_component_actual_processes=4,failed_attempts=[dict(path='history/attempt1/LEAN_VERIFICATION.json',seconds=failed['stages'][0]['seconds'],returncode=1,reason='Public arithmetic index31+2 versus literal33 not normalized; actual saved log retained, no object.',report=fp((first/'LEAN_VERIFICATION.json').read_bytes()),log=fp((first/'compile.log').read_bytes()))],exact_private_copies=11,new_private_proofs=3,new_public_theorems=2,new_public_definitions=1,accepted_pool_change=0,provider_calls=0,old_Lean_or_DATA_suite_reruns=0,external_finite_enumeration_runs=0,full_original196_endpoint_compiled=False,independent_review_pending=True,P196='UNDECIDED'))
put('SOURCE_SCOPE.json',dict(schema=1,status='CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED',actual_arguments=51,generic_arguments=15,new_actual_public_assumptions=[],whole_parent_source_and_expanded_literal_conclusions_retained=True,correlated_rows=9,exact_private_copies=11,new_private_proofs=3,new_public_theorems=2,new_public_definition='EighteenFutureRows',generic_proof_prefix_adapts_checked_private_derivation=True,qualified_adaptation='The predecessor future9/18/9 theorem supplied exact nine private helper copies and the existing first-row derivation. The new generic removes its q_(i+2)=9 premise and proves a successor range with two new scalar lemmas. No claim that the complete generic proof is unchanged.',private_row_reduction='Three U values and three carry bits are split within the Lean proof, using ordinary closed simp; no separate finite-domain computation.',accepted_stage_reruns=0,all_native_limits=dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864),full5145_runtime_equivalence_established=False,native_gate_approval=False,original_provider_calls=0,P196='UNDECIDED'))
print(json.dumps(dict(files=len([p for p in P.rglob('*') if p.is_file()]),source=run['source'],audit=run['audit'],object=run['object'],parts=len(parts))))
