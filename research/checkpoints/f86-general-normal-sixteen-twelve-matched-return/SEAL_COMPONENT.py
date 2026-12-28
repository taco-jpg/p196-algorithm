from pathlib import Path
import json,re,hashlib,gzip,base64,zlib,shutil
B=Path(__file__).resolve().parent;P=B/'packet';P.mkdir(exist_ok=False)
M='NormalSixteenTwelveMatchedReturn';E='same_u26_nine_one_nine_twelve_returns_matched'
parent=Path('/workspace/scratch/cap-normal-sixteen-eighteen-five-exclusion-0001')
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
for n in [M+'.lean',M+'Audit.lean','NEW_HELPERS.lean.txt','PUBLIC_PROOF.lean.txt','BUILD_SOURCE.py','SEAL_COMPONENT.py','CHECK_COMPONENT_DATA.py','PREPARE_METADATA.py','verify_three_stages.py','INPUT_OBJECT_BINDINGS.json','EXACT_PRIVATE_COPIES.json','PARENT_BOUNDARY_BINDING.json','PREEXECUTION.json','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json']:copy(B/n,n)
refs={'PARENT_SOURCE.lean':parent/'NormalSixteenEighteenFiveExclusion.lean','PARENT_AUDIT.lean':parent/'NormalSixteenEighteenFiveExclusionAudit.lean','PARENT_LEAN_VERIFICATION.json':parent/'packet/LEAN_VERIFICATION.json','PARENT_COMPONENT_REPORT.json':parent/'packet/COMPONENT_REPORT.json','PARENT_PUBLICATION_COMPLETE.json':parent/'PUBLICATION_COMPLETE.json','PARENT_SOURCE_READBACK.json':parent/'publication_readback/SOURCE_READBACK.json','ORIGINAL49_SOURCE.lean':parent/'packet/references/ORIGINAL49_SOURCE.lean','LOWER_WRAP_SOURCE.lean':Path('/workspace/scratch/cap-normal-sixteen-lower-wrap-successor-0002/NormalSixteenLowerWrapSuccessor.lean'),'LOWER_WRAP_LEAN_VERIFICATION.json':Path('/workspace/scratch/cap-normal-sixteen-lower-wrap-successor-0002/packet/LEAN_VERIFICATION.json'),'LOWER_WRAP_FINAL_HANDOFF.json':Path('/workspace/scratch/cap-normal-sixteen-lower-wrap-successor-0002/readback/FINAL_HANDOFF.json')}
for n,p in refs.items():copy(p,'references/'+n)
put('REFERENCE_BINDINGS.json',dict(schema=1,parent=dict(commit='6e4b2fdc9a7cf042c0351600e133b8e9ef570cfd',root='research/checkpoints/f86-general-normal-sixteen-eighteen-five-exclusion',readback_commit='51d9e9d63c338a7fdaa55e46240e90c44883f0fe',readback_root='research/checkpoints/f86-general-normal-sixteen-eighteen-five-exclusion-readback'),rows={n:fp(p.read_bytes()) for n,p in refs.items()}))
z=gzip.compress(raw,compresslevel=9,mtime=0);parts=[]
for i,off in enumerate(range(0,len(z),300000)):
 block=z[off:off+300000];t=base64.b64encode(block).decode()+'\n';n=f'object_segments/part-{i:04d}.txt';put(n,t);parts.append(dict(index=i,offset=off,path=n,encoded=fp(t),decoded=fp(block)))
put('OBJECT_ENCODING.json',dict(schema=1,encoding='ordered-gzip-base64-parts',object=fp(raw),raw_crc32=f'{zlib.crc32(raw)&0xffffffff:08x}',gzip=fp(z),gzip_crc32=f'{zlib.crc32(z)&0xffffffff:08x}',parts=parts,parts_count=len(parts),complete_gzip_members=1))
gs,cs,hs=interface(s,E);ga,ca,ha=interface(a,'literal_'+E)
names=lambda groups:[n for g in groups for n in g[1:g.index(':')].split()]
assert gs==ga and len(names(gs))==51
api=dict(schema=1,actual=dict(endpoint='P196.Research.'+M+'.'+E,source_header=hs,literal_audit_header=ha,argument_names=names(gs),argument_count=51),whole_parent_source_and_expanded_literal_conclusions_retained=True,new_actual_public_assumptions=[])
put('PUBLIC_INTERFACES.json',api)
put('COMPONENT_REPORT.json',dict(schema=1,status=run['status'],module=M,endpoint=api['actual']['endpoint'],source=run['source'],audit=run['audit'],object=run['object'],public_interfaces=api,mathematical_consequence=dict(guard='Q30=9,U31=9,Q32=18,U33=12 in the SAME original49+hOne+hNine history',U34_support=[4,5,6,9],same_ancestors='A34+3=U34, P34=A34+10, Matched A V 34 (A34)',V_lower_bound=36,L_lower_bound=38,low_UTR34=[1,0,1],backP34=1,lowA35=0,lowP35=1,proof='Reuse the exact checked lower_mismatch_scalar and successor_polarity_support; growing A-to-P and P-to-U equations retain the SAME witnesses. Apply the existing matched_terminal_room API to derive the next width without an added room premise.'),selected_stages=run['stages'],current_source_actual_processes=3,total_component_actual_processes=3,failed_attempts=[],exact_private_copies=7,new_private_proofs=1,new_public_theorems=1,new_public_definitions=0,accepted_pool_change=0,provider_calls=0,old_Lean_or_DATA_suite_reruns=0,external_finite_enumeration_runs=0,full_original196_endpoint_compiled=False,independent_review_pending=True,P196='UNDECIDED'))
put('SOURCE_SCOPE.json',dict(schema=1,status='CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED',actual_arguments=51,new_actual_public_assumptions=[],whole_parent_source_and_expanded_literal_conclusions_retained=True,exact_private_copies=7,new_private_proofs=1,new_public_theorems=1,total_declarations=9,all_native_limits=dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864),full5145_runtime_equivalence_established=False,native_gate_approval=False,original_provider_calls=0,P196='UNDECIDED'))
print(json.dumps(dict(files=len([p for p in P.rglob('*') if p.is_file()]),source=run['source'],audit=run['audit'],object=run['object'],parts=len(parts))))
