import base64,gzip,hashlib,json,pathlib,shutil
B=pathlib.Path(__file__).resolve().parent;P=B/'packet';P.mkdir(exist_ok=False)
module='NormalSixteenNineFilter'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
names=[module+'.lean',module+'Audit.lean','BUILD_SOURCE.py','SEAL_COMPONENT.py','SCALARS.lean.txt','GENERIC_TAIL.lean.txt','ACTUAL_BODY.lean.txt','PUBLIC_INTERFACES.json','PARENT_CONCLUSION_RETENTION.json','EXACT_COPY_AND_SETUP_BINDINGS.json','INPUT_OBJECT_BINDINGS.json','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json','PRELAUNCH_DISK_WRITE_FAILURE.json','FAILED_PRELAUNCH_EMPTY_BUILDER.py']
for n in names:shutil.copyfile(B/n,P/n)
parent=pathlib.Path('/workspace/scratch/cap-normal-sixteen-terminal-room-0002')
setup=pathlib.Path('/workspace/scratch/cap-normal-sixteen-successor-future-0002')
refs={'NormalSixteenTerminalRoom.lean':parent/'NormalSixteenTerminalRoom.lean',
      'NormalSixteenTerminalRoomAudit.lean':parent/'NormalSixteenTerminalRoomAudit.lean',
      'PARENT_LEAN_VERIFICATION.json':parent/'LEAN_VERIFICATION.json',
      'NormalSixteenComplementaryEntry.lean':setup/'NormalSixteenComplementaryEntry.lean',
      'SETUP_LEAN_VERIFICATION.json':setup/'LEAN_VERIFICATION.json',
      'SAVED_NEW_FUTURE_PORTS.json':setup/'NEW_FUTURE_PORTS.json',
      'UniformNineEntry.lean':pathlib.Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean')}
for n,p in refs.items():
 (P/'references').mkdir(exist_ok=True);shutil.copyfile(p,P/'references'/n)
save('REFERENCE_BINDINGS.json',{'schema':1,'parent':{'commit':'eb6ecb914d0a520ba4acf13c4a7292944b34a1cb','root':'research/checkpoints/f86-general-normal-sixteen-terminal-room','readback':'44dfc16934aa9b3acdc52a1a9b50abcfc9abf852'},
 'setup_and_saved_finite_supplier':{'commit':'af42ad18f6317a30c7264ab3a10de00b223208e6','root':'research/checkpoints/f86-general-normal-sixteen-complementary-entry','readback':'6dd9bef30fb85f7b1a44592c4c02b38fcc2ea986'},
 'original49_source':{'commit':'15ea64a76d9641bc547817268a071e334e83b16a','root':'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-nine-nine-uniform-entry-20261225'},
 'rows':{n:fp(p.read_bytes()) for n,p in refs.items()}})
binary=(B/(module+'.olean')).read_bytes();packed=gzip.compress(binary,mtime=0);parts=[]
for i,off in enumerate(range(0,len(packed),300000)):
 d=packed[off:off+300000];text=base64.b64encode(d).decode()+'\n';n=f'object_segments/part-{i:04d}.txt';(P/n).parent.mkdir(exist_ok=True);(P/n).write_text(text);parts.append({'index':i,'offset':off,'path':n,'encoded':fp(text),'decoded':fp(d)})
save('OBJECT_ENCODING.json',{'schema':1,'format':'ordered-base64-chunks-of-one-gzip-member','parts':parts,'gzip':fp(packed),'object':fp(binary)})
v=json.loads((B/'LEAN_VERIFICATION.json').read_text());assert v['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT';assert v['object']==fp(binary)
save('COMPONENT_REPORT.json',{'schema':1,'status':v['status'],'source':v['source'],'audit':v['audit'],'object':v['object'],'public_interfaces':json.loads((B/'PUBLIC_INTERFACES.json').read_text()),
 'generic_arguments':12,'actual_arguments':51,'original49_plus_hOne_hNine':True,'whole_parent_source_and_literal_conclusions_retained':True,
 'new_public_assumptions':[],'new_width_premises':0,'derived_future_exclusions':[3,8,12,14,15,16,17,18],
 'correlated_next_rows':12,'grouped_last_row_U31':[4,9],'selected_history':'Q30=9 under the SAME U28=1/U29=9 branch; lowQ30=1 remains explicit in the inherited evidence.',
 'current_stage_seconds':[x['seconds'] for x in v['stages']],'dependency_count':31,'axioms':v['axioms'],
 'failed_Lean_attempts':0,'prelaunch_write_failure':'PRELAUNCH_DISK_WRITE_FAILURE.json','prelaunch_failure_lean_processes':0,
 'new_component_Lean_processes':3,'full_original196_endpoint_compiled':False,'accepted_pool_change':0,'native_workflow_calls':0,'provider_calls':0,
 'old_finite_enumeration_reruns':0,'independent_review':None,'P196':'UNDECIDED'})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_CONDITIONAL_COMPONENT_FULL_ORIGINAL196_CHAIN_NOT_COMPILED','new_module':module,
 'current_actual_arguments':51,'new_public_assumptions':[],'new_scalar_proofs':2,'new_actual_future_row_proof':1,'new_actual_history_join':1,'exact_private_row_copies':5,
 'scope':'Q30=9 only, with complete inherited conclusions including V>=33/L>=35 and SAME matched A31/P31. Uses the actual future rows30/31 to rule out eight next Q values and retain twelve correlated rows.',
 'no_uniform_corridor_assumption':True,'no_lowQ_zero_Frame_at30_assumed':True,'original_provider_calls':0,'old_Lean_reruns':0,'old_finite_enumeration_reruns':0,
 'historical_full5145_runtime_equivalence_established':False,'full_original196_endpoint_acceptance':False,'native_gate_approval':False,'P196':'UNDECIDED'})
print(json.dumps({'files':sum(x.is_file() for x in P.rglob('*')),'parts':len(parts),'object':v['object']}))
