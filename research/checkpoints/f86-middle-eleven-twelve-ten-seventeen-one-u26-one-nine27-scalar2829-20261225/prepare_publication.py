import gzip,hashlib,json,pathlib,re
P=pathlib.Path(__file__).resolve().parent
M='SeventeenOneU26OneNine27Scalar2829'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,v):
 P.joinpath(n).write_text(json.dumps(v,indent=2)+'\n')
source=P.joinpath(M+'.lean').read_text();audit=P.joinpath(M+'Audit.lean').read_text()
report=json.loads(P.joinpath('LEAN_VERIFICATION.json').read_text())
failed=json.loads(P.joinpath('failed_attempt1/LEAN_VERIFICATION.json').read_text())
assert report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert report['source']==fp(source) and report['audit']==fp(audit)
assert len(report['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] for x in report['stages'])
assert failed['status']=='FAILED' and len(failed['stages'])==1 and failed['stages'][0]['returncode']==1
old=P.joinpath('failed_attempt1/'+M+'.lean').read_text()
before='    u = 10 ∨ u ≤ v + 9 := by\n  omega\n'
after=source[source.index('    u = 10 ∨ u ≤ v + 9 := by'):source.index('\ntheorem finite_pair_implication')]
assert before in old and old.count(before)==1
inverse=source.replace('set_option synthInstance.maxSize 4096\n','',1).replace(after,before,1)
assert inverse==old
assert P.joinpath('failed_attempt1/'+M+'Audit.lean').read_text()==audit
write('REPAIR_DELTA.json',{'schema':1,'scope':'Proof normalization and bounded typeclass synthesis only; literal theorem types and audit unchanged','groups':[{'before':'','after':'set_option synthInstance.maxSize 4096\n','selector':'immediately after maxHeartbeats option'},{'before':before,'after':after,'selector':'same_ancestor_lower_port proof'}],'whole_before':fp(old),'whole_after':fp(source),'inverse_exact':True,'first_failed_log':fp(P.joinpath('failed_attempt1/compile.log').read_bytes())})
raw=P.joinpath(M+'.olean').read_bytes();encoded=gzip.compress(raw,compresslevel=9,mtime=0)
assert gzip.decompress(encoded)==raw
P.joinpath(M+'.olean.gz').write_bytes(encoded)
write('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','file':M+'.olean.gz','raw_file':M+'.olean','raw':fp(raw),'carrier':fp(encoded),'exact_roundtrip':True,'raw_object_published':False})
types={}
for name in ['same_ancestor_lower_port','finite_pair_implication']:
 start=source.index('theorem '+name);end=source.index(' := by',start)
 types[name]=source[start:end]
write('PUBLIC_TYPES.json',{'schema':1,'types':types,'audit':fp(audit),'list_entries':83,'literal_audit_expands_all_83_pairs':True,'no_new_axioms':True})
write('ATTEMPT_ACCOUNTING.json',{'schema':1,'native_process_attempts':4,'compile_attempts':2,'successful_compile_attempts':1,'official_replay_attempts':1,'literal_audit_attempts':1,'initial_failure':failed,'final_success':report,'total_actual_stage_seconds':sum(x['seconds'] for x in failed['stages']+report['stages']),'passed_stages_repeated':0,'original_provider_calls':0,'compact_decoder_calls':0,'global_gate_actions':0,'pre_dispatch_aborted_tool_cells':1})
write('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_ISOLATED_SCALAR_COMPONENT','owner_lane':'Root64 Q1 source continuation; Audit authorship','subject':'U26=1, U27=9 column28/29 finite necessary transition table','finite_parameters':{'U28':'10+s with s:Fin 3','U29':'Fin 13','carry_bits':'nine parameters in Fin 2'},'actual_same_history_application':'Separate new component pending; this packet contains scalar consequences only','assumptions':'Exact retained theorem telescopes in PUBLIC_TYPES; no global P196 closure or realizability inference','full_original_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','global_admission':False,'P196':'UNDECIDED'})
write('COMPONENT_RECEIPT.json',{'schema':1,'status':report['status'],'module':M,'source':fp(source),'literal_audit':fp(audit),'new_object':fp(raw),'axioms':report['axioms'],'stages':report['stages'],'limits':report['limits'],'failure_history_preserved':True,'full_original_endpoint_compiled':False,'global_admission':False})
P.joinpath('README.md').write_text('''# Checked column 28/29 scalar relation

The exact 83 correlated pairs are a necessary finite relation, conditional on the complete scalar equations and inequalities in the two theorem types. The table is proved by Lean's kernel-checked `decide`, without `native_decide` or an added axiom. Its imported literal audit expands the complete table.

The SAME-history application is a separate forthcoming component. This packet does not claim a full branch contradiction, realizability, a uniform induction invariant, or global native admission. The previous successful objects and full original consumer are unchanged.

One initial failed compile is preserved in full. The successful source explicitly normalizes two remainders and increases only the typeclass-synthesis instance budget; the measured CPU, wall, memory, affinity, and stack limits are unchanged. No passed stage was repeated.
''')
names=[M+'.lean',M+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json','REPAIR_DELTA.json','OBJECT_ENCODING.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','SOURCE_SCOPE.json','COMPONENT_RECEIPT.json','README.md','prepare_publication.py']
names += ['failed_attempt1/'+n for n in [M+'.lean',M+'Audit.lean','verify_three_stages.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json']]
write('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in names],'binary_files':[{'path':M+'.olean.gz',**fp(encoded)}],'self_omitted':True,'coverage':'Every listed text and complete gzip carrier; raw object preserved locally and exactly recoverable'})
names.append('SOURCE_PACKET_MANIFEST.json')
P.joinpath('PUBLICATION_TEXT_FILES.json').write_text(json.dumps(names,indent=2)+'\n')
print(json.dumps({'texts':len(names),'binary':1,'source':fp(source),'audit':fp(audit),'object':fp(raw),'gzip':fp(encoded),'seconds':sum(x['seconds'] for x in failed['stages']+report['stages'])}))
