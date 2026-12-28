import ast, gzip, hashlib, json, pathlib
P = pathlib.Path(__file__).resolve().parent
M = 'SeventeenOneU26OneNine27Transitions2829'
def fp(b):
    if isinstance(b, str): b = b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n, x): P.joinpath(n).write_text(json.dumps(x, indent=2)+'\n')
def header(s):
    a=s.index('theorem same_u26_one_nine27_pairs28_29')
    return s[a:s.index(' := by', a)]
s=P.joinpath(M+'.lean').read_text(); a=P.joinpath(M+'Audit.lean').read_text()
r=json.loads(P.joinpath('LEAN_VERIFICATION.json').read_text())
assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert r['source']==fp(s) and r['audit']==fp(a)
assert len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] for x in r['stages'])
old=[]
for i in range(1,4):
    d=P/f'failed_attempt{i}'; t=(d/(M+'.lean')).read_text(); q=json.loads((d/'LEAN_VERIFICATION.json').read_text())
    assert header(t)==header(s) and (d/(M+'Audit.lean')).read_text()==a
    assert q['status']=='FAILED' and len(q['stages'])==1 and q['stages'][0]['returncode']!=0
    old.append({'attempt':i,'source':fp(t),'complete_source':t,'report':fp((d/'LEAN_VERIFICATION.json').read_bytes()),'stages':q['stages']})
assert old[2]['complete_source'].replace('(by decide : 28 ≤ 32) hL32) hcU','(by decide : 27 ≤ 32) hL32) hcU',1)==s
body=s[s.index(' := by',s.index('theorem same_u26_one_nine27_pairs28_29')):s.index('\n#print axioms same_u26_one_nine27_pairs28_29')]
assert 'omega' not in body
raw=P.joinpath(M+'.olean').read_bytes(); assert fp(raw)==r['object']
z=gzip.compress(raw,compresslevel=9,mtime=0); assert gzip.decompress(z)==raw
P.joinpath(M+'.olean.gz').write_bytes(z)
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','file':M+'.olean.gz','raw_file':M+'.olean','raw':fp(raw),'carrier':fp(z),'exact_roundtrip':True,'raw_object_published':False})
save('PUBLIC_TYPES.json',{'schema':1,'complete_source_type':header(s),'complete_literal_audit':a,'original_telescope_unchanged_in_all_attempts':True,'public_omega_sites':0,'row_fields':['U','T','R','Q','reflected_U_next','reflected_T_next','reflected_R_next']})
save('SOURCE_REPAIR_HISTORY.json',{'schema':1,'failed_attempts':old,'final_source':fp(s),'complete_final_source':s,'same_statement_and_literal_audit':True,'corrections':['Extract the unchanged actual future proof into its separately checked module and precompute width/Fin bounds.','Replace broad-context arithmetic calls with explicit Nat projections and seven narrow private arithmetic lemmas.','Correct the parent width proof annotation from 28≤32 to its exact required 27≤32.'],'qualification':'The two empty timeout logs establish no internal tactic hotspot. The final proof is genuinely changed; the failures and their costs remain retained.'})
stages=[dict(x,attempt=i+1) for i,o in enumerate(old) for x in o['stages']]+[dict(x,attempt=4) for x in r['stages']]
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'compile_attempts':4,'official_replay_attempts':1,'literal_audit_attempts':1,'actual_processes':6,'stages':stages,'total_seconds':sum(x['seconds'] for x in stages),'successful_stage_repetitions':0,'original_provider_requests':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0})
save('COMPONENT_RECEIPT.json',{'schema':1,'status':r['status'],'module':M,'source':fp(s),'literal_audit':fp(a),'new_object':fp(raw),'stages':r['stages'],'axioms':r['axioms'],'limits':r['limits'],'all14_tracked_dependency_objects_unchanged':True,'public_omega_sites':0,'full_original_endpoint_compiled':False,'global_admission':False})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_ISOLATED_SAME_HISTORY_COMPONENT','scope':'The complete retained SAME A/P/U/Q/B/C/D hypotheses of the checked U26=1,U27=9 branch.','conclusion':'V≥30,L≥32,A28=U28,P28+10=U28,lowA29=1,lowP29=0,U28=10 or U28≤U29+9, and exactly the necessary 83 listed column28/29 pairs.','owner_lane':'Existing Root64 Q1 source claim; Audit authorship','full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','pair_realizability_claim':False,'branch_exclusion':False,'uniform_induction':False,'P196':'UNDECIDED'})
runner=P.joinpath('verify_three_stages.py').read_text(); j=runner.index('dependency_objects = ')+len('dependency_objects = ')
objects=ast.literal_eval(runner[j:runner.index('\n',j)]); assert len(objects)==14
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':objects,'all_checked_before_and_after_each_stage':True,'authorities':[{'component':'Bounds29','commit':'44abcd8f2ace966386112c71f5d169d7d0ce94c1','readback':'7ff89e2961b8032d92a908a8f32d45f9d583ec40'},{'component':'Scalar2829','commit':'b615013bdfa5824e40bc736542b4e3a7652c1991','readback':'a45df5c58a83635d8fb7f41c570a9cc1e8036707'},{'component':'FutureFrame28','commit':'10100e7e9239bc513f00dbbdf4e78a6ddb08c81c','readback':'22a6f19c4b5d8c797eee0e2bdb884359aee6d229'}],'local_materialization_qualification':'The historical Forward27 and Bounds29 local source copies have an extra terminal LF; imported object identities are exact and no old source was recompiled.'})
tab=json.loads(P.joinpath('TABLE2829.json').read_text())
pairs=[{'column28':x['column28'],'column29':x['column29']} for x in tab['rows']]
assert len(pairs)==83
first=sorted(set(tuple(x['column28']) for x in pairs)); assert len(first)==8
save('EXACT_CORRELATED_PAIRS.json',{'schema':1,'status':'NECESSARY_PAIR_MEMBERSHIP_PROVED_IN_LEAN','pair_count':83,'column28_count':8,'column28_rows':first,'pairs':pairs,'realizability':False,'exploratory_future_witnesses_not_used_as_proof':True})
P.joinpath('README.md').write_text('''# Checked SAME-history column 28/29 transitions

The single public theorem keeps the exact actual A/P/U histories, all future hypotheses, and the U26=1,U27=9 condition. It proves the complete 83-pair necessary relation, together with the actual ancestor values and lower port. Eight column28 rows remain. The imported literal audit expands the entire pair list.

Two 60-second compile timeouts and one annotation error are preserved, followed by successful compilation, official replay of the same new object, and literal imported audit under unchanged strict limits. The successful public proof has no omega calls; its seven small arithmetic helpers and copied recurrence helpers remain kernel checked. Empty failed logs do not establish an internal hotspot.

The table is a necessary restriction, not a realizability assertion, whole-branch contradiction, or uniform induction result. The full original consumer is unchanged and uncompiled. No provider original was requested and no global native gate, decoder, or success verifier was invoked.
''')
names=[M+'.lean',M+'Audit.lean','verify_three_stages.py','prepare_publication.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json','OBJECT_ENCODING.json','PUBLIC_TYPES.json','SOURCE_REPAIR_HISTORY.json','ATTEMPT_ACCOUNTING.json','COMPONENT_RECEIPT.json','SOURCE_SCOPE.json','DEPENDENCY_BINDINGS.json','EXACT_CORRELATED_PAIRS.json','README.md']
names += [str(x.relative_to(P)) for i in range(1,4) for x in sorted((P/f'failed_attempt{i}').iterdir()) if x.is_file()]
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in names],'binary_files':[{'path':M+'.olean.gz',**fp(z)}],'self_omitted':True})
names.append('SOURCE_PACKET_MANIFEST.json'); save('PUBLICATION_TEXT_FILES.json',names)
print(json.dumps({'texts':len(names),'source':fp(s),'audit':fp(a),'object':fp(raw),'gzip':fp(z),'actual_processes':len(stages),'total_seconds':sum(x['seconds'] for x in stages)}))
