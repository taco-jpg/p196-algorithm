import ast,gzip,hashlib,json,pathlib,shutil
P=pathlib.Path(__file__).resolve().parent;M='SeventeenOneU26OneNine27FutureFrame28'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
s=P.joinpath(M+'.lean').read_text();a=P.joinpath(M+'Audit.lean').read_text();r=json.loads(P.joinpath('LEAN_VERIFICATION.json').read_text())
assert r['source']==fp(s) and r['audit']==fp(a) and r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert len(r['stages'])==3 and all(t['returncode']==0 and not t['timed_out'] for t in r['stages'])
old=pathlib.Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001/failed_attempt1')
ref=P/'reference'/'monolithic_attempt1';ref.mkdir(parents=True,exist_ok=True)
for p in old.iterdir():
 if p.is_file():shutil.copy2(p,ref/p.name)
oldsource=(old/'SeventeenOneU26OneNine27Transitions2829.lean').read_text()
before=oldsource[oldsource.index('private theorem future_low28'):oldsource.index('\ntheorem same_u26_one_nine27_pairs28_29')]
after=s[s.index('theorem future_low28'):s.index('\n#print axioms future_low28')]
assert before.replace('private theorem future_low28','theorem future_low28',1)==after
save('ISOLATION_BINDING.json',{'schema':1,'scope':'Exact existing proof isolated from failed whole integration, with visibility change only','before':before,'after':after,'proof_and_type_exact':True,'old_integration':fp(oldsource),'same_full_integration_still_pending':True})
raw=P.joinpath(M+'.olean').read_bytes();z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw;P.joinpath(M+'.olean.gz').write_bytes(z)
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','file':M+'.olean.gz','raw_file':M+'.olean','raw':fp(raw),'carrier':fp(z),'exact_roundtrip':True,'raw_object_published':False})
save('PUBLIC_TYPES.json',{'schema':1,'future_low28':after[:after.index(' := by')],'literal_audit':fp(a),'statement':'Actual q/B/C low carries at28 equal1/0/1 under the complete retained future hypotheses','new_axioms':False})
save('COMPONENT_RECEIPT.json',{'schema':1,'status':r['status'],'module':M,'source':fp(s),'literal_audit':fp(a),'new_object':fp(raw),'stages':r['stages'],'axioms':r['axioms'],'limits':r['limits'],'compile_attempts':1,'official_replay_attempts':1,'literal_audit_attempts':1,'total_seconds':sum(t['seconds'] for t in r['stages']),'passed_stage_repetitions':0,'full_original_endpoint_compiled':False,'global_admission':False})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_ISOLATED_ACTUAL_FUTURE_COMPONENT','scope':'SAME Q→B→C→D; q20..27=12,10,17,1,9,9,9,16; actual admissibility/growth/nongrowth/smallness retained','conclusion':'lowQ28=1, lowB28=0, lowC28=1','owner_lane':'Existing Root64 Q1 claim; Audit source authorship','full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','branch_exclusion':False,'uniform_induction':False,'global_admission':False,'P196':'UNDECIDED'})
runner=P.joinpath('verify_three_stages.py').read_text();start=runner.index('dependency_objects = ')+len('dependency_objects = ');end=runner.index('\n',start)
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':ast.literal_eval(runner[start:end]),'all_objects_checked_before_and_after_each_stage':True,'note':'The scalar object is additionally fingerprinted by the inherited runner, but this component does not import or replay its declarations.'})
P.joinpath('README.md').write_text('''# Checked actual future low-carry frame at column 28

The theorem retains the actual Q/B/C/D histories and all named admissibility, growth, nongrowth, and smallness hypotheses. It proves lowQ28=1, lowB28=0, and lowC28=1. Its entire proof and type are an exact extraction from the first failed whole-history integration, changing only visibility and module scope.

This isolated component passed one compile, one official replay of its new object, and one imported literal audit. The earlier monolithic timeout remains preserved and is not relabeled as successful. The larger column28/29 integration remains separate; no full original endpoint or global admission is inferred.
''')
names=[M+'.lean',M+'Audit.lean','verify_three_stages.py','prepare_publication.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json','ISOLATION_BINDING.json','OBJECT_ENCODING.json','PUBLIC_TYPES.json','COMPONENT_RECEIPT.json','SOURCE_SCOPE.json','DEPENDENCY_BINDINGS.json','README.md']
names += ['reference/monolithic_attempt1/'+p.name for p in sorted(ref.iterdir()) if p.is_file()]
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in names],'binary_files':[{'path':M+'.olean.gz',**fp(z)}],'self_omitted':True});names.append('SOURCE_PACKET_MANIFEST.json')
P.joinpath('PUBLICATION_TEXT_FILES.json').write_text(json.dumps(names,indent=2)+'\n')
print(json.dumps({'texts':len(names),'source':fp(s),'audit':fp(a),'object':fp(raw),'gzip':fp(z),'seconds':sum(t['seconds'] for t in r['stages'])}))
