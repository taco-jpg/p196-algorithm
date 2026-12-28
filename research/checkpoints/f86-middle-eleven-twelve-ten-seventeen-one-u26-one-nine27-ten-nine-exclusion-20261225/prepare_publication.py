import ast,gzip,hashlib,json,pathlib,re
P=pathlib.Path(__file__).resolve().parent;M='SeventeenOneU26OneNine27TenNineExclusion'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x):P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
s=P.joinpath(M+'.lean').read_text();a=P.joinpath(M+'Audit.lean').read_text();r=json.loads(P.joinpath('LEAN_VERIFICATION.json').read_text())
assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and r['source']==fp(s) and r['audit']==fp(a)
assert len(r['stages'])==3 and all(t['returncode']==0 and not t['timed_out'] for t in r['stages'])
raw=P.joinpath(M+'.olean').read_bytes();assert fp(raw)==r['object'];z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw;P.joinpath(M+'.olean.gz').write_bytes(z)
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','file':M+'.olean.gz','raw_file':M+'.olean','raw':fp(raw),'carrier':fp(z),'exact_roundtrip':True,'raw_object_published':False})
types={}
for name in ['same_ten_nine_ancestor_impossible','same_u26_one_nine27_ten_nine_excluded']:
 i=s.index('theorem '+name);types[name]=s[i:s.index(' := by',i)]
save('PUBLIC_TYPES.json',{'schema':1,'complete_source_types':types,'complete_literal_audit':a,'public_declarations':2,'private_declarations':len(re.findall(r'^private theorem ',s,re.M)),'no_new_axioms':True})
save('COMPONENT_RECEIPT.json',{'schema':1,'status':r['status'],'module':M,'source':fp(s),'literal_audit':fp(a),'new_object':fp(raw),'stages':r['stages'],'axioms':r['axioms'],'limits':r['limits'],'compile_attempts':1,'official_replay_attempts':1,'literal_audit_attempts':1,'failed_attempts':0,'passed_stage_repetitions':0,'total_seconds':sum(t['seconds'] for t in r['stages']),'full_original_endpoint_compiled':False,'global_admission':False})
save('SOURCE_SCOPE.json',{'schema':1,'status':'CHECKED_ISOLATED_SAME_ANCESTOR_EXCLUSION','owner_lane':'Existing Root64 Q1 source claim; Audit authorship','full_branch_hypotheses':'The complete original telescope of same_u26_one_nine27_pairs28_29 is retained in the second public theorem.','conclusion':'Under U26=1,U27=9 and all retained actual SAME-history assumptions, U28=10 implies U29≠9.','new_public_premises':'No new premise in the full conditional theorem; U28=10 is an explicit implication guard. The first public theorem separately exposes the minimal actual ancestor assumptions.','full_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','whole_branch_exclusion':False,'uniform_induction':False,'realizability_claim':False,'P196':'UNDECIDED'})
runner=P.joinpath('verify_three_stages.py').read_text();i=runner.index('dependency_objects = ')+len('dependency_objects = ');objs=ast.literal_eval(runner[i:runner.index('\n',i)]);assert len(objs)==15
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':objs,'all_checked_before_and_after_each_stage':True,'immediate_parent':{'commit':'a941bc2d41294f4decc354ebcad6eea37747bd92','root':'research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-one-u26-one-nine27-transitions2829-20261225','readback':'b5b9464df82d1acdbd9e929b981931546be8b9fd'},'historical_source_materialization_qualification':'Forward27 and Bounds29 local source copies retain the previously recorded extra terminal LF; their imported object identities are unchanged.'})
tab=json.loads(pathlib.Path('/workspace/scratch/audit-seventeen-one-u26-one-nine27-transitions-0001/EXACT_CORRELATED_PAIRS.json').read_text())
excluded=[x for x in tab['pairs'] if x['column28'][0]==10 and x['column29'][0]==9];assert len(excluded)==3
save('EXCLUDED_PAIRS.json',{'schema':1,'parent_pair_count':83,'excluded_pairs':excluded,'excluded_count':3,'arithmetic_remaining_count':80,'scope':'The Lean conditional exclusion removes these three listed cases. This file does not claim realizability or a new independently compiled 80-row theorem.','mechanism':'Actual P growth and reflected cuts force P29=9 and P30=0. Actual A growth forces A29=8 or17 and therefore P30>0. The boundary V=30 is separately excluded using P0=10 and admissible P symmetry.'})
P.joinpath('README.md').write_text('''# Checked SAME-ancestor ten-to-nine exclusion

The full retained U26=1,U27=9 history now implies U28=10 → U29≠9. This removes three pairs from the checked 83-pair necessary relation. The minimal first theorem retains actual growing A/P histories, admissibility, widths, and exact carry facts. The full second theorem derives those facts from the unchanged parent.

The proof forces P29=9 and P30=0, while the same A ancestry gives A29=8 or17 and forces P30>0. The V=30 boundary is handled explicitly by P0=10 and P symmetry. The result uses no corridor assumption or extra future premise.

One compile, one official replay of the same object, and one imported literal audit passed under the unchanged strict limits. There were no failed attempts or repeated passed stages. This is a conditional isolated exclusion, not a whole-branch contradiction, realizability result, or full-original consumer compilation.
''')
names=[M+'.lean',M+'Audit.lean','build_source.py','verify_three_stages.py','prepare_publication.py','LEAN_VERIFICATION.json','compile.log','compile.resource.json','official_replay.log','official_replay.resource.json','imported_audit.log','imported_audit.resource.json','OBJECT_ENCODING.json','PUBLIC_TYPES.json','COMPONENT_RECEIPT.json','SOURCE_SCOPE.json','DEPENDENCY_BINDINGS.json','EXCLUDED_PAIRS.json','README.md']
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp(P.joinpath(n).read_bytes())} for n in names],'binary_files':[{'path':M+'.olean.gz',**fp(z)}],'self_omitted':True});names.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',names)
print(json.dumps({'texts':len(names),'source':fp(s),'audit':fp(a),'object':fp(raw),'gzip':fp(z),'seconds':sum(t['seconds'] for t in r['stages'])}))
