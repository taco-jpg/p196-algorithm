import hashlib,json,pathlib,re
ROOT=pathlib.Path('/workspace/scratch/ffba608bf883/provenance')
def sha(b): return hashlib.sha256(b).hexdigest()
def save(p,d): p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
P=pathlib.Path('/tmp/p196_phase15_twelve_zero_candidate')
expected={
'RootEightPhaseFifteenTwelveZeroLater.lean':'80b892d23ae08e4c5a2b5a58f5c4e064925587d02589496659dc9dc3faed5f43',
'RootEightPhaseFifteenTwelveZeroExclusion.lean':'47ba5b4022dc54ea491623ce5d466a860ef1cfa5d89d84b6d2c4a19c07b9b189',
'manifest.json':'7e99be62ca3b41e1328429e7046a173347edc223410e8682ee20d4dad48867c3',
'axiom_registry.json':'c707f8b9aea8fe717bb29ab7939f71f5a60772d55f3b9b9f39e54e95ffe0d3f3',
'dependency_bindings.json':'37bb1ae3504c2d3a36921e67a16fc1885604f0caa9bba2dd6b32b9d9c05adb6b',
'endpoint_statements.json':'ae39ac2e6bc49c997ebc69562e624d4a780f8b41b88887e785d7a71019dcda6c'}
raw={n:(P/n).read_bytes() for n in expected}
for n,h in expected.items(): assert sha(raw[n])==h,n
manifest=json.loads(raw['manifest.json']);bindings=json.loads(raw['dependency_bindings.json'])
registry=json.loads(raw['axiom_registry.json'])['PhaseFifteenHeadTwelveZeroExclusion']
statements=json.loads(raw['endpoint_statements.json'])
pairs=json.loads((ROOT/'completion27_root_terminal/accepted417_expected_pairs.json').read_text())
by_module={x['module']:x for x in pairs}
for dep in bindings['accepted_direct_dependencies']: assert dep==by_module[dep['module']],dep
assert len(bindings['accepted_direct_dependencies'])==2
pending=bindings['pending_direct_dependencies'][0]
pending_source=pathlib.Path(pending['complete_packet'])/(pending['module'].split('.')[-1]+'.lean')
assert sha(pending_source.read_bytes())==pending['source_sha256']
owned={m['module'] for m in manifest['modules']}
imports_all=owned|set(by_module)|{pending['module']}
endpoint_count=0
for m in manifest['modules']:
 s=raw[m['source_path']].decode()
 assert len(raw[m['source_path']])==m['source_utf8_bytes']
 assert sha(raw[m['source_path']])==m['source_sha256']
 imports=re.findall(r'^import (\S+)\s*$',s,re.M)
 assert imports==m['imports'] and set(imports)<=imports_all
 assert not re.search(r'\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque|constant)\s',s,re.M)
 declared=re.findall(r'^theorem (\w+)',s,re.M)
 assert declared==[e.split('.')[-1] for e in m['endpoints']]
 for e in m['endpoints']:
  simple=e.split('.')[-1];start=s.index('theorem '+simple+'\n');end=s.index(' := by',start)
  assert s[start:end]==statements[e],e
  assert '#print axioms '+simple+'\n' in s
  assert registry['endpoint_modules'][e]==m['module']
  endpoint_count+=1
assert endpoint_count==3 and set(statements)==set(registry['endpoints'])
assert manifest['remaining_coupled_rows']==[[13,4,0,10,0],[13,9,0,12,1]]
review={
 'schema':'p196-phase15-twelve-zero-independent-root-source-review/v1',
 'status':'PASS_SOURCE_REVIEW_OWN_PROOF_CHECKS_PENDING',
 'reviewer':'root','source_files':expected,'source_bytes':sum(map(len,raw.values())),
 'modules':2,'endpoints':3,'accepted417_direct_pairs_matched':2,
 'pending_dependencies':['RootEightPhaseFifteenHeadNineExclusion','RootEightPhaseFifteenHeadFourteenExclusion','RootEightPhaseFifteenNineteenHeadCoupling'],
 'statement_headers_and_export_audits_exact':True,
 'findings':[
 'The C-empty case is excluded by its actual reverse-inlet1 outlet0.',
 'The aligned image of a nonempty C has positive first coefficient under that same outlet; no independent carry bits are introduced.',
 'The full phase16 image gives E=8::e::G with e>=5; the actual E.tail reverse outlet0 bounds e<=9.',
 'The same aligned image gives U=17::u::H with u=2*e+g>=10.',
 'The complete phase18 image retains A++[4]; both empty A and its singleton terminal boundary are handled explicitly.',
 'Actual A.tail reverse outlet0 bounds its head by9; the image equation then forces e=5,q=0,r%10=0 and r<10, contradicting positive r.',
 'The physical wrapper reuses SAME Q,V,B and all original traces; only B.head12/reverse-tail0 is excluded.',
 'The phase12 wrapper retains exactly the two correlated rows, actual phase19/21 heads13/7 and their reverse-tail exits0/1.',
 'Direct accepted map dependencies are reused; all unaccepted transitive consumers remain pending.'
 ],
 'remaining_rows':manifest['remaining_coupled_rows'],'p196_decided':False,
 'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'accepted_proof_reruns':0,
 'native_acceptance_claimed':False}
save(ROOT/'phase15_twelve_zero_root_review/review.json',review)
save(ROOT/'phase15_twelve_zero_root_review/data_validation.json',{'status':'PASS_METADATA_ONLY','file_hashes':expected,'endpoint_headers':3,'accepted_direct_pairs':2,'compiler_calls':0,'checker_calls':0,'numeric_queries':0})
R=ROOT/'completion27_second_pullback_reverse_bound_repair'
old=(R/'original/RootEightPhaseFourteenSecondPullback.lean.txt').read_bytes()
new=(R/'RootEightPhaseFourteenSecondPullback.lean').read_bytes()
assert sha(old)=='8ef2fedf9d271c941b628f5fb257738900e09c8332183995c239d570bcd6c709'
assert sha(new)=='1397868bc6892b84b09763d9e2ce24a3828660531866223dafb5ccadec21494b'
before=b'        (by simpa [bounded] using hRcons)'
after=b'        (fun y hy => hRcons y (List.mem_reverse.mp hy))'
assert old.count(before)==1 and new==old.replace(before,after)
assert sha((R/'original/compile.log').read_bytes())=='c9d391b1716c96133d41b5fcb284ab52d21243baa6ad23e336c5fb9d75b9b1cb'
assert sha((R/'original/receipt.json').read_bytes())=='746168c21b894b0ea1652aa736d16f0e7ca001fa6d577909a74c3853d6cee9b2'
def headers(b):
 s=b.decode();return [s[m.start():s.index(' := by',m.start())] for m in re.finditer(r'^(?:private )?theorem \w+',s,re.M)]
assert headers(old)==headers(new) and len(headers(new))==4
repair_review={
 'schema':'p196-completion27-second-pullback-root-independent-review/v1',
 'status':'PASS_EXACT_SOURCE_REPAIR_OWN_PROOF_PENDING','reviewer':'root',
 'original_source_sha256':sha(old),'successor_source_sha256':sha(new),
 'original_run':51725989712,'original_compile_log_sha256':sha((R/'original/compile.log').read_bytes()),
 'original_receipt_sha256':sha((R/'original/receipt.json').read_bytes()),
 'single_exact_replacement':True,'all_four_declaration_headers_unchanged':True,
 'public_endpoints':['UniformCapLeftTailDynamics.PhaseFourteenSecondPullback.phase14_head_fourteen_second_pullback'],
 'finding':'The exact exit_bound obligation expects boundedness of (r::R).reverse. List.mem_reverse.mp transports each member to the original bounded (r::R) hypothesis, avoiding the failed conjunction/disjunction simplification. No hypothesis, conclusion, import, option or other source byte changes.',
 'compiler_calls':0,'checker_calls':0,'accepted_proof_reruns':0,'numeric_queries':0,
 'native_acceptance_claimed':False,'p196_decided':False}
save(ROOT/'completion27_second_pullback_root_review/review.json',repair_review)
for out in ['phase15_twelve_zero_root_review/review.json','phase15_twelve_zero_root_review/data_validation.json','completion27_second_pullback_root_review/review.json']:
 b=(ROOT/out).read_bytes();print(json.dumps({'path':str(ROOT/out),'sha256':sha(b),'bytes':len(b)}))
