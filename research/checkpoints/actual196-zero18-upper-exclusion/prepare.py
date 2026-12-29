import hashlib,json,pathlib,re
P=pathlib.Path('/tmp/p196-root95-zero18-upper')
source=(P/'FiveThirteenFifteenUpperExclusion.lean').read_text()
module='P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion'
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
args={
 'actual196_five_thirteen_fifteen_upper_impossible':['k','W','v','d','hW','hv','hcanon','hprefix'],
 'actual196_eleven_seven_twelve_fourth_zero':['k','W','d','hW','hcanon','hprefix']}
raw={module+'.'+name:re.search(r'^theorem '+name+r'([\s\S]*?)\s*:=',source,re.M).group(1).rstrip() for name in args}
audit='import '+module+'\n\n'+source.split('\nnamespace '+module+'\n',1)[1].split('\nprivate theorem',1)[0].strip()+'\n\n'
for name,callers in args.items():
    full=module+'.'+name
    audit+='example'+raw[full]+' :=\n  '+full+' '+' '.join(callers)+'\n\n#print axioms '+full+'\n\n'
(P/'ImportedAudit.lean').write_text(audit)
M=json.loads(pathlib.Path('/tmp/p196-root95-final-three-inputs/MANIFEST.json').read_text())
extra=json.loads(pathlib.Path(M['local_extra_inputs']['path']).read_text())
reuse=json.loads(pathlib.Path(M['local_reuse_inputs']['path']).read_text())
table={x['git_blob']:x['path'] for x in extra['files']+[r[k] for r in reuse['rows'] for k in ['source','object']]}
providers={x['module']:x for x in M['providers']}
closure={}
def visit(name):
    if name in closure or name in ['Lean','Init','Std']:return
    p=providers[name]
    b=pathlib.Path(table[p['source']['git_blob']]).read_bytes()
    assert all(pin(b)[k]==p['source'][k] for k in ['bytes','sha256','git_blob'])
    closure[name]=p
    for x in re.findall(r'^import (\S+)',b.decode(),re.M):visit(x)
visit('P196.Actual196FourteenSourceNineReturnSlice08')
relevant={
 'P196.Actual196FourteenSourceNineReturnSlice01':['nongrowing_uncons','overflow_uncons','nongrowing_prefix','short_forward_nongrowing','prefix_three','prefix_four','image_four','forward_head_gt_ten_nongrowing','actual_width_four_positive','growing_four_frame'],
 'P196.Actual196BSecondNongrowingRootOneGrowingRestriction':['growing_output_bounds'],
 'P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness':['nongrowing_inverse_unique'],
 'P196.Actual196FourteenSourceNineReturnSlice03':['growing_actual_interior_balance'],
 'P196.Actual196FourteenSourceNineReturnSlice07':['actual_fourteen_eight_middle_impossible'],
 'P196.Actual196FourteenSourceNineReturnSlice08':['actual_one_eight_eight_large_impossible']}
interfaces=[]
for mod,names in relevant.items():
    p=providers[mod];body=pathlib.Path(table[p['source']['git_blob']]).read_text()
    namespace=re.search(r'^namespace (\S+)',body,re.M).group(1)
    for name in names:
        match=re.search(r'^(?:private )?theorem '+name+r'([\s\S]*?)\s*:=',body,re.M)
        assert match,(mod,name)
        interfaces.append(dict(name=namespace+'.'+name,full_type=match.group(1).rstrip(),module=mod,source=p['source'],object=p['object']))
checks=[]
def check(name,passed):
    checks.append(dict(name=name,passed=bool(passed)))
    assert passed,name
check('no sorry/admit/native_decide/custom axiom',not re.search(r'\b(sorry|admit|native_decide|axiom)\b',re.sub(r'/-[\s\S]*?-/', '',source)))
for name,callers in args.items():
    full=module+'.'+name
    check('full imported type '+name,'example'+raw[full]+' :=' in audit)
    check('explicit caller order '+name,full+' '+' '.join(callers) in audit)
check('single accepted defining import',re.findall(r'^import (\S+)',source,re.M)==['P196.Actual196FourteenSourceNineReturnSlice08'])
check('two exact public declarations',len(re.findall(r'^theorem ',source,re.M))==2)
check('same actual orbit in both entry statements',all('Canonical (orbit 196 k) d W' in x for x in raw.values()))
check('width>=6 retained in both public types',all('(hW : 6 ≤ W)' in x for x in raw.values()))
check('upper-fourth hypothesis restricted to first public claim','(hv : 10 ≤ v)' in raw[module+'.actual196_five_thirteen_fifteen_upper_impossible'])
check('second public result is actual fourth=0','columnSum d W 3=0' in raw[module+'.actual196_eleven_seven_twelve_fourth_zero'])
api=dict(schema='p196-full-source-api-bindings-v1',status='SOURCE_ONLY_UNCOMPILED',module=module,source=pin(source.encode()),audit=pin(audit.encode()),endpoints=list(raw),raw_public_types=raw,argument_order={module+'.'+n:a for n,a in args.items()},full_endpoint_count=2,explicit_caller_argument_count=14,complete_predicate_bodies={},qualification='This is author preparation, not independent source review or native acceptance.')
(P/'API_BINDINGS.json').write_text(json.dumps(api,indent=2,ensure_ascii=False)+'\n')
(P/'DEPENDENCY_BINDINGS.json').write_text(json.dumps(dict(accepted_providers=list(closure.values()),full_interfaces=interfaces,proof_repetitions=0),indent=2,ensure_ascii=False)+'\n')
result=dict(status='SOURCE_ONLY_UNCOMPILED',checks=checks,checks_passed=sum(x['passed'] for x in checks),checks_failed=sum(not x['passed'] for x in checks),providers=len(closure),full_interfaces=len(interfaces),source=api['source'],audit=api['audit'])
(P/'PREPARATION_RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
