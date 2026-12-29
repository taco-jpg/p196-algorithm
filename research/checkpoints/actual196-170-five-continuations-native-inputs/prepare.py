import copy,hashlib,json,pathlib,re
P=pathlib.Path('/tmp/p196-root95-170-continuations-inputs')
M=json.loads(pathlib.Path('/tmp/p196-root95-final-three-inputs/MANIFEST.json').read_text())
E=json.loads(pathlib.Path(M['local_extra_inputs']['path']).read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
provider=copy.deepcopy(json.loads((P/'ACCEPTED_169.json').read_text())['providers'][0])
root=pathlib.Path('/tmp/p196-root95-final-three-run-1/p196-root95-evidence/targets/SixteenNineLowFourNongrowing')
native=json.loads((root/'RESULT.json').read_text())
assert native['accepted'] and native['status']=='COMPILE_REPLAY_FULL_AUDIT_PASS'
assert all(x['status']=='PASS' for x in native['stages'])
for role,path in [('source',root/'source.lean.txt'),('object',root/'objects/P196/Actual196NongrowthAdjacency/SixteenNineLowFourNongrowing.olean')]:
    p=pin(path.read_bytes());assert all(p[k]==provider[role][k] for k in ['bytes','sha256','git_blob'])
    provider['remote_'+role]=provider[role]
    provider[role]=p|{'path':str(path)}
    E['files'].append(provider[role])
assert provider['module'] not in {x['module'] for x in M['providers']}
M['providers'].append(provider)
H=json.loads((P/'Higher3511.json').read_text());O=json.loads((P/'OneZeroEleven.json').read_text())
R=json.loads(pathlib.Path('/tmp/p196-root95-1413-repair-review/COMBINED_REVIEW.json').read_text())
RI=json.loads(pathlib.Path('/tmp/p196-root95-1413-repair-review/INPUTS.json').read_text())
S=pathlib.Path('/tmp/p196-root95-3511-higher-repair')
specs=[
 ('Higher3511',H,(S/'ThreeFiveElevenHigherSelection.lean').read_text(),(S/'ImportedAudit.lean').read_text(),'68564ded9d8101302dfe416ee38300de2bb4f32d','caf7ee453d1ba2da2792d1779d42b34c85c3810f','fa297a3d44d3e005bacb6cacd8a998cb128497fb'),
 ('OneZeroEleven',O,O['source_text'],O['audit_text'],'3ac830136fd64944f07cf575a634a439f07dc7ee','059beb944c8e4951a9020667fd945cf6648ec46b','260e9856d15478a4a5747d6c199084144fb3b02a'),
 ('FourteenThirteen',R,RI['source'],RI['audit'],'624c173061b2205ee00bcdd63b036e0e20643b52','5489641b448e3db65a2eea3ab67fcd8b1c03eb01','19d6e1a74b897b667f6f3082f2e41ad1056e0b51')]
Z=json.loads((P/'ZeroUpper.json').read_text());ZU=pathlib.Path('/tmp/p196-root95-zero18-upper')
C=json.loads((P/'M221Repair.json').read_text())
specs=[('ZeroUpper',Z,(ZU/'FiveThirteenFifteenUpperExclusion.lean').read_text(),(ZU/'ImportedAudit.lean').read_text(),'d69448c09760422e602d4a37d886a32babf6ad3b','041e8a60c254656fa7f3f82d2c914c24bbdedef7','e8e2f96b35309217b489120a891bed9e6fd9a66c')]+specs[:1]+[('M221Repair',C,C['source_text'],C['audit_text'],'fdf5c4b6307a0293416cf56f6f1dfc6bae17bf9a','7ef636725cbb99e77f7647fe37ad7a9a8cdcef4b','1cc4b81b25ab0555cf33f457537619cdadd9a18c')]+specs[1:]
targets=[]
for key,d,source,audit,author,review,review_blob in specs:
    assert d['checks_failed']==0 and d['status']=='SOURCE_API_PASS_NATIVE_PENDING'
    ps,pa=pin(source.encode()),pin(audit.encode())
    assert all(ps[k]==d['source'][k] and pa[k]==d['audit'][k] for k in ['bytes','sha256','git_blob'])
    for kind,text,meta in [('source',source,ps),('audit',audit,pa)]:
        f=P/(key+'.'+kind+'.lean');f.write_text(text);E['files'].append(meta|{'path':str(f)})
    endpoints=[]
    for endpoint in d['endpoints']:
        name=endpoint if isinstance(endpoint,str) else endpoint.get('fully_qualified_name',endpoint.get('name'))
        if '.' not in name:name=d['module']+'.'+name
        raw=re.search(r'^theorem '+re.escape(name.rsplit('.',1)[1])+r'([\s\S]*?)\s*:=',source,re.M).group(1).rstrip()
        assert raw==d['raw_public_types'][name],(key,name)
        args=d['argument_order'][name]
        assert 'example'+raw+' :=' in audit and name+' '+' '.join(args) in audit
        endpoints.append(dict(name=name,raw_type=raw,callers=args))
    targets.append(dict(module=d['module'],kind='NEW_FULL_ACTUAL_HISTORY_OR_MEASURED_PROOF_REPAIR',source=ps,audit=pa,endpoints=endpoints,source_commit=author,independent_source_review=review,review_blob=review_blob))
known={x['module'] for x in M['providers']};assert len(known)==len(M['providers'])==170
for target,(_,_,source,_,_,_,_) in zip(targets,specs):
    assert target['module'] not in known
    assert all(x in known or x in ['Lean','Init','Std'] for x in re.findall(r'^import (\S+)',source,re.M))
    known.add(target['module'])
M['targets']=targets
M.update(continuation='First zero18-upper obstruction, measured3511 arithmetic repair, measuredM221 nil/private repair, first1011 including same-row fifth169 continuation, and measured1413 scalar-corner repair. Accepted169 source/object adopted from sealed original6f041ee1; all170 provider proofs reused without recompilation/replay.',source_status='SOURCE_API_REVIEWED_NATIVE_PENDING',prior_accepted_targets_selected_again=0)
extra=P/'LOCAL_EXTRA_INPUTS.json';extra.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n')
M['local_extra_inputs']=pin(extra.read_bytes())|{'path':str(extra)}
manifest=P/'MANIFEST.json';manifest.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
receipt=dict(providers=len(M['providers']),new_provider_source=provider['source'],new_provider_object=provider['object'],new_provider_original_custody='6f041ee16fb8ecbde1cc23b4abc8eb0193c2c71c',targets=[t['module'] for t in targets],endpoints=sum(len(t['endpoints']) for t in targets),callers=sum(len(ep['callers']) for t in targets for ep in t['endpoints']),manifest=pin(manifest.read_bytes()),extra=pin(extra.read_bytes()),accepted_proof_repetitions=0)
(P/'PREP_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
