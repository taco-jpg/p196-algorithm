from pathlib import Path
import json,hashlib,re,copy
P=Path('/tmp/p196-root95-173-queue-inputs')
R=Path('/tmp/p196-accepted173-reuse-618')
M=json.loads((R/'BASE_MANIFEST170.json').read_text())
rp=json.loads((R/'PROVIDERS173.json').read_text())
M['providers']=rp['providers']
E=json.loads((R/'LOCAL_EXTRA_INPUTS.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def same(a,b):return all(a[k]==b[k] for k in ['bytes','sha256','git_blob'])
specs=[
 ('M222',P/'M222.review-fields.json',Path('/tmp/p196-serotine659-three-four-nine-ten-return/ThreeFourNineTenSelectedReturn.lean'),Path('/tmp/p196-serotine659-three-four-nine-ten-return/ImportedAudit.lean'),'744589ab31ea9c52c36f112c5ef8112ef9c04eb3','62961f70888dafb07c334a07f53b72761ea83125','458628097614c0a3b8bbb46c15b5fbca09335e44'),
 ('M223',P/'M223.review-fields.json',Path('/tmp/p196-serotine659-neutral-eleven-twelve/TenEighteenNineElevenTwelveIncoming.lean'),Path('/tmp/p196-serotine659-neutral-eleven-twelve/ImportedAudit.lean'),'c09a137f6261ae5a2c662b033b6567c28ddb817f','1be4bd572ff4ae316591602cc137c4329c77b75c','0a7acb46c8446e36e7bc2a5ad2fb4c684df8c389'),
 ('OneZeroEleven',Path('/tmp/p196-root95-1011-closed-review/COMBINED_REVIEW.json'),Path('/tmp/p196-serotine651-one-zero-eleven-closed-goal-repair/sources/OneZeroElevenGrowingHistory.lean.txt'),Path('/tmp/p196-serotine651-one-zero-eleven-closed-goal-repair/sources/ImportedAudit.lean.txt'),'74746292835c0f2780f322ff73222349910ad024','11242dc22096d856450428f8d2044690d58064f4','641f5c8645086b99156345f36138f7a99769cc82'),
 ('FourteenThirteen',Path('/tmp/p196-root95-1413-repair-review/COMBINED_REVIEW.json'),Path('/tmp/p196-root95-170-continuations-inputs/FourteenThirteen.source.lean'),Path('/tmp/p196-root95-170-continuations-inputs/FourteenThirteen.audit.lean'),'624c173061b2205ee00bcdd63b036e0e20643b52','5489641b448e3db65a2eea3ab67fcd8b1c03eb01','19d6e1a74b897b667f6f3082f2e41ad1056e0b51'),
 ('M220',P/'M220.review-fields.json',Path('/tmp/p196-serotine659-m220-timeout-proof-isolation/sources/FourteenTwoSevenSixIncoming.lean.txt'),Path('/tmp/p196-serotine659-m220-timeout-proof-isolation/sources/ImportedAudit.lean.txt'),'5de8dd558798448d7c1a655d8571f12740f7482a','729167735eec8849a49b45d76dae8428a0826d6a','9e5d67ae38e631aea165a28489e1ee62b2156ddc')]
if (P/'ZeroLow.review-fields.json').exists():
    z=json.loads((P/'ZeroLow.review-fields.json').read_text());q=Path('/tmp/p196-root95-five-nine-zero-nine-low')
    specs.insert(2,('ZeroLow',P/'ZeroLow.review-fields.json',q/'FiveNineZeroNineLowGrowing.lean',q/'ImportedAudit.lean','d91941169336124e0a5b1ea528a66d629d4df0fd',z['full_review']['commit'],z['full_review']['git_blob']))
targets=[];checks=[]
def ck(n,b):checks.append(dict(name=n,passed=bool(b)));assert b,n
ck('sealed173 providers',len(M['providers'])==173 and rp['provider_count']==173)
ck('exact sealed173 source/object table',pin((R/'PROVIDERS173.json').read_bytes())['git_blob']=='5312b80dd6ff41a68fc91b5f94ea761f6e6ce8e5')
ck('exact sealed173 extra map',pin((R/'LOCAL_EXTRA_INPUTS.json').read_bytes())['git_blob']=='95887db21d6d600b11ec03f2d59722027f032b5b')
known={p['module'] for p in M['providers']}
for key,reviewpath,sourcepath,auditpath,author,review,blob in specs:
    d=json.loads(reviewpath.read_text());S=sourcepath.read_text();A=auditpath.read_text()
    ck(key+' full distinct review passes',d['checks_failed']==0 and d['status']=='SOURCE_API_PASS_NATIVE_PENDING')
    ps,pa=pin(S.encode()),pin(A.encode());ck(key+' exact source/audit pins',same(ps,d['source']) and same(pa,d['audit']))
    if 'full_review' in d:ck(key+' exact full review reference',d['full_review']['commit']==review and d['full_review']['git_blob']==blob)
    else:ck(key+' exact whole local review pin',pin(reviewpath.read_bytes())['git_blob']==blob)
    ck(key+' only accepted imports',all(n in known or n in ['Lean','Init','Std'] for n in re.findall(r'^import (\S+)',S,re.M)))
    ck(key+' is not an accepted module',d['module'] not in known)
    eps=[]
    for ep in d['endpoints']:
        name=ep if isinstance(ep,str) else ep.get('fully_qualified_name',ep.get('name'))
        if '.' not in name:name=d['module']+'.'+name
        raw=re.search(r'^theorem '+re.escape(name.split('.')[-1])+r'([\s\S]*?)\s*:=',S,re.M).group(1).rstrip()
        args=d['argument_order'][name]
        ck(key+' whole public/imported '+name,raw==d['raw_public_types'][name] and 'example'+raw+' :=' in A)
        ck(key+' explicit callers '+name,name+' '+' '.join(args) in A)
        eps.append(dict(name=name,raw_type=raw,callers=args))
    for role,body,pn in [('source',S,ps),('audit',A,pa)]:
        q=P/(key+'.'+role+'.lean');q.write_text(body);E['files'].append(pn|{'path':str(q)})
    targets.append(dict(module=d['module'],kind='FIRST_NATIVE_CONTINUATION_OR_MEASURED_PROOF_REPAIR',source=ps,audit=pa,endpoints=eps,source_commit=author,independent_source_review=review,review_blob=blob))
    known.add(d['module'])
M['targets']=targets
M.update(continuation='First M222/M223 actual return continuations, then independently reviewed current1011/1413/M220 proof repairs; optional reviewed full zero-third same-row refinement. All173 accepted source/object pairs are reused from sealed1573c5f1 without recompilation or replay.',source_status='SOURCE_API_REVIEWED_NATIVE_PENDING',prior_accepted_targets_selected_again=0)
extra=P/'LOCAL_EXTRA_INPUTS.json';extra.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n');M['local_extra_inputs']=pin(extra.read_bytes())|{'path':str(extra)}
manifest=P/'MANIFEST.json';manifest.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
out=dict(status='PASS',providers=173,accepted_reuse_commit='1573c5f17bc8ec79fd250ed1c80ab7450c5900f1',targets=[t['module'] for t in targets],endpoints=sum(len(t['endpoints']) for t in targets),callers=sum(len(e['callers']) for t in targets for e in t['endpoints']),manifest=pin(manifest.read_bytes()),extra=pin(extra.read_bytes()),checks=checks,checks_passed=len(checks),checks_failed=0,accepted_proof_repetitions=0)
(P/'PREP_RECEIPT.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='checks'}))
