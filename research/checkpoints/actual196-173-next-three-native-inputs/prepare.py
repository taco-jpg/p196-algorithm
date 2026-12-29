from pathlib import Path
import json,hashlib,re
P=Path('/tmp/p196-root95-173-next-three-inputs')
R=Path('/tmp/p196-accepted173-reuse-618')
M=json.loads((R/'BASE_MANIFEST170.json').read_text())
M['providers']=json.loads((R/'PROVIDERS173.json').read_text())['providers']
E=json.loads((R/'LOCAL_EXTRA_INPUTS.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def same(a,b):return all(a[k]==b[k] for k in ['bytes','sha256','git_blob'])
specs=[
 ('FourteenEightThree',P/'FourteenEightThree.review-fields.json',Path('/tmp/p196-root95-fourteen-eight-three/FourteenEightThreeSelection.lean'),Path('/tmp/p196-root95-fourteen-eight-three/ImportedAudit.lean'),'8ca73e9b44395ad6134a7bf15a214cd168cff0cf','b5375f1966528a259c0c0e077c9219deadf71387','1a72822275a6bd541dd0bd503537469320901ddf'),
 ('M223',Path('/tmp/p196-root95-m223-finish-review/COMBINED_REVIEW.json'),Path('/tmp/p196-serotine659-m223-finish-arguments-repair/sources/TenEighteenNineElevenTwelveIncoming.lean.txt'),Path('/tmp/p196-serotine659-m223-finish-arguments-repair/sources/ImportedAudit.lean.txt'),'83134fe3124e1273cd0a16833f2f94b79542ab02','acef3a3d72a97eba9f8c5d4fc010978e3b06e58a','18c66ef0e7a70cf422880062e6822cef01645e66'),
 ('M220',Path('/tmp/p196-root95-173-queue-inputs/M220.review-fields.json'),Path('/tmp/p196-serotine659-m220-timeout-proof-isolation/sources/FourteenTwoSevenSixIncoming.lean.txt'),Path('/tmp/p196-serotine659-m220-timeout-proof-isolation/sources/ImportedAudit.lean.txt'),'5de8dd558798448d7c1a655d8571f12740f7482a','729167735eec8849a49b45d76dae8428a0826d6a','9e5d67ae38e631aea165a28489e1ee62b2156ddc')]
targets=[];checks=[]
def ck(n,b):checks.append(dict(name=n,passed=bool(b)));assert b,n
ck('sealed173 exact table',len(M['providers'])==173 and pin((R/'PROVIDERS173.json').read_bytes())['git_blob']=='5312b80dd6ff41a68fc91b5f94ea761f6e6ce8e5')
ck('sealed173 exact extra map',pin((R/'LOCAL_EXTRA_INPUTS.json').read_bytes())['git_blob']=='95887db21d6d600b11ec03f2d59722027f032b5b')
known={p['module'] for p in M['providers']}
for key,rp,sp,ap,author,review,blob in specs:
 d=json.loads(rp.read_text());S=sp.read_text();A=ap.read_text();ps,pa=pin(S.encode()),pin(A.encode())
 ck(key+' distinct full review passes',d['checks_failed']==0 and d['status']=='SOURCE_API_PASS_NATIVE_PENDING')
 ck(key+' exact source and audit',same(ps,d['source']) and same(pa,d['audit']))
 if 'full_review' in d:ck(key+' full review receipt',d['full_review']['commit']==review and d['full_review']['git_blob']==blob)
 else:ck(key+' whole review receipt',pin(rp.read_bytes())['git_blob']==blob)
 ck(key+' all imports accepted',all(n in known or n in ['Lean','Init','Std'] for n in re.findall(r'^import (\S+)',S,re.M)))
 ck(key+' target not already accepted',d['module'] not in known)
 eps=[]
 for ep in d['endpoints']:
  name=ep if isinstance(ep,str) else ep.get('fully_qualified_name',ep.get('name'))
  if '.' not in name:name=d['module']+'.'+name
  raw=re.search(r'^theorem '+re.escape(name.split('.')[-1])+r'([\s\S]*?)\s*:=',S,re.M).group(1).rstrip();args=d['argument_order'][name]
  ck(key+' whole type '+name,raw==d['raw_public_types'][name] and 'example'+raw+' :=' in A)
  ck(key+' every explicit caller '+name,name+' '+' '.join(args) in A)
  eps.append(dict(name=name,raw_type=raw,callers=args))
 for role,body,pn in [('source',S,ps),('audit',A,pa)]:
  q=P/(key+'.'+role+'.lean');q.write_text(body);E['files'].append(pn|{'path':str(q)})
 targets.append(dict(module=d['module'],kind='FIRST_NATIVE_CONTINUATION_OR_MEASURED_PROOF_REPAIR',source=ps,audit=pa,endpoints=eps,source_commit=author,independent_source_review=review,review_blob=blob))
M['targets']=targets
M.update(continuation='First independently reviewed1483 selected predecessor, exact M223 finish-argument repair, then unrun current M220 proof isolation. All173 accepted providers reused without recompilation or replay.',source_status='SOURCE_API_REVIEWED_NATIVE_PENDING',prior_accepted_targets_selected_again=0)
ep=P/'LOCAL_EXTRA_INPUTS.json';ep.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n');M['local_extra_inputs']=pin(ep.read_bytes())|{'path':str(ep)}
mp=P/'MANIFEST.json';mp.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
out=dict(status='PASS',providers=173,accepted_reuse_commit='1573c5f17bc8ec79fd250ed1c80ab7450c5900f1',targets=[t['module'] for t in targets],endpoints=sum(len(t['endpoints']) for t in targets),callers=sum(len(e['callers']) for t in targets for e in t['endpoints']),manifest=pin(mp.read_bytes()),extra=pin(ep.read_bytes()),checks=checks,checks_passed=len(checks),checks_failed=0,accepted_proof_repetitions=0)
(P/'PREP_RECEIPT.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='checks'}))
