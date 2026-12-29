import json,pathlib,re,hashlib
P=pathlib.Path('/tmp/p196-root95-selected-m220-inputs');D=json.loads((P/'PREPARATION_INPUTS.json').read_text())
M=json.loads(pathlib.Path('/tmp/p196-root95-29128-repaired-native-inputs/MANIFEST.json').read_text());E=json.loads(pathlib.Path('/tmp/p196-root95-29128-repaired-native-inputs/LOCAL_EXTRA_INPUTS.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def file(p):
 v=pin(p.read_bytes());E['files'].append(v|{'path':str(p)});return v
td=pathlib.Path('/tmp/p196-root95-29128-repaired-native-run-1/p196-root95-evidence/targets/TwoNineTwelveEightExclusion')
r=json.loads((td/'RESULT.json').read_text());assert r['accepted'] and all(s['status']=='PASS' for s in r['stages']);mod=r['module'];assert mod not in {p['module'] for p in M['providers']}
sp=r['source']|{'path':str(td/'source.lean.txt')};op=r['object']|{'path':str(td/'objects'/pathlib.Path(mod.replace('.','/')).with_suffix('.olean'))}
for v in [sp,op]:assert all(pin(pathlib.Path(v['path']).read_bytes())[k]==v[k] for k in ['bytes','sha256','git_blob'])
E['files'] += [sp,op];M['providers'].append(dict(module=mod,imports=re.findall(r'^import (\S+)',pathlib.Path(sp['path']).read_text(),re.M),source=sp,object=op,acceptance=dict(status=r['status'],original_result_path=str(td/'RESULT.json'),custody_status='M191 sealing completed exact original packet',no_repeat_proof=True)))
(P/'FourteenTwoSevenSixIncoming.lean').write_text(D['M220_source']);(P/'FourteenTwoSevenSixIncoming.audit.lean').write_text(D['M220_audit'])
specs=[
('Selected',pathlib.Path('/tmp/p196-root95-higher-selected/TenEighteenNineSelectedFourth.lean'),pathlib.Path('/tmp/p196-root95-higher-selected/TenEighteenNineSelectedFourth.audit.lean'),'6347965927c2249f307089077422f86cca2f3d3b','9ba177d66afb9a41dd37beb6c3b3ac13dc627cb9','16b81210ee9a09a7a5ccb11299f846687e675624'),
('M220',P/'FourteenTwoSevenSixIncoming.lean',P/'FourteenTwoSevenSixIncoming.audit.lean','a5cc15918a4cfea5b725c870039fe4bd7c207176','6ca75485bef1a77b962a4df02c3fb29db3dc330d','3e0edf811d5f0507416bbc32da2c39bb91a93ba7')]
targets=[]
for key,src,aud,author,review,blob in specs:
 d=D[key];assert d['checks_failed']==0 and d['status']=='SOURCE_API_PASS_NATIVE_PENDING'
 source=src.read_text();audit=aud.read_text();ps=file(src);pa=file(aud)
 assert all(ps[k]==d['source'][k] and pa[k]==d['audit'][k] for k in ['bytes','sha256','git_blob'])
 endpoints=[]
 for ep in d['endpoints']:
  name=ep if isinstance(ep,str) else ep.get('fully_qualified_name',ep.get('name'))
  if '.' not in name:name=d['module']+'.'+name
  n=name.rsplit('.',1)[1]
  raw=re.search(r'^theorem '+re.escape(n)+r'([\s\S]*?)\s*:=',source,re.M).group(1).rstrip();assert raw==d['raw_public_types'][name]
  args=d['argument_order'][name];assert 'example'+raw+' :=' in audit and name+' '+' '.join(args) in audit
  endpoints.append(dict(name=name,raw_type=raw,callers=args))
 targets.append(dict(module=d['module'],kind='NEW_REVIEWED_FULL_ACTUAL_HISTORY_CONSUMER',source=ps,audit=pa,endpoints=endpoints,source_commit=author,independent_source_review=review,review_blob=blob))
M['targets']=targets;seen={p['module'] for p in M['providers']}
for t in targets:
 assert t['module'] not in seen
 f=next(x['path'] for x in E['files'] if x['git_blob']==t['source']['git_blob'])
 for mod in re.findall(r'^import (\S+)',pathlib.Path(f).read_text(),re.M):assert mod in seen or mod in ['Init','Lean','Std'],(t['module'],mod)
 seen.add(t['module'])
M.update(continuation='Full higher selected-history consumer after newly accepted29128; M220 two-step arithmetic bridge with original CP152 history reuse. Only two fresh targets.',prior_accepted_targets_selected_again=0,source_status='SOURCE_API_REVIEWED_NATIVE_PENDING')
ep=P/'LOCAL_EXTRA_INPUTS.json';ep.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n');M['local_extra_inputs']=pin(ep.read_bytes())|{'path':str(ep)}
mp=P/'MANIFEST.json';mp.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
receipt=dict(providers=len(M['providers']),targets=[t['module'] for t in targets],endpoints=sum(len(t['endpoints']) for t in targets),callers=sum(len(e['callers']) for t in targets for e in t['endpoints']),manifest=pin(mp.read_bytes()),extra=pin(ep.read_bytes()),prior_accepted_proof_executions=0)
(P/'PREP_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))


