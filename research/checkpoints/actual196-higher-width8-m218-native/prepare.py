import json,pathlib,re,hashlib,copy,difflib
P=pathlib.Path('/tmp/p196-root95-higher-width8-m218-inputs')
M=json.loads(pathlib.Path('/tmp/p196-root95-four-namespaced-inputs/MANIFEST.json').read_text())
E=json.loads(pathlib.Path('/tmp/p196-root95-four-namespaced-inputs/LOCAL_EXTRA_INPUTS.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def addfile(p):
 r=pin(p.read_bytes())|{'path':str(p)};E['files'].append(r)
 return {k:r[k] for k in ('bytes','sha256','git_blob')}
def typ(s,n):return re.search(r'\btheorem\s+'+re.escape(n)+r'([\s\S]*?)\s*:=',s).group(1).rstrip()
def addaccepted(run,short,custody):
 td=pathlib.Path(run)/'p196-root95-evidence/targets'/short;r=json.loads((td/'RESULT.json').read_text())
 assert r['accepted'] and all(s['status']=='PASS' for s in r['stages'])
 mod=r['module'];sp=r['source']|{'path':str(td/'source.lean.txt')}
 op=r['stages'][-1]['object_after']|{'path':str(td/'objects'/pathlib.Path(mod.replace('.','/')).with_suffix('.olean'))}
 for v in [sp,op]:assert all(pin(pathlib.Path(v['path']).read_bytes())[h]==v[h] for h in ['bytes','sha256','git_blob'])
 existing={p['module']:p for p in M['providers']}
 if mod in existing:
  assert all(existing[mod][k][h]==v[h] for k,v in [('source',sp),('object',op)] for h in ['bytes','sha256','git_blob']);return
 E['files'] += [sp,op]
 M['providers'].append(dict(module=mod,imports=re.findall(r'^import (\S+)',(td/'source.lean.txt').read_text(),re.M),source=sp,object=op,acceptance=dict(status=r['status'],custody_commit=custody,original_result_path=str(td/'RESULT.json'),no_repeat_proof=True)))
for short in ['TwoFourteenElevenFourthBound','FiveNineZeroStrongFourth','ThreeFourEightFifthSelection','ThreeFiveElevenFifthSelection']:
 run='/tmp/p196-root95-bound-and-repair-run-1'
 if (pathlib.Path(run)/'p196-root95-evidence/targets'/short/'RESULT.json').exists():addaccepted(run,short,'d4f02bf813a0d5a06db4eca0ebe5794d4ae7dc42')
for short in ['FourteenFourThirdEighteen','TenFifteenNineSevenIncoming']:
 addaccepted('/tmp/p196-root95-four-namespaced-run-1',short,'ORIGINAL_RECEIPTS_COLLECTED_REMOTE_CUSTODY_IN_PROGRESS')
oldtargets={t['module'].rsplit('.',1)[1]:t for t in M['targets']}
w=copy.deepcopy(oldtargets['TenEighteenNineNineWidthEight'])
wp=json.loads((P/'WIDTH8_PEER.json').read_text())
assert wp['checks_failed']==0 and wp['checks_passed']==51
for k in ['source','audit']:assert all(w[k][h]==wp[k][h] for h in ['bytes','sha256','git_blob'])
w.update(independent_source_review='b455c74c80c6948ae22905582f4434b5de676210',review_blob='0b1efa68a8dfeddd32cbdc974bcdd7e859bd3d8e')
hpeer=json.loads((P/'HIGHER_PEER.json').read_text())
assert hpeer['checks_passed']==31 and hpeer['checks_failed']==0
hs=pathlib.Path('/tmp/p196-root95-higher-neutral/TenEighteenNineHigherIncoming.lean');ha=hs.with_name('TenEighteenNineHigherIncoming.audit.lean')
for k,f in [('source',hs),('audit',ha)]:assert all(pin(f.read_bytes())[x]==hpeer[k][x] for x in ['bytes','sha256','git_blob'])
endpoints=[]
for ep in hpeer['endpoints']:
 n=ep if isinstance(ep,str) else ep['fully_qualified_name']
 raw=typ(hs.read_text(),n.rsplit('.',1)[1]);assert raw.strip()==hpeer['raw_public_types'][n].strip()
 args=hpeer['argument_order'][n]
 assert ('namespace '+hpeer['module']+'.ImportedAudit') in ha.read_text()
 assert re.search(r'\s+'.join(re.escape(x) for x in [n.rsplit('.',1)[1]]+args),ha.read_text())
 endpoints.append(dict(name=n,raw_type=raw,callers=args))
h=dict(module=hpeer['module'],kind='NEW_REVIEWED_HIGHER_NEUTRAL_HISTORY',source=addfile(hs),audit=addfile(ha),endpoints=endpoints,source_commit='d47ec36c806d03ed1935e2be59461217c549c65e',independent_source_review='732b6c277d830b4da5faec1bf337e9a3d026fbb0',review_blob='b9c1826437e8a3ff321fbd1cece1784dc05a7643')
m=copy.deepcopy(oldtargets['FourteenElevenSevenSixExclusion'])
old=pathlib.Path('/tmp/p196-root95-four-namespaced-run-1/p196-root95-evidence/targets/FourteenElevenSevenSixExclusion/source.lean.txt').read_text()
new=(P/'FourteenElevenSevenSixExclusion.lean').read_text()
diff=list(difflib.unified_diff(old.splitlines(True),new.splitlines(True)))
a=[x[1:] for x in diff if x.startswith('-') and not x.startswith('---')]
b=[x[1:] for x in diff if x.startswith('+') and not x.startswith('+++')]
assert len(a)==len(b)==1 and a[0].replace('hp h0 (by omega)','hp h0 (by change 11 ≤ q 1; omega)')==b[0]
assert len(new.encode())-len(old.encode())==19
assert all(typ(old,x['name'].rsplit('.',1)[1])==typ(new,x['name'].rsplit('.',1)[1])==x['raw_type'].rstrip() for x in m['endpoints'])
m['source']=addfile(P/'FourteenElevenSevenSixExclusion.lean')
assert m['source']['git_blob']=='1476457e69868efdb1d4df5f2d24b181a48b8658'
m.update(kind='NEW_MEASURED_ALIAS_NORMALIZATION',source_commit='cb281c5dba96b18f30d7fbb6d4f96b58702c11c7')
review=dict(schema='p196-exact-bound-let-alias-review-v1',status='SOURCE_DELTA_PASS_NATIVE_PENDING',reviewer='Root95',author='Serotine659/M193',source=m['source'],audit=m['audit'],checks_passed=9,checks_failed=0,exact_frame=dict(before=a[0],after=b[0]),raw_public_types={e['name']:e['raw_type'] for e in m['endpoints']},argument_order={e['name']:e['callers'] for e in m['endpoints']},observations=['single +19-byte proof argument normalizes existing q definition','source has no other change','all five full public statements literal','all36 callers literal','full6235-byte audit unchanged','existing mathematical assumptions unchanged','measured original failure preserved','accepted M217 exact object reused without proof execution','permitted axioms and strict settings unchanged'],qualification='The original41/0 source/API review did not establish native acceptance; its local alias-normalization omission is disclosed. This repaired source needs all native gates.')
rp=P/'M218_ALIAS_REVIEW.json';rp.write_text(json.dumps(review,indent=2,ensure_ascii=False)+'\n');m['independent_repair_review']=pin(rp.read_bytes())|{'path':str(rp)}
M['targets']=[w,m,h]
seen={x['module'] for x in M['providers']}
for t in M['targets']:
 assert t['module'] not in seen
 f=next(x['path'] for x in E['files'] if x['git_blob']==t['source']['git_blob'])
 imports=re.findall(r'^import (\S+)',pathlib.Path(f).read_text(),re.M)
 assert all(x in seen or x in ['Lean','Std','Init'] for x in imports),(t['module'],imports)
 seen.add(t['module'])
M.update(continuation='Current width8 exact namespace repair; M218 exact measured alias repair; first higher13/14/15 history. Prior accepted targets imported without new proof execution.',source_status='SOURCE_API_REVIEWED_NATIVE_PENDING',prior_accepted_targets_selected_again=0)
ep=P/'LOCAL_EXTRA_INPUTS.json';ep.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n');M['local_extra_inputs']=pin(ep.read_bytes())|{'path':str(ep)}
mp=P/'MANIFEST.json';mp.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
receipt=dict(providers=len(M['providers']),targets=[t['module'] for t in M['targets']],endpoints=sum(len(t['endpoints']) for t in M['targets']),callers=sum(len(e['callers']) for t in M['targets'] for e in t['endpoints']),manifest=pin(mp.read_bytes()),extra=pin(ep.read_bytes()),repair_review=pin(rp.read_bytes()))
(P/'PREP_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))



