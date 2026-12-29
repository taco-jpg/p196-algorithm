import json,pathlib,re,hashlib,copy
P=pathlib.Path('/tmp/p196-root95-four-new-inputs');D=json.loads((P/'PREPARATION_INPUTS.json').read_text())
M=json.loads(pathlib.Path('/tmp/p196-root95-m217-native-inputs/MANIFEST.json').read_text())
E=json.loads(pathlib.Path('/tmp/p196-root95-m217-native-inputs/LOCAL_EXTRA_INPUTS.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def fresh(name,text):
 p=P/name;p.write_text(text);v=pin(p.read_bytes());E['files'].append(v|{'path':str(p)});return v
def typ(s,n):return re.search(r'\btheorem\s+'+re.escape(n)+r'([\s\S]*?)\s*:=',s).group(1).rstrip()
def add_provider(row):
 existing={r['module']:r for r in M['providers']}
 if row['module'] in existing:
  assert all(existing[row['module']][k][h]==row[k][h] for k in ['source','object'] for h in ['bytes','sha256','git_blob']);return
 for k in ['source','object']:
  r=row[k];assert all(pin(pathlib.Path(r['path']).read_bytes())[h]==r[h] for h in ['bytes','sha256','git_blob'])
  E['files'].append(r)
 M['providers'].append(row)
pdir=pathlib.Path('/tmp/p196-root95-bound-and-repair-run-1/p196-root95-evidence/targets/TenEighteenNineNineIncoming')
result=json.loads((pdir/'RESULT.json').read_text());assert result['accepted'] and all(s['status']=='PASS' for s in result['stages'])
pmod=result['module']
add_provider(dict(module=pmod,imports=re.findall(r'^import (\S+)',(pdir/'source.lean.txt').read_text(),re.M),source=result['source']|{'path':str(pdir/'source.lean.txt')},object=result['stages'][-1]['object_after']|{'path':str(pdir/'objects/P196/Actual196NongrowthAdjacency/TenEighteenNineNineIncoming.olean')},acceptance=dict(status=result['status'],custody_commit='d4f02bf813a0d5a06db4eca0ebe5794d4ae7dc42',original_result_path=str(pdir/'RESULT.json'),no_repeat_proof=True)))
cp=json.loads(pathlib.Path('/tmp/p196-cp158-custody-618/PROVIDERS_NINE.json').read_text());assert cp['provider_count']==9
for row in cp['providers']:add_provider(row)
old=D['m217Old'];new=D['m217Source']
before='(h : NoOverflow [10,15,9,7] s 0 0)'
after='(h : SevenColumn.NoOverflow [10,15,9,7] s 0 0)'
assert old.count(before)==1 and old.replace(before,after,1)==new
m217=copy.deepcopy(M['targets'][0]);assert m217['module'].endswith('.TenFifteenNineSevenIncoming')
m217['source']=fresh('TenFifteenNineSevenIncoming.lean',new)
assert m217['source']['git_blob']=='d0cef8a9d790d65442e818b03a5df09ebc9dffc4'
m217['audit']=fresh('TenFifteenNineSevenIncoming.audit.lean',D['m217Audit'])
assert all(typ(old,x['name'].rsplit('.',1)[1])==typ(new,x['name'].rsplit('.',1)[1])==x['raw_type'].rstrip() for x in m217['endpoints'])
delta=dict(schema='p196-exact-private-type-qualification-review-v1',status='SOURCE_DELTA_PASS_NATIVE_PENDING',reviewer='Root95',author='Serotine659/M193',author_commit='ce2277ccd0aec217458315932c4623e629e38d42',source=m217['source'],audit=m217['audit'],exact_frame=dict(before=before,after=after),raw_public_types={x['name']:x['raw_type'] for x in m217['endpoints']},argument_order={x['name']:x['callers'] for x in m217['endpoints']},checks_passed=8,checks_failed=0,observations=['exact one private annotation qualifier plus12 bytes','all other source bytes literal','all three complete public types literal','all18 caller arguments unchanged','entire6569 byte audit literal','all mathematical proof bodies unchanged','source options and native limits unchanged','old18.691727858s failure and downstream rejected sorryAx preserved'],qualification='The prior56/0 source/API review missed bare private NoOverflow name resolution. It did not establish native acceptance. This exact qualification addresses the measured root diagnostic; the repaired candidate still requires all native gates.')
(P/'M217_REPAIR_REVIEW.json').write_text(json.dumps(delta,indent=2,ensure_ascii=False)+'\n')
m217['kind']='NEW_MEASURED_PRIVATE_TYPE_QUALIFICATION'
m217['source_commit']='ce2277ccd0aec217458315932c4623e629e38d42'
m217['independent_repair_review']=pin((P/'M217_REPAIR_REVIEW.json').read_bytes())|{'path':str(P/'M217_REPAIR_REVIEW.json')}
targets={}
refs={'Width8':('0090701b0086580c2b71838b2e37a66d905c91d2','7d76523a95ba942d68a3614bd56301bdd643a41c','cd12d23b3626b6fb063ee6f16036a7e98b7b933b'),'Fourteen':('0bc541fd38c36798794bb1ea9076026e9b7e4b1c','8638543748ec5c48bd6c755bda317933e3d70d1e','d11e396f5a4ace0e4882d3d42bd7995040d42c35'),'M218':('0441f13d4fd5ebf63610c0033e1283ad9b2f33c0','e3954b73ed269556b981892dbffcef33261a8da4','1ee0a1ea21bb0aaf01aa43b2bc70798dd1f73cf8')}
for key in ['Width8','Fourteen','M218']:
 d=D[key];p=d['peer'];assert p['checks_failed']==0 and p['status']=='SOURCE_API_PASS_NATIVE_PENDING'
 mod=p['module'];short=mod.rsplit('.',1)[1];sp=fresh(short+'.lean',d['source']);ap=fresh(short+'.audit.lean',d['audit'])
 assert all(sp[h]==p['source'][h] and ap[h]==p['audit'][h] for h in ['bytes','sha256','git_blob'])
 ex=[x.rstrip() for x in re.findall(r'\bexample([\s\S]*?)\s*:=',d['audit'])]
 endpoints=[]
 for i,ep in enumerate(p['endpoints']):
  n=ep if isinstance(ep,str) else ep['fully_qualified_name']
  raw=typ(d['source'],n.rsplit('.',1)[1]);pr=(p['raw_public_types'] or {}).get(n) if p.get('raw_public_types') else None
  if pr is None:pr=ep['raw_type']
  assert raw.strip()==pr.strip() and ex[i]==raw
  args=p['argument_order'][n]
  assert n+' '+' '.join(args) in d['audit']
  endpoints.append(dict(name=n,raw_type=raw,callers=args))
 targets[key]=dict(module=mod,kind='NEW_REVIEWED_ACTUAL_ORBIT_CONSEQUENCE',source=sp,audit=ap,endpoints=endpoints,source_commit=refs[key][0],independent_source_review=refs[key][1],review_blob=refs[key][2])
M['targets']=[targets['Width8'],targets['Fourteen'],m217,targets['M218']]
seen={r['module'] for r in M['providers']}
for t in M['targets']:
 assert t['module'] not in seen
 src=next(pathlib.Path(r['path']).read_text() for r in E['files'] if r['git_blob']==t['source']['git_blob'])
 imports=re.findall(r'^import (\S+)',src,re.M)
 assert all(x in seen or x in ['Lean','Std','Init'] for x in imports),imports
 seen.add(t['module'])
M['continuation']='First width8 and1440/selector native; repaired M217; first M218, preserving all complete interfaces. CP158 exact accepted closure imported without proof repetition.'
M['source_status']='SOURCE_API_REVIEWED_NATIVE_PENDING';M['prior_accepted_targets_selected_again']=0
ep=P/'LOCAL_EXTRA_INPUTS.json';ep.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n');M['local_extra_inputs']=pin(ep.read_bytes())|{'path':str(ep)}
mp=P/'MANIFEST.json';mp.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
receipt=dict(providers=len(M['providers']),targets=[x['module'] for x in M['targets']],endpoints=sum(len(t['endpoints']) for t in M['targets']),callers=sum(len(e['callers']) for t in M['targets'] for e in t['endpoints']),manifest=pin(mp.read_bytes()),extra=pin(ep.read_bytes()),repair_review=pin((P/'M217_REPAIR_REVIEW.json').read_bytes()))
(P/'PREP_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))

