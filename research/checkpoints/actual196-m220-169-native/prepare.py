import pathlib,json,re,hashlib
P=pathlib.Path('/tmp/p196-root95-m220-169-inputs');P.mkdir(exist_ok=True)
M=json.loads(pathlib.Path('/tmp/p196-root95-selected-m220-inputs/MANIFEST.json').read_text());E=json.loads(pathlib.Path('/tmp/p196-root95-selected-m220-inputs/LOCAL_EXTRA_INPUTS.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def addfile(p):
 v=pin(p.read_bytes());E['files'].append(v|{'path':str(p)});return v
td=pathlib.Path('/tmp/p196-root95-selected-m220-run-1/p196-root95-evidence/targets/TenEighteenNineSelectedFourth');r=json.loads((td/'RESULT.json').read_text());assert r['accepted'] and all(s['status']=='PASS' for s in r['stages'])
mod=r['module'];sp=r['source']|{'path':str(td/'source.lean.txt')};op=r['object']|{'path':str(td/'objects'/pathlib.Path(mod.replace('.','/')).with_suffix('.olean'))}
for v in [sp,op]:assert all(pin(pathlib.Path(v['path']).read_bytes())[k]==v[k] for k in ['bytes','sha256','git_blob'])
E['files'] += [sp,op];M['providers'].append(dict(module=mod,imports=re.findall(r'^import (\S+)',pathlib.Path(sp['path']).read_text(),re.M),source=sp,object=op,acceptance=dict(status=r['status'],original_result_path=str(td/'RESULT.json'),custody_commit='f99c2c93fdf74d0ed9c8cf26b269b17c4a0bcb7e',original_review='9ba177d66afb9a41dd37beb6c3b3ac13dc627cb9',no_repeat_proof=True)))
cp=json.loads(pathlib.Path('/tmp/p196-cp159-custody-root95/PROVIDER.json').read_text());assert cp['module'] not in {p['module'] for p in M['providers']}
for key in ['source','object']:
 v=cp[key];assert all(pin(pathlib.Path(v['path']).read_bytes())[k]==v[k] for k in ['bytes','sha256','git_blob']);E['files'].append(v)
M['providers'].append(cp)
for p in M['providers']:
 if p['module']=='P196.Actual196NongrowthAdjacency.TwoNineTwelveEightExclusion':p['acceptance'].update(custody_status='ORIGINAL_PACKET_SEALED',custody_commit='93f13c67ce9aa58f85cabc0bd33f51a0b0adf473')
z=json.loads(pathlib.Path('/tmp/p196-root95-m220-repair-review/INPUTS.json').read_text())
(P/'FourteenTwoSevenSixIncoming.lean').write_text(z['source']);(P/'FourteenTwoSevenSixIncoming.audit.lean').write_text(z['audit'])
specs=[
('M220',P/'FourteenTwoSevenSixIncoming.lean',P/'FourteenTwoSevenSixIncoming.audit.lean',pathlib.Path('/tmp/p196-root95-m220-repair-review/COMBINED_REVIEW.json'),'91f3332e076690402a2cc0b4764a926adab4b6da','8c7afc5ce318677b2f9fae1275471047f109d7f2'),
('169',pathlib.Path('/tmp/p196-root95-169-review/source.txt'),pathlib.Path('/tmp/p196-root95-169-review/audit.txt'),pathlib.Path('/tmp/p196-root95-169-review/COMBINED_REVIEW.json'),'cdfe709886c938a285d976f7dc189ac22e5f4098','1a15b0ad3308816635e456a3a694f1725f1d00d5')]
targets=[]
for key,src,aud,peer,author,review in specs:
 d=json.loads(peer.read_text());assert d['checks_failed']==0 and d['status']=='SOURCE_API_PASS_NATIVE_PENDING';source=src.read_text();audit=aud.read_text();ps=addfile(src);pa=addfile(aud)
 assert all(ps[k]==d['source'][k] and pa[k]==d['audit'][k] for k in ['bytes','sha256','git_blob'])
 endpoints=[]
 for ep in d['endpoints']:
  name=ep if isinstance(ep,str) else ep.get('fully_qualified_name',ep.get('name'))
  if '.' not in name:name=d['module']+'.'+name
  n=name.rsplit('.',1)[1];raw=re.search(r'^theorem '+re.escape(n)+r'([\s\S]*?)\s*:=',source,re.M).group(1).rstrip();assert raw==d['raw_public_types'][name]
  args=d['argument_order'][name];assert 'example'+raw+' :=' in audit and name+' '+' '.join(args) in audit
  endpoints.append(dict(name=name,raw_type=raw,callers=args))
 targets.append(dict(module=d['module'],kind='NEW_OR_EXACT_MEASURED_REPAIR_FULL_HISTORY',source=ps,audit=pa,endpoints=endpoints,source_commit=author,independent_source_review=review,review_blob=pin(peer.read_bytes())['git_blob']))
known={p['module'] for p in M['providers']};assert len(known)==len(M['providers'])==169
for t in targets:
 assert t['module'] not in known
 src=next(x['path'] for x in E['files'] if x['git_blob']==t['source']['git_blob'])
 assert all(x in known or x in ['Lean','Init','Std'] for x in re.findall(r'^import (\S+)',pathlib.Path(src).read_text(),re.M))
 known.add(t['module'])
M['targets']=targets;M.update(continuation='Exactly qualified M220 measured repair and first uniform low-third169 four-step history; existing CP159 accepted pair recovered without proof repetition.',source_status='SOURCE_API_REVIEWED_NATIVE_PENDING',prior_accepted_targets_selected_again=0)
extra=P/'LOCAL_EXTRA_INPUTS.json';extra.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n');M['local_extra_inputs']=pin(extra.read_bytes())|{'path':str(extra)}
manifest=P/'MANIFEST.json';manifest.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
receipt=dict(providers=len(M['providers']),targets=[t['module'] for t in targets],endpoints=2,callers=sum(len(e['callers']) for t in targets for e in t['endpoints']),manifest=pin(manifest.read_bytes()),extra=pin(extra.read_bytes()),accepted_proof_repetitions=0)
(P/'PREP_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
