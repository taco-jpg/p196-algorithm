import json,pathlib,re,hashlib
P=pathlib.Path('/tmp/p196-root95-shifted-29128-width10-inputs');D=json.loads((P/'PREPARATION_INPUTS.json').read_text())
M=json.loads(pathlib.Path('/tmp/p196-root95-higher-width8-m218-inputs/MANIFEST.json').read_text())
E=json.loads(pathlib.Path('/tmp/p196-root95-higher-width8-m218-inputs/LOCAL_EXTRA_INPUTS.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def addfile(p):
 v=pin(p.read_bytes());E['files'].append(v|{'path':str(p)});return v
def accepted(run,short,custody):
 td=pathlib.Path(run)/'p196-root95-evidence/targets'/short;r=json.loads((td/'RESULT.json').read_text());assert r['accepted'] and all(s['status']=='PASS' for s in r['stages'])
 mod=r['module'];sp=r['source']|{'path':str(td/'source.lean.txt')};op=r['object']|{'path':str(td/'objects'/pathlib.Path(mod.replace('.','/')).with_suffix('.olean'))}
 for v in [sp,op]:assert all(pin(pathlib.Path(v['path']).read_bytes())[x]==v[x] for x in ['bytes','sha256','git_blob'])
 old={v['module']:v for v in M['providers']}
 if mod in old:
  assert all(old[mod][k][x]==v[x] for k,v in [('source',sp),('object',op)] for x in ['bytes','sha256','git_blob']);return
 E['files'] += [sp,op]
 M['providers'].append(dict(module=mod,imports=re.findall(r'^import (\S+)',(td/'source.lean.txt').read_text(),re.M),source=sp,object=op,acceptance=dict(status=r['status'],custody_commit=custody,original_result_path=str(td/'RESULT.json'),no_repeat_proof=True)))
for run,custody in [('/tmp/p196-root95-six-repair-run-1','66a3695b72af241607cfdb5872834bddca390b46'),('/tmp/p196-root95-bound-and-repair-run-1','d4f02bf813a0d5a06db4eca0ebe5794d4ae7dc42'),('/tmp/p196-root95-higher-width8-m218-run-1','ORIGINAL_GATES_COMPLETE_REMOTE_CUSTODY_IN_PROGRESS')]:
 for t in json.loads((pathlib.Path(run)/'p196-root95-evidence/STATE.json').read_text())['targets']:
  if t['accepted']:accepted(run,t['module'].rsplit('.',1)[1],custody)
specs=[
('Width10',None,None,'0825dbc29df63a8a6f963f5704a53036aef2bf6c','906238495f6ce2d44bd1c833dd098a2142ceda88','983112c992d76c2c99fff1ca5cf4a07d4e7e2cfe'),
('Shifted','/tmp/p196-shifted513-618/FiveThirteenShiftedExclusion.lean','/tmp/p196-shifted513-618/ImportedAudit.lean','cdc9392c94b87a4a61864047be89b5ab7ccc690d','deba7074c66cee5e919a9bb9a505eb9b4d775fcf','ef350b9bfa4f35265c12fc9f4642c84dba8256f9'),
('Root','/tmp/p196-root95-29128-exclusion/TwoNineTwelveEightExclusion.lean','/tmp/p196-root95-29128-exclusion/TwoNineTwelveEightExclusion.audit.lean','a359c04890c6e7a41f037e102ed4cd29dae74037','d16be7a1a401d44fb1c8980b6c232c57dfcb9a3e','970ff87679e5a8053221825e6094ea784a031be0')]
targets=[]
for key,sp,ap,author,review,blob in specs:
 d=D[key];mod=d['module'];short=mod.rsplit('.',1)[1]
 assert d['checks_failed']==0 and d['status']=='SOURCE_API_PASS_NATIVE_PENDING'
 if sp is None:
  sp=P/(short+'.lean');ap=P/(short+'.audit.lean');sp.write_text(d['source_body']);ap.write_text(d['audit_body'])
 else:sp=pathlib.Path(sp);ap=pathlib.Path(ap)
 source=sp.read_text();audit=ap.read_text();sPin=addfile(sp);aPin=addfile(ap)
 assert all(sPin[k]==d['source'][k] and aPin[k]==d['audit'][k] for k in ['bytes','sha256','git_blob'])
 endpoints=[]
 for ep in d['endpoints']:
  name=ep if isinstance(ep,str) else ep.get('name',ep.get('fully_qualified_name'))
  n=name.rsplit('.',1)[1];raw=re.search(r'^theorem '+re.escape(n)+r'([\s\S]*?)\s*:=',source,re.M).group(1).rstrip()
  assert raw.strip()==d['raw_public_types'][name].strip()
  args=d['argument_order'][name]
  assert 'example'+raw+' :=' in audit
  full=re.search(r'\s+'.join(re.escape(x) for x in [name]+args),audit)
  local=('open '+mod in audit or 'namespace '+mod in audit) and re.search(r'\s+'.join(re.escape(x) for x in [n]+args),audit)
  assert full or local
  endpoints.append(dict(name=name,raw_type=raw,callers=args))
 targets.append(dict(module=mod,kind='NEW_REVIEWED_ACTUAL_ORBIT_EXCLUSION_OR_CONSUMER',source=sPin,audit=aPin,endpoints=endpoints,source_commit=author,independent_source_review=review,review_blob=blob))
M['targets']=targets;seen={r['module'] for r in M['providers']}
for t in targets:
 assert t['module'] not in seen
 f=next(x['path'] for x in E['files'] if x['git_blob']==t['source']['git_blob'])
 for mod in re.findall(r'^import (\S+)',pathlib.Path(f).read_text(),re.M):assert mod in seen or mod in ['Init','Lean','Std'],(t['module'],mod)
 seen.add(t['module'])
M.update(continuation='Reviewed348 width10; new shifted513/216 exclusions; new all-width29128 exclusion. Whole original interfaces and only newly unaccepted proofs selected.',prior_accepted_targets_selected_again=0,source_status='SOURCE_API_REVIEWED_NATIVE_PENDING')
ep=P/'LOCAL_EXTRA_INPUTS.json';ep.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n');M['local_extra_inputs']=pin(ep.read_bytes())|{'path':str(ep)}
mp=P/'MANIFEST.json';mp.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
receipt=dict(providers=len(M['providers']),targets=[t['module'] for t in targets],endpoints=sum(len(t['endpoints']) for t in targets),callers=sum(len(e['callers']) for t in targets for e in t['endpoints']),manifest=pin(mp.read_bytes()),extra=pin(ep.read_bytes()),no_accepted_proof_repetitions=True)
(P/'PREP_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))


