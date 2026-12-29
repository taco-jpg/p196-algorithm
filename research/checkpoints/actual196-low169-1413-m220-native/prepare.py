import pathlib,json,re,hashlib
P=pathlib.Path('/tmp/p196-root95-final-three-inputs');M=json.loads(pathlib.Path('/tmp/p196-root95-m220-169-inputs/MANIFEST.json').read_text());E=json.loads(pathlib.Path('/tmp/p196-root95-m220-169-inputs/LOCAL_EXTRA_INPUTS.json').read_text())
Q=pathlib.Path('/tmp/p196-root95-final-qualification-reviews');I=json.loads((Q/'INPUTS.json').read_text());J=json.loads((P/'1413_INPUTS.json').read_text())
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
specs=[
('Low169',I['Low169'],json.loads((Q/'Low169_REVIEW.json').read_text()),'311869ac769f21d098ed83d23ed8ed43d1a57537','16a3ee602e2011fc6826d4e9ddd9e8c71ce23c0e','f38d882b90aa75c368e07e5e3358466e70d72765'),
('FourteenThirteen',J,J['peer'],'418a8ccc63bc3fb3103c2e6abb9e546541118ffa','afe11abb1e5b62a9f8580e71747b9ed7fe34a3be','bbcc6ec9f2dc85ef68f73e85f3220a4626b1c20a'),
('M220',I['M220'],json.loads((Q/'M220_REVIEW.json').read_text()),'f5f2ab4cb524dcafc2a6325cc12671cad4b245fc','16a3ee602e2011fc6826d4e9ddd9e8c71ce23c0e','0ef0bbe542a022534d26669de423325a70dcdd93')]
targets=[]
for key,body,d,author,review,blob in specs:
 assert d['checks_failed']==0 and d['status']=='SOURCE_API_PASS_NATIVE_PENDING'
 source=body['source'];audit=body['audit'];ps=pin(source.encode());pa=pin(audit.encode())
 assert all(ps[k]==d['source'][k] and pa[k]==d['audit'][k] for k in ['bytes','sha256','git_blob'])
 for kind,text,meta in [('source',source,ps),('audit',audit,pa)]:
  f=P/(key+'.'+kind+'.lean');f.write_text(text);E['files'].append(meta|{'path':str(f)})
 endpoints=[]
 for ep in d['endpoints']:
  name=ep if isinstance(ep,str) else ep.get('fully_qualified_name',ep.get('name'))
  if '.' not in name:name=d['module']+'.'+name
  n=name.rsplit('.',1)[1];raw=re.search(r'^theorem '+re.escape(n)+r'([\s\S]*?)\s*:=',source,re.M).group(1).rstrip();assert raw==d['raw_public_types'][name],(key,'raw')
  args=d['argument_order'][name];assert 'example'+raw+' :=' in audit and name+' '+' '.join(args) in audit
  endpoints.append(dict(name=name,raw_type=raw,callers=args))
 targets.append(dict(module=d['module'],kind='NEW_FULL_ACTUAL_HISTORY_OR_EXACT_MEASURED_REPAIR',source=ps,audit=pa,endpoints=endpoints,source_commit=author,independent_source_review=review,review_blob=blob))
known={p['module'] for p in M['providers']};assert len(known)==len(M['providers'])==169
for t in targets:
 assert t['module'] not in known
 source=next(body['source'] for _,body,d,_,_,_ in specs if d['module']==t['module'])
 assert all(x in known or x in ['Lean','Init','Std'] for x in re.findall(r'^import (\S+)',source,re.M))
 known.add(t['module'])
M['targets']=targets;M.update(continuation='First low169 after one preventive restricted-open correction, first1413 after distinct55/0 review, and M220 after complete measured overlap qualification. Existing169 providers reused without proof repetition.',prior_accepted_targets_selected_again=0,source_status='SOURCE_API_REVIEWED_NATIVE_PENDING')
extra=P/'LOCAL_EXTRA_INPUTS.json';extra.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n');M['local_extra_inputs']=pin(extra.read_bytes())|{'path':str(extra)}
manifest=P/'MANIFEST.json';manifest.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
receipt=dict(providers=len(M['providers']),targets=[t['module'] for t in targets],endpoints=sum(len(t['endpoints']) for t in targets),callers=sum(len(e['callers']) for t in targets for e in t['endpoints']),manifest=pin(manifest.read_bytes()),extra=pin(extra.read_bytes()),accepted_proof_repetitions=0)
(P/'PREP_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
