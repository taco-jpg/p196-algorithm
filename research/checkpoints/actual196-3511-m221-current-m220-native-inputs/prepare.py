import hashlib,json,pathlib,re
P=pathlib.Path('/tmp/p196-root95-next-continuations-inputs')
M=json.loads(pathlib.Path('/tmp/p196-root95-final-three-inputs/MANIFEST.json').read_text())
E=json.loads(pathlib.Path(M['local_extra_inputs']['path']).read_text())
I=json.loads((P/'INPUTS.json').read_text())
def pin(b):
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
root=pathlib.Path('/tmp/p196-root95-3511-higher')
specs=[
 ('Higher3511',I['3511Peer'],(root/'ThreeFiveElevenHigherSelection.lean').read_text(),(root/'ImportedAudit.lean').read_text(),'323f39fefc6f5a0cfdee74b47fa4f282f97c7ae4','33c531476e14907577ea9dc6d256417b2fb63954','46d45644bb0466c1496c7c0d7dd55e7c90dda1e1'),
 ('M221',I['M221Peer'],I['M221Source'],I['M221Audit'],'f5f2ab4cb524dcafc2a6325cc12671cad4b245fc','18d7ed6e47fa943bacb872d282a455c72d410731','98fa22d8fa6edfb3eee4b5a3934d5875ecd0ae11')]
targets=[]
for key,d,source,audit,author,review,review_blob in specs:
    assert d['checks_failed']==0 and d['status']=='SOURCE_API_PASS_NATIVE_PENDING'
    ps,pa=pin(source.encode()),pin(audit.encode())
    assert all(ps[k]==d['source'][k] and pa[k]==d['audit'][k] for k in ['bytes','sha256','git_blob'])
    for kind,text,meta in [('source',source,ps),('audit',audit,pa)]:
        f=P/(key+'.'+kind+'.lean');f.write_text(text);E['files'].append(meta|{'path':str(f)})
    endpoints=[]
    for name in d['endpoints']:
        raw=re.search(r'^theorem '+re.escape(name.rsplit('.',1)[1])+r'([\s\S]*?)\s*:=',source,re.M).group(1).rstrip()
        assert raw==d['raw_public_types'][name]
        args=d['argument_order'][name]
        assert 'example'+raw+' :=' in audit and name+' '+' '.join(args) in audit
        endpoints.append(dict(name=name,raw_type=raw,callers=args))
    targets.append(dict(module=d['module'],kind='NEW_FULL_ACTUAL_HISTORY',source=ps,audit=pa,endpoints=endpoints,source_commit=author,independent_source_review=review,review_blob=review_blob))
m220=M['targets'][2]
assert m220['source']['git_blob']=='2f79f36909209f581a61723101390eea7c6f6979'
targets.append(m220)
known={x['module'] for x in M['providers']}
assert len(known)==len(M['providers'])==169
table={x['git_blob']:x for x in E['files']}
for target in targets:
    assert target['module'] not in known
    source=pathlib.Path(table[target['source']['git_blob']]['path']).read_text()
    assert all(x in known or x in ['Lean','Init','Std'] for x in re.findall(r'^import (\S+)',source,re.M))
    known.add(target['module'])
M['targets']=targets
M.update(continuation='First native whole3511Higher and M221; current fully qualified M220 still unrun after preceding1413 timeout. Accepted169 is excluded from target replay. All169 accepted providers restored unchanged.',source_status='SOURCE_API_REVIEWED_NATIVE_PENDING',prior_accepted_targets_selected_again=0)
extra=P/'LOCAL_EXTRA_INPUTS.json';extra.write_text(json.dumps(E,indent=2,ensure_ascii=False)+'\n')
M['local_extra_inputs']=pin(extra.read_bytes())|{'path':str(extra)}
manifest=P/'MANIFEST.json';manifest.write_text(json.dumps(M,indent=2,ensure_ascii=False)+'\n')
receipt=dict(providers=len(M['providers']),targets=[t['module'] for t in targets],endpoints=sum(len(t['endpoints']) for t in targets),callers=sum(len(ep['callers']) for t in targets for ep in t['endpoints']),manifest=pin(manifest.read_bytes()),extra=pin(extra.read_bytes()),accepted_proof_repetitions=0,previous_m220_status='NOT_RUN_AFTER_PRECEDING1413_TIMEOUT')
(P/'PREP_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
