import base64, gzip, hashlib, json, pathlib, re, shutil
B = pathlib.Path(__file__).resolve().parent
P = B / 'packet'
assert not P.exists()
P.mkdir()
def fp_bytes(d):
    return {'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'mode':'100644'}
def fp(p): return fp_bytes(pathlib.Path(p).read_bytes())
def save(n,x):
    p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
report=json.loads((B/'LEAN_VERIFICATION.json').read_text())
assert report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
assert len(report['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] for x in report['stages'])
assert fp(B/'ForwardNextScalarIsolated.olean')==report['object']
target=pathlib.Path('/workspace/scratch/cap-middle-scalar-r98-gate-0001/packet/targets/forward')
original=(target/'Source.lean.txt').read_text();audit=(target/'FullTypeAudit.lean.txt').read_text()
assert fp_bytes(original.encode())['sha256']=='867f148d966fafc7b6ff994626fea1710eb9412b999c77640d3ec0ca1691209d'
assert fp_bytes(audit.encode())['sha256']=='796f364c02d4d918949b940887131d237ef345b91a8e5b8e9a8263d1860b8b6e'
old=(B/'ORIGINAL_DECLARATION.lean.txt').read_text().rstrip();new=(B/'REPAIRED_DECLARATION.lean.txt').read_text().rstrip();full=(B/'FULL_SOURCE_REPAIRED.lean.txt').read_text()
assert original.count(old)==1 and full==original.replace(old,new,1)
assert full.replace(new,old,1)==original and old.split(':= by',1)[0]==new.split(':= by',1)[0]
pat=re.compile(r'(?m)^(?:private )?(?:theorem|def) (\w+)')
def declarations(s):
    ms=list(pat.finditer(s));return [(m.group(1),s[m.start():ms[i+1].start() if i+1<len(ms) else len(s)]) for i,m in enumerate(ms)]
ds0=declarations(original);ds1=declarations(full);assert len(ds0)==len(ds1)==16
rows=[]
for i,((name,a),(name2,z)) in enumerate(zip(ds0,ds1),1):
    assert name==name2 and a.split(':=',1)[0]==z.split(':=',1)[0]
    if i!=15:assert a==z
    else:assert name=='eleven_twelve_next_scalar'
    rows.append({'index':i,'name':name,'header_unchanged':True,'whole_declaration_unchanged':i!=15})
public_at=original.index('theorem actual196_');public_at_new=full.index('theorem actual196_')
assert original[public_at:]==full[public_at_new:]
assert not re.search(r'\b(sorry|admit|axiom)\b',full)
for path in sorted(B.rglob('*')):
    if not path.is_file() or P in path.parents or path.suffix=='.olean' or path.name=='PACKET_MANIFEST.json':continue
    target=P/path.relative_to(B);target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,target)
(P/'FULL_SOURCE_ORIGINAL.lean.txt').write_text(original)
(P/'FULL_AUDIT_UNCHANGED.lean.txt').write_text(audit)
(P/'FULL_PUBLIC_SUFFIX_UNCHANGED.lean.txt').write_text(original[public_at:])
failed=[]
for i in range(1,6):
    d=B/f'history/scalar_attempt{i}';r=json.loads((d/'LEAN_VERIFICATION.json').read_text());assert r['status']=='FAILED' and len(r['stages'])==1
    st=r['stages'][0];assert st['returncode']!=0 and fp(d/'compile.log')==st['log_binding']
    failed.append({'attempt':i,'seconds':st['seconds'],'returncode':st['returncode'],'timed_out':st['timed_out'],'log':st['log_binding'],'source':r['source'],'history':str(d.relative_to(B)),'object_admitted':False})
payload=(B/'ForwardNextScalarIsolated.olean').read_bytes();packed=gzip.compress(payload,mtime=0);parts=[]
for i in range(0,len(packed),300000):
    n=f'object_segments/part-{i//300000:04d}.txt';d=packed[i:i+300000];s=base64.b64encode(d).decode()+'\n'
    (P/n).parent.mkdir(exist_ok=True);(P/n).write_text(s);parts.append({'path':n,'decoded':fp_bytes(d),'text':fp_bytes(s.encode())})
assert gzip.decompress(b''.join(base64.b64decode((P/r['path']).read_text(),validate=False) for r in parts))==payload
save('OBJECT_ENCODING.json',{'schema':1,'codec':'gzip-mtime0-base64-segments','object':fp_bytes(payload),'compressed':fp_bytes(packed),'parts':parts})
scope={'schema':1,'status':'ISOLATED_THREE_PASS_FULL_SOURCE_BODY_ONLY_REPAIR','original_source_commit':'33a40f0d6e29e30468052e870c3408e3ef05fc3d','original_source':fp_bytes(original.encode()),'repaired_full_source':fp_bytes(full.encode()),'unchanged_full_audit':fp_bytes(audit.encode()),'isolated_source':report['source'],'isolated_audit':report['audit'],'isolated_object':report['object'],'declarations':rows,'headers_unchanged':16,'other_whole_declarations_unchanged':15,'whole_public_suffix_unchanged':True,'public_original17_binders14_premises5_implications_retained':True,'private_scalar_arguments':19,'failed_attempts':failed,'prelaunch_guard_failures_native_calls':0,'selected_actual_stages':report['stages'],'selected_axioms':report['axioms'],'source_preserving_diagnostic_failure':'dd43308dac7aef9e3337f769fbd1e77e5b3aabe6','old_full_failure':'675229d6fe75b4111448a39bc7d57750a8a0af97','full_repaired_consumer_compiled':False,'independent_source_review_pending':True,'limits_increased':False,'accepted_pool_change':0,'old_provider_attempts_reopened':0,'P196':'UNDECIDED'}
save('REPAIR_SCOPE.json',scope)
manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.rglob('*')) if p.is_file()};(B/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'files':len(manifest),'bytes':sum(v['bytes'] for v in manifest.values()),'object':report['object'],'stages_seconds':[x['seconds'] for x in report['stages']],'scope':'private15 only; full consumer pending'}))
