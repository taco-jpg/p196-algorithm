from pathlib import Path
import gzip,hashlib,json,re
ROOT=Path('/workspace/scratch/494839441414')
helper=ROOT/'runtime_pending/checkpoint244/seal_root_fifth_return_once.py'
code=helper.read_text().split('\nresult=root_packet(',1)[0]
env={};exec(compile(code,str(helper),'exec'),env)
env['OUT']=ROOT/'runtime_pending/checkpoint267/local_custody'
Packet=env['Packet'];pin=env['pin'];encoded=env['encoded'];write=env['write'];ALLOW=env['ALLOW']

def seal(cp,attempt,packet_name,expected_source,expected_audits,expected_bytes,expected_sha):
    base=ROOT/('root_pending/checkpoint'+str(cp)+'/native')/attempt
    receipt=(base/'RECEIPT.json').read_bytes();r=json.loads(receipt)
    source=(base/'SOURCE.lean.txt').read_bytes();stdout=(base/'STDOUT.txt').read_bytes();stderr=(base/'STDERR.txt').read_bytes()
    assert r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1
    assert pin(source)['git_blob']==r['source_git_blob']==expected_source
    assert pin(source)['bytes']==r['source_bytes'] and pin(source)['sha256']==r['source_sha256']
    assert pin(stdout)['sha256']==r['stdout_sha256'] and pin(stderr)['sha256']==r['stderr_sha256']
    assert r['timeout_seconds']==1200 and r['address_space_bytes']==6442450944
    assert pin(Path(r['lean']).read_bytes())['sha256']==r['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    namespace=re.findall(r'^namespace (\S+)',source.decode(),re.M);assert len(namespace)==1
    selectors=[namespace[0]+'.'+x for x in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
    audits=[{'name':m.group(1),'axioms':[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]} for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",stdout.decode(),re.S)]
    assert [x['name'] for x in audits]==selectors and len(audits)==expected_audits
    literal_count=len(re.findall(r"depends on axioms:",stdout.decode()))
    assert r['axiom_prints']==literal_count
    assert all(set(x['axioms'])<=ALLOW for x in audits)
    assert not re.search(r'(?i)(error:|sorryAx|native_decide|Lean\.ofReduceBool)',stdout.decode()+stderr.decode())
    raw=Path(r['object']).read_bytes();rp=pin(raw)
    assert rp['bytes']==r['object_bytes']==expected_bytes and rp['sha256']==r['object_sha256']==expected_sha
    gz=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(gz)==raw
    gzpath=ROOT/'runtime_pending/checkpoint267'/(attempt+'.olean.gz');gp=write(gzpath,gz)
    p=Packet(packet_name)
    files={n:p.copy(n,base/n) for n in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']}
    auth=p.add('COPY_AUTHENTICATION.json',encoded({'schema':'p196-root-single-source-copy-authentication-v1','status':'PASS','source':pin(source),'receipt':pin(receipt),'stdout':pin(stdout),'stderr':pin(stderr),'printed_axioms':audits,'exact_selectors':selectors,'original_driver_axiom_prints':r['axiom_prints'],'complete_observed_axiom_prints':len(audits),'driver_count_qualification':'Original narrow depends-on-axioms count preserved; complete parser also recognizes empty-axiom declarations.','raw_object':rp,'raw_path':r['object'],'compressed':gp,'compressed_path':str(gzpath),'original_source_invocations':1,'custody_compiler_invocations':0,'accepted_replays':0,'original_endpoint_requests':0}))
    transport=p.transport('object',attempt,r['module'],pin(source),rp,gp,gzpath,{'original_receipt':pin(receipt),'copy_authentication':auth,'original_raw_verified':True})
    p.copy('SEALER.py',Path(__file__));p.copy('CUSTODY_HELPER.py',helper)
    result=p.finish({'accepted_objects':1,'audits':expected_audits,'source':pin(source),'original_receipt':pin(receipt),'authentication':auth,'object_transport':transport,'raw_object':rp,'original_source_invocations':1,'accepted_source_replays':0})

    return result

specs=[(267, 'phase25_pair_algebra_first', 'root_cp267_phase25_pair_algebra', 'bb1df6f74c08aa2160f7eebe39aeb5112abde6c7', 1, 103584, 'dcf24115e62b40497dd682c256d940fa8a03bfcb201744e64a41370f3320aeda'), (267, 'phase25_pair_actual_first', 'root_cp267_phase25_pair_actual', '2f3d8ad78ba55fffa1f1c55ccd4779aece68121d', 3, 360584, '3b2d5ff18582ffc78d89ea9e54dbcd7fec82ccd743869cc7b6e0f079ef5ec9bf'), (267, 'phase21_global_actual_first', 'root_cp267_phase21_global_actual', 'c11cff492ea9574d92483ce7300a6e157bb913e0', 3, 187136, 'a817f2b14442d69c100501cd555ddcf7eaabd085081cc88c645052a2be6a7ecd'), (267, 'phase21_triple_algebra_first', 'root_cp267_phase21_triple_algebra', 'c57f5767a76cd06e4c8b9b7337bf634e102bea85', 1, 195512, '162c7e2771783fab73439002e80a1c8c328913f912272f364ff7ee37cdf2722e'), (267, 'phase21_triple_actual_first', 'root_cp267_phase21_triple_actual', '11e3c7f134ef8b045121ea6009caec57131fdf3c', 3, 237928, 'd70870c2c026d4d933db1c5a0d09266336b5cb0cff1eadc6aa4578497e5961fe')]
for row in specs:
    print(json.dumps(seal(*row)),flush=True)
