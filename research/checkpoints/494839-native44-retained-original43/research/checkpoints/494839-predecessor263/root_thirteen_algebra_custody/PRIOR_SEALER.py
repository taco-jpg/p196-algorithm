from pathlib import Path
import gzip,hashlib,json,re
ROOT=Path('/workspace/scratch/494839441414')
helper=ROOT/'runtime_pending/checkpoint244/seal_root_fifth_return_once.py'
code=helper.read_text().split('\nresult=root_packet(',1)[0]
env={};exec(compile(code,str(helper),'exec'),env)
env['OUT']=ROOT/'runtime_pending/checkpoint262/local_custody'
Packet=env['Packet'];pin=env['pin'];encoded=env['encoded'];write=env['write'];ALLOW=env['ALLOW']

def seal(attempt,packet_name,expected_source,expected_audits,expected_bytes,expected_sha):
    base=ROOT/'root_pending/checkpoint262/native'/attempt
    receipt=(base/'RECEIPT.json').read_bytes();r=json.loads(receipt)
    source=(base/'SOURCE.lean.txt').read_bytes();stdout=(base/'STDOUT.txt').read_bytes();stderr=(base/'STDERR.txt').read_bytes()
    assert r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1
    assert pin(source)['git_blob']==r['source_git_blob']==expected_source
    assert pin(source)['bytes']==r['source_bytes'] and pin(source)['sha256']==r['source_sha256']
    assert pin(stdout)['sha256']==r['stdout_sha256'] and pin(stderr)['sha256']==r['stderr_sha256']
    assert r['timeout_seconds']==1200 and r['address_space_bytes']==6442450944
    assert pin(Path(r['lean']).read_bytes())['sha256']==r['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    namespace=re.findall(r'^namespace (\S+)',source.decode(),re.M);assert namespace==['W20ScalarT240.Terminal9FourElevenProfile']
    selectors=[namespace[0]+'.'+x for x in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
    audits=[]
    for line in stdout.decode().splitlines():
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
        if m:audits.append({'name':m[1],'axioms':[s.strip() for s in m[2].split(',') if s.strip()]})
    assert [x['name'] for x in audits]==selectors and len(audits)==r['axiom_prints']==expected_audits
    assert all(set(x['axioms'])<=ALLOW for x in audits)
    assert not re.search(r'(?i)(error:|sorryAx|native_decide|Lean\.ofReduceBool)',stdout.decode()+stderr.decode())
    raw=Path(r['object']).read_bytes();rp=pin(raw)
    assert rp['bytes']==r['object_bytes']==expected_bytes and rp['sha256']==r['object_sha256']==expected_sha
    gz=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(gz)==raw
    gzpath=ROOT/'runtime_pending/checkpoint262'/(attempt+'.olean.gz');gp=write(gzpath,gz)
    p=Packet(packet_name)
    files={n:p.copy(n,base/n) for n in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']}
    auth=p.add('COPY_AUTHENTICATION.json',encoded({'schema':'p196-root-fourth11-copy-authentication-v1','status':'PASS','source':pin(source),'receipt':pin(receipt),'stdout':pin(stdout),'stderr':pin(stderr),'printed_axioms':audits,'exact_selectors':selectors,'raw_object':rp,'raw_path':r['object'],'compressed':gp,'compressed_path':str(gzpath),'original_source_invocations':1,'custody_compiler_invocations':0,'accepted_replays':0,'original_endpoint_requests':0}))
    transport=p.transport('object',attempt,r['module'],pin(source),rp,gp,gzpath,{'original_receipt':pin(receipt),'copy_authentication':auth,'original_raw_verified':True})
    p.copy('SEALER.py',Path(__file__));p.copy('CUSTODY_HELPER.py',helper)
    result=p.finish({'accepted_objects':1,'audits':expected_audits,'source':pin(source),'original_receipt':pin(receipt),'authentication':auth,'object_transport':transport,'raw_object':rp,'original_source_invocations':1,'accepted_source_replays':0})

    return result

results=[]
for args in [('fourth11_algebra_first','root_cp262_fourth11_algebra','ba47f4847fbbc1d2a53004956702aba842ed5804',8,128096,'3d6914c105e0824da67b4e702e065c5f7c8a677db5a59dcc5af24f2dfcace8bb'),('fourth11_actual_first','root_cp262_fourth11_actual','d84a2e553ed928e8af234ea376c0d5e22522c10f',1,824136,'5cc4493ccdddea8d4f6cfef0dd83d8911e64e255616138e9821c286f0ad2b582')]:
    results.append(seal(*args))
print(json.dumps(results))
