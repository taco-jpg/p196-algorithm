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
    namespace=re.findall(r'^namespace (\S+)',source.decode(),re.M);assert len(namespace)==1
    selectors=[namespace[0]+'.'+x for x in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
    audits=[{'name':m.group(1),'axioms':[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]} for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",stdout.decode(),re.S)]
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
    p.copy('OBSERVER_HISTORY.json',ROOT/'runtime_pending/checkpoint262/ROOT_FOURTH11_CUSTODY_OBSERVER_HISTORY.json')
    p.copy('PRIOR_SEALER.py',ROOT/'runtime_pending/checkpoint262/seal_fourth11_originals_once.py')
    result=p.finish({'accepted_objects':1,'audits':expected_audits,'source':pin(source),'original_receipt':pin(receipt),'authentication':auth,'object_transport':transport,'raw_object':rp,'original_source_invocations':1,'accepted_source_replays':0})

    return result

history=json.loads((ROOT/'runtime_pending/checkpoint262/ROOT_FOURTH11_CUSTODY_OBSERVER_HISTORY.json').read_bytes())
for x in history['retained_completed_files']:assert pin(Path(x['path']).read_bytes())==x['pin']
results=[]
for args in [('fourth11_actual_first','root_cp262_fourth11_actual','d84a2e553ed928e8af234ea376c0d5e22522c10f',1,824136,'5cc4493ccdddea8d4f6cfef0dd83d8911e64e255616138e9821c286f0ad2b582'),('thirteen_moving_algebra_first','root_cp262_thirteen_moving_algebra','9a154ba1280afa038bce19fc1303dccd67d304fc',7,68744,'72aa0212415e4db76930c63dfa166c03515ab42a0db24ea11c2ab1f64e156212'),('thirteen_moving_actual_first','root_cp262_thirteen_moving_actual','9d9d4a7510e6081840da89b6e1c57098b2587820',3,624440,'bc0ccd7f3ec6f3a55b80b8c24f17eafe786c26d43d9857d8954ba5157897b9d7')]:
    results.append(seal(*args))
print(json.dumps({'retained_first_index':history['first_index'],'new_packets':results}))
