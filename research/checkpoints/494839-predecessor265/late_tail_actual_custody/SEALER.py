from pathlib import Path
import gzip,hashlib,json,re
ROOT=Path('/workspace/scratch/494839441414')
helper=ROOT/'runtime_pending/checkpoint244/seal_root_fifth_return_once.py'
code=helper.read_text().split('\nresult=root_packet(',1)[0]
env={};exec(compile(code,str(helper),'exec'),env)
env['OUT']=ROOT/'runtime_pending/checkpoint265/local_custody'
Packet=env['Packet'];pin=env['pin'];encoded=env['encoded'];write=env['write'];ALLOW=env['ALLOW']

def seal(attempt,packet_name,expected_source,expected_audits,expected_bytes,expected_sha):
    base=ROOT/'root_pending/checkpoint265/native'/attempt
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
    gzpath=ROOT/'runtime_pending/checkpoint265'/(attempt+'.olean.gz');gp=write(gzpath,gz)
    p=Packet(packet_name)
    files={n:p.copy(n,base/n) for n in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']}
    auth=p.add('COPY_AUTHENTICATION.json',encoded({'schema':'p196-root-single-source-copy-authentication-v1','status':'PASS','source':pin(source),'receipt':pin(receipt),'stdout':pin(stdout),'stderr':pin(stderr),'printed_axioms':audits,'exact_selectors':selectors,'raw_object':rp,'raw_path':r['object'],'compressed':gp,'compressed_path':str(gzpath),'original_source_invocations':1,'custody_compiler_invocations':0,'accepted_replays':0,'original_endpoint_requests':0}))
    transport=p.transport('object',attempt,r['module'],pin(source),rp,gp,gzpath,{'original_receipt':pin(receipt),'copy_authentication':auth,'original_raw_verified':True})
    histories=[]
    for old_attempt,old_source in [('fourth10_late_actual_first','4b0b3638f9dbb39bb39da7c4f7eeddfb4935f01e'),('fourth10_late_actual_cut_repair','1dbd90cb0eb4ad8b594c57968936f5c877562f70')]:
        oldbase=ROOT/'root_pending/checkpoint265/native'/old_attempt
        oldr=json.loads((oldbase/'RECEIPT.json').read_bytes())
        olds=(oldbase/'SOURCE.lean.txt').read_bytes();oldo=(oldbase/'STDOUT.txt').read_bytes();olde=(oldbase/'STDERR.txt').read_bytes()
        assert oldr['status']=='FAIL_OR_TIMEOUT' and oldr['exit_code']==1 and oldr['original_invocations']==1
        assert pin(olds)['git_blob']==oldr['source_git_blob']==old_source and pin(olds)['sha256']==oldr['source_sha256'] and len(olds)==oldr['source_bytes']
        assert pin(oldo)['sha256']==oldr['stdout_sha256'] and pin(olde)['sha256']==oldr['stderr_sha256']
        assert oldr['object_sha256'] is None and oldr['object_bytes'] is None
        files={n:p.copy('history/'+old_attempt+'/'+n,oldbase/n) for n in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']}
        histories.append({'attempt':old_attempt,'source':pin(olds),'files':files,'accepted':False,'original_source_invocations':1,'object':None})
    history=p.add('SOURCE_HISTORY.json',encoded({'schema':'p196-changed-source-original-history-v1','rejected_originals':histories,'current_source':pin(source),'current_original_receipt':pin(receipt),'total_original_source_invocations':3,'accepted_original_source_invocations':1,'accepted_replays':0}))
    p.copy('SEALER.py',Path(__file__));p.copy('CUSTODY_HELPER.py',helper)
    result=p.finish({'accepted_objects':1,'audits':expected_audits,'source':pin(source),'original_receipt':pin(receipt),'authentication':auth,'object_transport':transport,'raw_object':rp,'original_source_invocations':1,'total_original_source_invocations':3,'source_history':history,'accepted_source_replays':0})

    return result

result=seal('fourth10_late_actual_redundant_rfl_repair','root_cp265_fourth10_late_actual','11adf0e53e289e60845acf34518fae397138c1a1',2,765792,'1ed370f912fe5e6f662a244717a83129d44b71c63952ba33d7f34afb172457c5')
print(json.dumps(result))
