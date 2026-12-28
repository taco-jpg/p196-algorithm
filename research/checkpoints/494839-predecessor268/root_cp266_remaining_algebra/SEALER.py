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

specs=[(266, 'phase17_remaining_algebra_first', 'root_cp266_remaining_algebra', '10b93307f1125f84505705a4fa3252061d60aa4d', 3, 296272, '25292ff0a6f6ac574cff50e1c8c24567596b2a503cc2cdee8865f5bb4470eca5'), (266, 'phase17_remaining_actual_first', 'root_cp266_remaining_actual', 'de455677599b3575b35e7091f4d507e24896b74a', 4, 398384, '47be21116688da3f082f7811cdd27ed320426dde6528512c60c2f1393ff98522'), (267, 'phase17_two_algebra_first', 'root_cp267_two_algebra', '94efc6101f723074b4a1dcc437ffa70439f8fb90', 3, 277864, 'd4115d40635acce9e95b3157e46281ed74272f95e6680f0f24a34f4c9f9354ab'), (267, 'phase17_two_actual_first', 'root_cp267_two_actual', '390d7af0b4c23430b0e834f8926ad72661c662c2', 2, 156504, 'c8acdfc98394d7703ea811a33cfa997f83e1624d2bedd25dd3fb41b8c4a6894a'), (267, 'phase17_zero_five_algebra_first', 'root_cp267_zero_five_algebra', 'b7d4e855acbe4341ff0d98325ad458e823a1044a', 5, 197000, 'e210b10005491954b6938aeef2f9758057d02c3c006a3579f59bceab0baa08f1'), (267, 'phase17_zero_five_actual_first', 'root_cp267_zero_five_actual', '86fbd910c1b2fd728e1d9b4a1cfeae28a5ed0755', 2, 167280, '27a06ef91b5f0ece839f6cb35b261ff06c6721e5ab53dc377dc15bd43a699281')]
for row in specs:
    print(json.dumps(seal(*row)),flush=True)
