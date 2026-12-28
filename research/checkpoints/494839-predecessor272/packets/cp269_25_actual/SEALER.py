from pathlib import Path
import gzip,hashlib,json,re
ROOT=Path('/workspace/scratch/494839441414')
helper=ROOT/'runtime_pending/checkpoint244/seal_root_fifth_return_once.py'
code=helper.read_text().split('\nresult=root_packet(',1)[0]
env={};exec(compile(code,str(helper),'exec'),env)
env['OUT']=ROOT/'runtime_pending/checkpoint269/local_custody'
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
    gzpath=ROOT/'runtime_pending/checkpoint269'/(attempt+'.olean.gz');gp=write(gzpath,gz)
    p=Packet(packet_name)
    files={n:p.copy(n,base/n) for n in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']}
    auth=p.add('COPY_AUTHENTICATION.json',encoded({'schema':'p196-root-single-source-copy-authentication-v1','status':'PASS','source':pin(source),'receipt':pin(receipt),'stdout':pin(stdout),'stderr':pin(stderr),'printed_axioms':audits,'exact_selectors':selectors,'original_driver_axiom_prints':r['axiom_prints'],'complete_observed_axiom_prints':len(audits),'driver_count_qualification':'Original narrow depends-on-axioms count preserved; complete parser also recognizes empty-axiom declarations.','raw_object':rp,'raw_path':r['object'],'compressed':gp,'compressed_path':str(gzpath),'original_source_invocations':1,'custody_compiler_invocations':0,'accepted_replays':0,'original_endpoint_requests':0}))
    transport=p.transport('object',attempt,r['module'],pin(source),rp,gp,gzpath,{'original_receipt':pin(receipt),'copy_authentication':auth,'original_raw_verified':True})
    rejected_prior=None
    if expected_source=='81f17dd73b10e094c7742fb84f17c2e3ad1b1e8b':
        prior=base.parent/'phase15_low_closed_first'
        rb=(prior/'RECEIPT.json').read_bytes();rr=json.loads(rb)
        sb=(prior/'SOURCE.lean.txt').read_bytes();ob=(prior/'STDOUT.txt').read_bytes();eb=(prior/'STDERR.txt').read_bytes()
        assert rr['status']=='FAIL_OR_TIMEOUT' and rr['exit_code']==1 and rr['original_invocations']==1
        assert pin(sb)['git_blob']==rr['source_git_blob']=='ad89cb96e3751ccf9272e8267ac7997b85a7be6b'
        assert pin(sb)['sha256']==rr['source_sha256'] and pin(sb)['bytes']==rr['source_bytes']
        assert pin(ob)['sha256']==rr['stdout_sha256'] and pin(eb)['sha256']==rr['stderr_sha256']
        assert rr['object_bytes'] is None and rr['object_sha256'] is None and b'sorryAx' in ob
        assert rr['timeout_seconds']==1200 and rr['address_space_bytes']==6442450944
        for f in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']:p.copy('rejected_prior/'+f,prior/f)
        rejected_prior=p.add('rejected_prior/QUALIFICATION.json',encoded({'status':'REJECTED_ORIGINAL_RETAINED','source':pin(sb),'receipt':pin(rb),'stdout':pin(ob),'stderr':pin(eb),'exit_code':1,'elapsed_seconds':rr['elapsed_seconds'],'object_from_original':None,'original_source_invocations':1,'custody_compiler_invocations':0,'qualification':'The original physical object path was later occupied by the separately accepted repaired source. No current object bytes are attributed to this failed original.'}))
    p.copy('SEALER.py',Path(__file__));p.copy('CUSTODY_HELPER.py',helper)
    result=p.finish({'accepted_objects':1,'audits':expected_audits,'source':pin(source),'original_receipt':pin(receipt),'authentication':auth,'object_transport':transport,'raw_object':rp,'original_source_invocations':1,'accepted_source_replays':0,'rejected_prior':rejected_prior})

    return result

specs=[(269, 'five_row_controls_first', 'root_cp269_five_row_controls', 'f2f79b32e1998586f5346711e302ea73e27a9ada', 2, 539824, 'dcd05d76f97424db6ed8e73bf0c6dd67038859dffdb408fb1430439eb4fb34f8'), (269, 'phase15_low_closed_repair_first', 'root_cp269_phase15_low_closed_repair', '81f17dd73b10e094c7742fb84f17c2e3ad1b1e8b', 5, 583112, 'eb4a28b1cc566bacafaa50e2435c2ba81cd92b8955afe96d9b6d70798ba03381'), (269, 'phase15_triple_actual_first', 'root_cp269_phase15_triple_actual', '62143fbc352dcea93881233c60b8578314dded47', 4, 723880, '61f12a5f1802feef171d7419eb501329c80e926f74dd6c71b1f54f392c7e683b'), (269, 'phase15_triple_algebra_first', 'root_cp269_phase15_triple_algebra', '7417a6b8da914bfc7223642d0c20362a0802689a', 3, 307392, 'b09349516bd4db78b9519f22e86533a97188f207866b18602fff696a5d04d962'), (269, 'phase25_triple_actual_first', 'root_cp269_phase25_triple_actual', '2c80d237c5497f10db2f387914acd8b9d1c7dac0', 3, 434432, 'e85235da3cc7be62b07309f5855c1c7e1e3657b7b75f96d76b8ffe35336502cc'), (269, 'phase25_triple_algebra_first', 'root_cp269_phase25_triple_algebra', 'a4fbf8957717cf7137dec20516bf7100c63d0fe4', 3, 373200, 'cc839f94696bee9a26411ac9df57b68c6230eb4d2b1ac0d3d80ceafe7f769e36'), (269, 'phase33_pair_actual_first', 'root_cp269_phase33_pair_actual', '936457475a0c1455c4308b821d84a752472e71aa', 4, 383072, 'db33c9ffc1b59cb352782362cd6a3a4d695d916a314b367813b6d27f03ceedd1'), (269, 'phase33_pair_algebra_first', 'root_cp269_phase33_pair_algebra', 'a315632efdb0f9ac79119202ff7eea7f8f771b65', 2, 183288, 'aa7cd50791b7fb6c30114f6d9dcb4376c8c95efe48bbbd4905c339a8d0e31059')]
for row in specs:
    print(json.dumps(seal(*row)),flush=True)
