from pathlib import Path
import gzip, hashlib, json, re
ROOT=Path('/workspace/scratch/494839441414')
helper=ROOT/'runtime_pending/checkpoint244/seal_root_fifth_return_once.py'
env={}
exec(compile(helper.read_text().split('\nresult=root_packet(',1)[0],str(helper),'exec'),env)
OUT=ROOT/'runtime_pending/checkpoint263/local_custody';env['OUT']=OUT
Packet=env['Packet'];pin=env['pin'];encoded=env['encoded'];write=env['write'];ALLOW=env['ALLOW']
base=ROOT/'root_pending/checkpoint263/native'
controller_bytes=(base/'FOURTH10_CONTROLLER.json').read_bytes();controller=json.loads(controller_bytes)
assert pin(controller_bytes)=={'git_blob':'eac3361fa252afe4f07569ca6158b8ecd5217384','bytes':50886,'sha256':'b80b260cbb10ebb108c7c8479eb20815718052e039253ac919347f0bd254fbd8'}
assert controller['status']=='PASS_ALL_ORIGINALS' and len(controller['jobs'])==len(controller['completed'])==24
assert [x['job'] for x in controller['completed']]==controller['jobs']
assert len({x['module'] for x in controller['jobs']})==24
records=[]
for item in controller['completed']:
    job=item['job'];attempt=base/job['run_name']
    files={n:(attempt/n).read_bytes() for n in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']}
    r=json.loads(files['RECEIPT.json']);source=files['SOURCE.lean.txt'].decode();stdout=files['STDOUT.txt'].decode();stderr=files['STDERR.txt'].decode()
    assert r==item['receipt'] and r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1
    sp=pin(files['SOURCE.lean.txt'])
    assert sp['git_blob']==job['git_blob']==r['source_git_blob'] and sp['sha256']==job['sha256']==r['source_sha256'] and sp['bytes']==r['source_bytes']
    assert r['module']==job['module'] and pin(files['STDOUT.txt'])['sha256']==r['stdout_sha256'] and pin(files['STDERR.txt'])['sha256']==r['stderr_sha256']
    assert r['timeout_seconds']==1200 and r['address_space_bytes']==6442450944
    assert pin(Path(r['lean']).read_bytes())['sha256']==r['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
    assert r['official_runtime_receipt']=='d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba'
    ns=re.findall(r'^namespace (\S+)',source,re.M);assert len(ns)==1
    selectors=[n if n.startswith(ns[0]+'.') else ns[0]+'.'+n for n in re.findall(r'^#print axioms (\S+)',source,re.M)]
    audits=[{'declaration':m.group(1),'axioms':[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]} for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",stdout,re.S)]
    assert [x['declaration'] for x in audits]==selectors and all(set(x['axioms'])<=ALLOW for x in audits)
    assert not re.search(r'(?i)(error:|sorryAx|native_decide|Lean\.ofReduceBool)',stdout+stderr)
    if job['run_name']=='fourth10_definitions_first':
        assert len(audits)==2 and r['axiom_prints']==0 and all(not x['axioms'] for x in audits)
    else:assert len(audits)==r['axiom_prints']
    raw_path=Path(r['object']);raw=raw_path.read_bytes();rp=pin(raw)
    assert rp['bytes']==r['object_bytes'] and rp['sha256']==r['object_sha256']
    records.append({'attempt':job['run_name'],'module':r['module'],'source':sp,'receipt':pin(files['RECEIPT.json']),'files':files,'printed_axioms':audits,'driver_axiom_count':r['axiom_prints'],'raw_object':rp,'raw_path':str(raw_path),'raw_mode':raw_path.stat().st_mode&0o777,'raw':raw,'elapsed_seconds':r['elapsed_seconds']})
assert sum(len(x['printed_axioms']) for x in records)==26
failure=base/'fourth10_algebra_first';ff={n:(failure/n).read_bytes() for n in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']};fr=json.loads(ff['RECEIPT.json'])
assert fr['source_git_blob']=='a4830fbfd3d4d0834d03859038b187fa9f29fb98'==pin(ff['SOURCE.lean.txt'])['git_blob']
assert fr['source_sha256']==pin(ff['SOURCE.lean.txt'])['sha256'] and fr['source_bytes']==len(ff['SOURCE.lean.txt'])
assert fr['status']=='FAIL_OR_TIMEOUT' and fr['original_invocations']==1 and fr['exit_code']==-9
assert fr['object_sha256'] is None and fr['object_bytes'] is None and fr['axiom_prints']==0
assert ff['STDOUT.txt']==ff['STDERR.txt']==b'' and pin(b'')['sha256']==fr['stdout_sha256']==fr['stderr_sha256']
assert fr['timeout_seconds']==1200 and fr['address_space_bytes']==6442450944 and fr['elapsed_seconds']<1200
packet=Packet('root_cp263_twenty_four_originals')
packet.add('FOURTH10_CONTROLLER.json',controller_bytes)
packet.copy('SEALER.py',Path(__file__));packet.copy('CUSTODY_HELPER.py',helper)
outcomes=[]
for row in records:
    attempt=row['attempt'];file_pins={n:packet.add('originals/'+attempt+'/'+n,b) for n,b in row['files'].items()}
    raw=row['raw'];gz=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(gz)==raw
    gzpath=ROOT/'runtime_pending/checkpoint263/compressed'/ (attempt+'.olean.gz');gp=write(gzpath,gz)
    rawpath=Path(row['raw_path']);assert pin(rawpath.read_bytes())==row['raw_object'] and rawpath.stat().st_mode&0o777==row['raw_mode']
    auth={k:v for k,v in row.items() if k not in ['files','raw']}
    auth.update({'schema':'p196-root-cp263-original-copy-authentication-v1','status':'PASS','original_files':file_pins,'compressed':gp,'compressed_path':str(gzpath),'original_source_invocations':1,'custody_compiler_invocations':0,'accepted_replays':0,'original_endpoint_requests':0})
    ap=packet.add('originals/'+attempt+'/COPY_AUTHENTICATION.json',encoded(auth))
    tp=packet.transport('objects/'+attempt,attempt,row['module'],row['source'],row['raw_object'],gp,gzpath,{'original_receipt':row['receipt'],'copy_authentication':ap,'original_raw_verified':True})
    outcomes.append({'attempt':attempt,'module':row['module'],'source':row['source'],'receipt':row['receipt'],'copy_authentication':ap,'object_transport':tp,'raw_object':row['raw_object'],'printed_axioms':row['printed_axioms'],'elapsed_seconds':row['elapsed_seconds']})
failed={n:packet.add('failed_original/'+n,b) for n,b in ff.items()}
history={'schema':'p196-cp263-failed-monolith-history-v1','source':pin(ff['SOURCE.lean.txt']),'receipt':pin(ff['RECEIPT.json']),'files':failed,'status':'REJECTED_ORIGINAL_EXIT_MINUS9_EMPTY_OUTPUT_NO_OBJECT','elapsed_seconds':fr['elapsed_seconds'],'exit_code':-9,'cause':'UNCONFIRMED','declaration_attribution':None,'object_adopted':False,'original_source_invocations':1,'accepted_source_replays':0,'qualification':'The current object at the physical module path belongs to the separately accepted dispatcher source015593; it is not an output of this failed original.'}
hp=packet.add('FAILED_ORIGINAL_HISTORY.json',encoded(history))
summary=packet.finish({'accepted_objects':24,'accepted_audits':26,'driver_reported_audits':sum(x['driver_axiom_count'] for x in records),'empty_axiom_count_clarification':'Definitions has two exact empty-axiom print lines; the original driver reported zero. Full stdout and exact source selectors determine the accepted count.','controller':pin(controller_bytes),'outcomes':outcomes,'failed_originals':1,'failed_history':hp,'original_source_invocations':25,'accepted_source_replays':0,'canonical_objects_mutated':0})
print(json.dumps(summary))

