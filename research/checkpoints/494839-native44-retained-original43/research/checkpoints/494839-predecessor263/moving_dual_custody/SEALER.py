from pathlib import Path
import gzip,hashlib,json,re
ROOT=Path('/workspace/scratch/494839441414')
helper=ROOT/'runtime_pending/checkpoint244/seal_root_fifth_return_once.py'
code=helper.read_text().split('\nresult=root_packet(',1)[0]
env={};exec(compile(code,str(helper),'exec'),env)
env['OUT']=ROOT/'runtime_pending/checkpoint262/local_custody'
Packet=env['Packet'];pin=env['pin'];encoded=env['encoded'];write=env['write'];ALLOW=env['ALLOW']

cap=Packet('verified_capacity_recovery')
for n in ['verify_redundant_cache_once.py','reclaim_verified_cache_once.py','CACHE_RECLAMATION_VERIFIED_PLAN.json','CACHE_RECLAMATION_RECEIPT.json','CACHE_RECLAMATION_CONSUMED.json']:
    cap.copy(n,ROOT/'runtime_pending/checkpoint260'/n)
assert pin((ROOT/'runtime_pending/checkpoint260/CACHE_RECLAMATION_VERIFIED_PLAN.json').read_bytes())['git_blob']=='fc82318eb4308d8f94eb9c8d2c8443539ce8e432'
assert pin((ROOT/'runtime_pending/checkpoint260/CACHE_RECLAMATION_RECEIPT.json').read_bytes())['git_blob']=='f67d34589d2ce244a2d6f785ec6fa057aaca5ecf'
cap.copy('CUSTODY_HELPER.py',helper)
capacity=cap.finish({'scope':'Previously completed removal of exactly167 verified duplicate base64 carriers and one verified expanded tar cache. Retained archive carriers, official installation, canonical objects and every source/native original remain intact.','deleted_entries':168,'reclaimed_allocated_bytes':316821504,'new_cleanup_invocations':0,'accepted_source_replays':0,'verification_plan':'fc82318eb4308d8f94eb9c8d2c8443539ce8e432','completion_receipt':'f67d34589d2ce244a2d6f785ec6fa057aaca5ecf'})

base=ROOT/'root_pending/checkpoint262/native/moving_dual_first'
receipt=(base/'RECEIPT.json').read_bytes();r=json.loads(receipt)
source=(base/'SOURCE.lean.txt').read_bytes();stdout=(base/'STDOUT.txt').read_bytes();stderr=(base/'STDERR.txt').read_bytes()
assert r['status']=='PASS' and r['exit_code']==0 and r['original_invocations']==1
assert pin(source)['git_blob']==r['source_git_blob']=='fcb6b9c920b45743bea0b3894d4288acc1af2697'
assert pin(source)['bytes']==r['source_bytes'] and pin(source)['sha256']==r['source_sha256']
assert pin(stdout)['sha256']==r['stdout_sha256'] and pin(stderr)['sha256']==r['stderr_sha256']
assert r['timeout_seconds']==1200 and r['address_space_bytes']==6442450944
assert pin(Path(r['lean']).read_bytes())['sha256']==r['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
namespace=re.findall(r'^namespace (\S+)',source.decode(),re.M);assert namespace==['W20ScalarT240.MovingColumnDualTrap']
selectors=[namespace[0]+'.'+x for x in re.findall(r'^#print axioms (\S+)',source.decode(),re.M)]
audits=[]
for line in stdout.decode().splitlines():
    m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if m:audits.append({'name':m[1],'axioms':[s.strip() for s in m[2].split(',') if s.strip()]})
assert [x['name'] for x in audits]==selectors and len(audits)==r['axiom_prints']==3
assert all(set(x['axioms'])<=ALLOW for x in audits)
assert not re.search(r'(?i)(error:|sorryAx|native_decide|Lean\.ofReduceBool)',stdout.decode()+stderr.decode())
raw=Path(r['object']).read_bytes();rp=pin(raw)
assert rp['bytes']==r['object_bytes']==555928 and rp['sha256']==r['object_sha256']=='fcc322462d22e72e241cae6a676de1a396cf13b32208e97dacc4c4dd61aa8707'
gz=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(gz)==raw
gzpath=ROOT/'runtime_pending/checkpoint262/moving_dual_original.olean.gz';gp=write(gzpath,gz)
p=Packet('root_cp262_moving_dual_original')
files={n:p.copy(n,base/n) for n in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']}
auth=p.add('COPY_AUTHENTICATION.json',encoded({'schema':'p196-root-moving-dual-copy-authentication-v1','status':'PASS','source':pin(source),'receipt':pin(receipt),'stdout':pin(stdout),'stderr':pin(stderr),'printed_axioms':audits,'exact_selectors':selectors,'raw_object':rp,'raw_path':r['object'],'compressed':gp,'compressed_path':str(gzpath),'original_source_invocations':1,'custody_compiler_invocations':0,'accepted_replays':0,'original_endpoint_requests':0}))
transport=p.transport('object','moving_dual_first',r['module'],pin(source),rp,gp,gzpath,{'original_receipt':pin(receipt),'copy_authentication':auth,'original_raw_verified':True})
p.copy('SEALER.py',Path(__file__));p.copy('CUSTODY_HELPER.py',helper)
moving=p.finish({'accepted_objects':1,'audits':3,'source':pin(source),'original_receipt':pin(receipt),'authentication':auth,'object_transport':transport,'raw_object':rp,'original_source_invocations':1,'accepted_source_replays':0})
print(json.dumps({'capacity':capacity,'moving_dual':moving}))
