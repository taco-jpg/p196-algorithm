from pathlib import Path
import gzip, hashlib, json, re, os
ROOT=Path('/workspace/scratch/494839441414')
BASE=ROOT/'root_pending/checkpoint238/native'
OUT=ROOT/'runtime_pending/checkpoint238/root_eight_profiles_custody'
NAMES=['eight_four_incoming_b80a62','eight_four_outgoing_54e2f0','eight_four_joined_474fa7','eight_fifth_50a375','eight_four_outgoing_70288c','eight_fifth_5cd57c']
ALLOW={'propext','Classical.choice','Quot.sound'}
EXPECTED={
'eight_four_incoming_b80a62':('b80a627c3772c47409f1b404d56b84939d22b7e7',622080,'ff8f5c3a9a2f036b3fa4390cc0242d787708c4327b133edf87b61d68f3887d73',2),
'eight_four_outgoing_54e2f0':('54e2f0e2164d9cb941c709d154de1ccd5e371624',778576,'38a99502ace8be483087fb223ecd1181cb4c27eef59e75bdae63420c257be118',4),
'eight_four_joined_474fa7':('474fa7eab0d32cfb3ae6f80f796b914890a1c34d',64888,'53136e00a87e4abd68249180265ae1b6d03f2de099cf7af10426408d216dad40',1),
'eight_fifth_50a375':('50a3759c71b4fe22bfe3a2c59dc6a9db8becfb50',739504,'e6fb9b3155eca2f328b427374fcf48b686732188b54966ca5b74442ddf42ba04',2),
'eight_four_outgoing_70288c':('70288c542308d36a0610948de51c3ed1bea860c1',None,None,4),
'eight_fifth_5cd57c':('5cd57c5f51845278ec7d04c396ce18f89b02f60d',None,None,0)}

def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def write(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():
        assert p.read_bytes()==b,str(p)+' retained bytes changed'
    else:
        with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
    return pin(b)
assert not (OUT/'LOCAL_CUSTODY.json').exists(),'custody already retained'
rows=[];checks=[]
def check(name,value):
    checks.append({'check':name,'pass':bool(value)})
    assert value,name
for name in NAMES:
    d=BASE/name
    data={n:(d/n).read_bytes() for n in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']}
    r=json.loads(data['RECEIPT.json']);source=data['SOURCE.lean.txt'].decode();out=data['STDOUT.txt'].decode()
    check(name+':source-git',pin(data['SOURCE.lean.txt'])['git_blob']==r['source_git_blob'])
    check(name+':source-sha',pin(data['SOURCE.lean.txt'])['sha256']==r['source_sha256'])
    check(name+':source-bytes',len(data['SOURCE.lean.txt'])==r['source_bytes'])
    check(name+':stdout',pin(data['STDOUT.txt'])['sha256']==r['stdout_sha256'])
    check(name+':stderr',pin(data['STDERR.txt'])['sha256']==r['stderr_sha256'])
    check(name+':runtime',r['official_runtime_receipt']=='d1e8b150e4cf3bdb5ca39f7c4f0e07c1025d2aba' and r['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    check(name+':one-original',r['original_invocations']==1)
    check(name+':Root supplied exact source/object/audit binding',(r['source_git_blob'],r['object_bytes'],r['object_sha256'],r['axiom_prints'])==EXPECTED[name])
    check(name+':limits',r['timeout_seconds']==1200 and r['address_space_bytes']==6442450944)
    ns=re.search(r'^namespace (\S+)',source,re.M).group(1)
    expected=[x if '.' in x else ns+'.'+x for x in re.findall(r'^#print axioms (\S+)',source,re.M)]
    audits=[{'declaration':m.group(1),'axioms':[x.strip() for x in m.group(2).split(',') if x.strip()]} for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out,re.S)]
    row={'attempt':name,'module':r['module'],'source':pin(data['SOURCE.lean.txt']),'receipt':pin(data['RECEIPT.json']),'status':r['status'],'exit_code':r['exit_code'],'elapsed_seconds':r['elapsed_seconds'],'expected_prints':expected,'printed_axioms':audits,'files':{}}
    for n,b in data.items():row['files'][n]=write(OUT/name/n,b)
    if r['status']=='PASS':
        check(name+':exit-zero',r['exit_code']==0)
        check(name+':exact-audits',[x['declaration'] for x in audits]==expected and len(audits)==r['axiom_prints'])
        check(name+':axiom-policy',all(set(x['axioms'])<=ALLOW for x in audits))
        b=Path(r['object']).read_bytes();p=pin(b)
        check(name+':object-bytes',p['bytes']==r['object_bytes'])
        check(name+':object-sha',p['sha256']==r['object_sha256'])
        gz=gzip.compress(b,mtime=0);gp=OUT/name/'OBJECT.olean.gz'
        row.update({'raw_object':p,'raw_path':r['object'],'compressed':write(gp,gz),'compressed_path':str(gp),'adoptable_object':True})
    else:
        check(name+':failed-no-object',r['object_sha256'] is None and r['object_bytes'] is None)
        row.update({'adoptable_object':False,'failure_qualification':'RETAINED_UNSUCCESSFUL_ORIGINAL_NO_OBJECT_ADOPTION','signal_cause':'UNCONFIRMED' if r['exit_code']==-9 else None})
    rows.append(row)
receipt={'schema':'p196-root-checkpoint238-eight-profiles-copy-only-custody-v1','status':'EXACT_FOUR_ACCEPTED_AND_TWO_FAILED_ORIGINALS_RETAINED','objects':rows,'checks':checks,'compiler_invocations':0,'original_endpoint_requests':0,'accepted_count':4,'failed_count':2,'accepted_audit_count':sum(len(r['printed_axioms']) for r in rows if r['adoptable_object'])}
check('four-accepted',sum(x['adoptable_object'] for x in rows)==4)
check('nine-clean-audits',receipt['accepted_audit_count']==9)
check('original-outgoing-tactic-failure',rows[4]['exit_code']==1 and not rows[4]['adoptable_object'] and sum('sorryAx' in x['axioms'] for x in rows[4]['printed_axioms'])==2 and ':56:3: error: unknown tactic' in (BASE/NAMES[4]/'STDOUT.txt').read_text() and (BASE/NAMES[4]/'SOURCE.lean.txt').read_text().splitlines()[55].strip().startswith('by_contra'))
check('original-fifth-oom',rows[5]['exit_code']==1 and not rows[5]['printed_axioms'] and not rows[5]['adoptable_object'] and 'memory' in (BASE/NAMES[5]/'STDERR.txt').read_text().lower())
receipt['pass_checks']=len(checks)
b=(json.dumps(receipt,indent=2)+'\n').encode();p=write(OUT/'LOCAL_CUSTODY.json',b)
print(json.dumps({'receipt':p,'accepted':4,'failed':2,'audits':9,'checks':len(checks),'object_sizes':[{k:r[k] for k in ['attempt','raw_object','compressed']} for r in rows if r['adoptable_object']]}))
