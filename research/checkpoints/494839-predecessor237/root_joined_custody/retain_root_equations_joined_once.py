from pathlib import Path
import gzip, hashlib, json, re, os
ROOT=Path('/workspace/scratch/494839441414')
BASE=ROOT/'root_pending/checkpoint237/native'
OUT=ROOT/'runtime_pending/checkpoint237/root_equations_joined_custody'
NAMES=['one_cut_fifth_eq_2c1c99','three_joined_e9506','one_cut_fifth_eq_7f495']
ALLOW={'propext','Classical.choice','Quot.sound'}
EXPECTED={'one_cut_fifth_eq_2c1c99': ('2c1c99950461d2ec75ff23d1c05c2c86df63490f', 801840, '4d4ca1b4be8c64a54e4df29a80a2eefff8b29af4cf6a0c2fad5814d2b8e11308', 1), 'three_joined_e9506': ('e9506d6053e4548a02f495c964dce84c1e4d756f', 62728, '9b29d6e4bf28274afcce8128b3a196dc9ba271764e625113b09a4d81a94fd1d7', 1), 'one_cut_fifth_eq_7f495': ('7f495094e38e15b99ae2fdc7a0c95225d2cf130d', None, None, 0)}
def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def write(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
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
receipt={'schema':'p196-root-checkpoint237-equations-joined-copy-only-custody-v1','status':'EXACT_TWO_ACCEPTED_AND_ONE_TIMEOUT_ORIGINAL_RETAINED','objects':rows,'checks':checks,'compiler_invocations':0,'original_endpoint_requests':0,'accepted_count':2,'failed_count':1,'accepted_audit_count':sum(len(r['printed_axioms']) for r in rows if r['adoptable_object'])}
check('two-accepted',sum(x['adoptable_object'] for x in rows)==2)
check('two-clean-audits',receipt['accepted_audit_count']==2)
check('timeout-no-object',rows[2]['exit_code'] is None and rows[2]['elapsed_seconds']>=1200 and not rows[2]['printed_axioms'] and not rows[2]['adoptable_object'])
receipt['pass_checks']=len(checks)
b=(json.dumps(receipt,indent=2)+'\n').encode();p=write(OUT/'LOCAL_CUSTODY.json',b)
print(json.dumps({'receipt':p,'accepted':2,'failed':1,'audits':2,'checks':len(checks),'object_sizes':[{k:r[k] for k in ['attempt','raw_object','compressed']} for r in rows if r['adoptable_object']]}))
