#!/usr/bin/env python3
"""Independent DATA-only review of the exact workflow-schema successor."""
import json,hashlib,stat,re,ast,sys
from pathlib import Path
W=Path('/home/agent/cap_eleventh_controls_0001');P=Path('/home/agent/audit_eight17_eleventh_schema_fix_0001/packet');B=Path('/home/agent/audit_eight17_eleventh_gate_0001/packet')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def pin(b):return dict(bytes=len(b),sha256=sha(b),git_blob_sha1=blob(b))
def parse(b):return json.loads(b)
def write(n,v):(W/n).write_text(json.dumps(v,indent=2)+'\n')
C=[]
def check(n,ok,detail=None):
    r=dict(check=n,passed=bool(ok))
    if detail is not None:r['detail']=detail
    C.append(r)
A=parse((W/'AUTHENTICATED_GIT.json').read_bytes());D=parse((W/'CHILD_AUTHENTICATED_GIT.json').read_bytes());base=parse((W/'BASELINE_V02_CHECK_RESULT.json').read_bytes())
check('prior review completed with only the concrete schema rejection',base['checks']==10036 and base['passed']==10035 and [x['check'] for x in base['failed']]==['CRITICAL workflow bootstrap schema'])
R={};F={};old={}
for p in sorted(P.rglob('*')):
    if p.is_dir():continue
    n=p.relative_to(P).as_posix()
    if 'TRANSFER_PRIVATE' in n:raise ValueError('excluded private transfer')
    check('ordinary current '+n,p.is_file() and not p.is_symlink())
    R[n]=p.read_bytes();F[n]=dict(path=n,**pin(R[n]),mode='100755' if p.stat().st_mode&0o111 else '100644',local_lstat_mode=stat.S_IMODE(p.lstat().st_mode))
for n in parse((W/'BASELINE_V02_BINDINGS.json').read_bytes())['files']:old[n['path']]=(B/n['path']).read_bytes()
def J(n):return parse(R[n])
G={r['path']:r for r in D['tree']['tree'] if r['type']=='blob'}
check('1192 actual complete body inventory',not D['tree']['truncated'] and len(G)==1192 and set(G)==set(R))
for n,r in G.items():check('whole body Git identity '+n,r['sha']==blob(R[n]) and r['size']==len(R[n]) and r['mode']==F[n]['mode'])
changed={n for n in old if n in R and R[n]!=old[n]};added=set(R)-set(old);removed=set(old)-set(R)
prefix=A['candidate']['root']+'/'
expected={r['path'][len(prefix):]:r for r in D['delta']}
check('exact7 modifications8 additions',len(changed)==7 and len(added)==8 and not removed and set(expected)==changed|added)
for n,r in expected.items():check('actual exact change '+n,r['sha']==blob(R[n]) and r['status']==('added' if n in added else 'modified'))
check('child and intermediate ancestry',D['candidate']['sha']=='32f5fc988cffc25ec19d48788748bb3cedd0299d' and D['candidate']['tree']=='cffa268d9434d5e50708b93d0b2c829df51b82d9' and D['candidate']['parents']==[D['intermediate']['sha']] and D['intermediate']['parents']==[A['commits']['actual_commit']['sha']])
check('intermediate map-only child exact',{r['path'][len(prefix):] for r in D['candidate']['files']}=={'SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json'} and all(r['status']=='modified' for r in D['candidate']['files']))
for r in D['fresh_complete_bodies']:check('fresh complete changed body '+r['path'],r['content'].encode()==R[r['path']] and r['git_blob_sha1']==blob(R[r['path']]))
cor=J('WORKFLOW_SCHEMA_CORRECTION.json')
for r in cor['preserved_originals']:check('retained rejected original '+r['original_path'],R[r['preserved_path']]==old[r['original_path']] and r['sha256']==sha(R[r['preserved_path']]) and r['git_blob_sha1']==blob(R[r['preserved_path']]))
delta=cor['exact_workflow_delta'];wf=R['WORKFLOW.yml'].decode();bw=old['WORKFLOW.yml'].decode()
check('single executable literal forward inverse',bw.count(delta['old'])==wf.count(delta['new'])==1 and bw.replace(delta['old'],delta['new'])==wf and wf.replace(delta['new'],delta['old'])==bw)
check('all other code/source/audits/inputs unchanged',all(R[n]==old[n] for n in old if n not in changed) and changed=={'BODY_BINDINGS.json','CONTROL_REVIEW_REQUIREMENTS.json','README.md','SOURCE_MANIFEST.json','WORKFLOW.yml','WORKFLOW_DELTA.json','gate_pins.json'})

def thash(es):
    b=b''
    for r in sorted(es,key=lambda x:(x['path']+('/' if x['type']=='tree' else '')).encode()):
        b+=('40000' if r['type']=='tree' else r['mode']).encode()+b' '+r['path'].encode()+b'\0'+bytes.fromhex(r['sha'])
    return hashlib.sha1(b'tree '+str(len(b)).encode()+b'\0'+b).hexdigest()
def trees(fs):
    ds={'':[]};hs={}
    for n,r in fs.items():
        ps=n.split('/')
        for i in range(1,len(ps)):ds.setdefault('/'.join(ps[:i]),[])
        ds['/'.join(ps[:-1])].append(dict(path=ps[-1],mode=r['mode'],type='blob',sha=r.get('sha',r.get('git_blob_sha1'))))
    for n in sorted(ds,key=lambda x:(-x.count('/'),-len(x))):
        hs[n]=thash(ds[n])
        if n:
            par,_,leaf=n.rpartition('/');ds[par].append(dict(path=leaf,mode='040000',type='tree',sha=hs[n]))
    return hs
H=trees(G)
check('whole corrected packet tree',H['']==D['tree']['sha']=='d0151662c2854d62d4bc028650cbfbe337ef441a')
for r in D['tree']['tree']:
    if r['type']=='tree':check('actual successor subtree '+r['path'],H[r['path']]==r['sha'])
chain=A['ancestors']['actual_commit'];value=H[''];folder='f86-eight17-eleventh-correlated-native-20261225'
for index,name in [(2,folder),(1,'checkpoints'),(0,'research')]:
    es=[dict(r) for r in chain[index]['tree']]
    for r in es:
        if r['path']==name:r['sha']=value
    value=thash(es)
check('whole Git successor no unrelated changes',value==D['candidate']['tree'])
pins=J('gate_pins.json');req=J('CONTROL_REVIEW_REQUIREMENTS.json');bp=parse(old['gate_pins.json']);br=parse(old['CONTROL_REVIEW_REQUIREMENTS.json'])
check('same disabled pins except file map',{k:v for k,v in pins.items() if k!='files'}=={k:v for k,v in bp.items() if k!='files'} and pins['enabled'] is False)
check('1191 pins1190 approvals',set(pins['files'])==set(R)-{'gate_pins.json'} and len(pins['files'])==1191 and req['approved_immutable_input_count']==1190 and req['packet_file_count']==1192)
for n,h in pins['files'].items():check('current pin '+n,h==sha(R[n]))
check('exact review descriptor',pins['control_review']==dict(file='INDEPENDENT_CONTROL_REVIEW.json',sha256=pins['files']['INDEPENDENT_CONTROL_REVIEW.json']))

keys=['approved_workflow_sha256','approved_immutable_input_count','packet_file_count']
check('requirements only dependent updates',{k:v for k,v in req.items() if k not in keys}=={k:v for k,v in br.items() if k not in keys} and req['approved_workflow_sha256']==sha(R['WORKFLOW.yml']))
for name in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json']:
    m=J(name);check(name+' exact inventory',{r['path'] for r in m['files']}==set(R)-set(m['excluded_recursive_and_mutable_metadata']) and m['file_count']==len(m['files']))
    for r in m['files']:
        n=r['path'];check(name+' exact five-field row '+n,set(r)=={'path','bytes','sha256','git_blob_sha1','mode'} and all(r[k]==F[n][k] for k in ['bytes','sha256','git_blob_sha1','mode']))
controller=R['run_gate.py'].decode();schema=re.search(r"pins\.get\('schema'\)!='([^']+)'",wf).group(1)
check('corrected bootstrap exact schema',schema==pins['schema']=='p196-r64-eight17-eleventh-native-v1' and "SCHEMA = 'p196-r64-eight17-eleventh-native-v1'" in controller)
check('strict f1 and source/native unchanged',R['run_gate.py']==old['run_gate.py'] and R['ACTUAL_NATIVE_CLAIM.json']==old['ACTUAL_NATIVE_CLAIM.json'] and pins['native_task_fence']==1)
for i,b in enumerate(re.findall(r"          python3 - <<'PY'\n(.*?)\n          PY",wf,re.S)):
    ast.parse('\n'.join(x[10:] if x.startswith('          ') else x for x in b.splitlines()));check('corrected inline syntax '+str(i),True)
d=J('WORKFLOW_DELTA.json');v=R['original42/WORKFLOW.yml'].decode();initial=v
for g in d['groups']:
    check('workflow11 before '+g['id'],v.count(g['old'])==g['count'] and sha(v.encode())==g['before_sha256'])
    v=v.replace(g['old'],g['new']);check('workflow11 after '+g['id'],sha(v.encode())==g['after_sha256'])
check('workflow11 full forward',len(d['groups'])==d['group_count']==11 and v==wf)
for g in reversed(d['groups']):
    check('workflow11 inverse count '+g['id'],v.count(g['new'])==g['count']);v=v.replace(g['new'],g['old'])
check('workflow11 complete inverse',v==initial)
failed=[r for r in C if not r['passed']]
summary=dict(schema=1,status='PASS' if not failed else 'BLOCKED',candidate=D['candidate'],checks=len(C),passed=len(C)-len(failed),failed=failed,baseline_valid_checks=10035,resolved_baseline_finding='Single bootstrap schema literal',actions=dict(controller=0,helper=0,Lean=0,checker=0,model=0,provider=0,ref=0))
write('SUCCESSOR_CHECK_RESULT.json',{**summary,'all_checks':C})
write('SUCCESSOR_BINDINGS.json',dict(schema=1,candidate=D['candidate'],files=list(F.values()),actual_tree=D['tree'],calculated_trees=H,delta=D['delta'],scope=req['approved_scope'],approved_code_sha256=req['approved_code_sha256'],approved_immutable_input_sha256={n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'},summary=summary))
print(json.dumps(summary,indent=2));sys.exit(0 if not failed else 1)
