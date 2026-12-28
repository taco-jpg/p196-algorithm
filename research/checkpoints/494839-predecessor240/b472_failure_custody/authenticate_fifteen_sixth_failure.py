from pathlib import Path
import json,hashlib,os
ROOT=Path('/workspace/scratch/494839441414')
BASE=ROOT/'runtime_pending/actual_continuation/fifteen_sixth_core'
ATT=BASE/'local_b4720a_attempt01'
E=ATT/'source_0'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
checks=[]
def ck(n,v):
    checks.append({'check':n,'pass':bool(v)})
    assert v,n
cfg=read(BASE/'CONFIG.json');imp=read(BASE/'IMPORTS.json');g=read(ATT/'RESULT.json');r=read(E/'RESULT.json')
ck('exact unchanged first source',pin((E/'SOURCE.lean.txt').read_bytes())==cfg['sources'][0]['pin']==r['source'] and r['source']['git_blob']=='b4720a14eedfb13d6ba38c8f556e1574af4a64bf')
ck('one original',r['compiler_invocations']==g['compiler_invocations']==1)
ck('global source record',g['results'][0]==dict(r,result_pin=pin((E/'RESULT.json').read_bytes())))
ck('config pin',g['config']==pin((BASE/'CONFIG.json').read_bytes()))
ck('imports pin',g['hydration']==pin((BASE/'IMPORTS.json').read_bytes()))
ck('batch latch',g['batch_consumed']==pin((ATT/'BATCH_CONSUMED.json').read_bytes()) and read(ATT/'BATCH_CONSUMED.json')['status']=='CONSUMED_BEFORE_FIRST_COMPILER_INVOCATION')
ck('source latch',r['consumed']==pin((E/'CONSUMED.json').read_bytes()) and read(E/'CONSUMED.json')['status']=='CONSUMED_BEFORE_COMPILER_INVOCATION')
ck('wall-limit result',r['status']=='FAILURE' and r['returncode']==-9 and r['termination']=='WALL_LIMIT' and r['launch_error'] is None)
ck('zero accepted outcomes',g['pass_count']==0 and g['failure_count']==1 and g['blocked_count']==0)
ck('unchanged limits',r['limits']==cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1})
tool=read(ROOT/'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json')
ck('official executable',g['executable']==tool['executable']==pin(Path(r['command'][0]).read_bytes()))
for name in ['STDOUT.txt','STDERR.txt']:
    b=(E/name).read_bytes();ck('empty '+name,not b and r[name.split('.')[0].lower()]==pin(b))
ck('no audits or accepted object',r['printed_axioms']==[] and r['object'] is None and r['object_path'] is None and not r['adoptable_object'])
target=ATT/'objects'/Path(*r['module'].split('.')).with_suffix('.olean')
ck('subject object absent',not target.exists())
ck('seven unique originals',len(imp['installed'])==len({x['module'] for x in imp['installed']})==7)
for row in imp['installed']:
    p=Path(row['path']);q=ATT/'objects'/Path(*row['module'].split('.')).with_suffix('.olean')
    ck('unchanged original '+row['module'],pin(p.read_bytes())==row['object']==pin(q.read_bytes()) and p.stat().st_mode&0o222==q.stat().st_mode&0o222==0)
ck('no replay or original requests',r['old_source_replays']==r['original_endpoint_requests']==g['old_source_replays']==g['original_endpoint_requests']==0)
v={'schema':'p196-fifteen-sixth-core-original-failure-authentication-v1','status':'ONE_ORIGINAL_WALL_LIMIT_RETAINED_NO_OBJECT_ADOPTION','scope':cfg['scope'],'source':r['source'],'source_result':pin((E/'RESULT.json').read_bytes()),'global_result':pin((ATT/'RESULT.json').read_bytes()),'stdout':r['stdout'],'stderr':r['stderr'],'process':{k:r[k] for k in ['elapsed_seconds','returncode','termination','launch_error','limits','command','cwd','lean_path','compiler_invocations']},'printed_axioms':[],'accepted_objects':[],'declaration_attribution':None,'checks':checks,'pass_checks':len(checks),'fail_checks':0,'accepted_source_compiles':0,'original_endpoint_requests':0,'unchanged_retry_authorized':False,'observer_history':{'read_only_key_error':'A summary read requested absent compressed key on the failed record; original complete RESULT was then read unchanged.','effect':'NO_SOURCE_RESULT_OR_PROCESS_MUTATION'}}
b=(json.dumps(v,indent=2)+'\n').encode();p=BASE/'AUTHENTICATION.json'
with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
assert p.read_bytes()==b
print(json.dumps({'authentication':pin(b),'checks':len(checks),'source_result':v['source_result'],'status':v['status']}))
