from pathlib import Path
import json,hashlib
R=Path('/workspace/scratch/0650993c5835');D=R/'.root-epsilon-native';p=D/'incoming-older-zero-fifth-actual-v1'
def ident(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def named(q):return {'path':str(q),'identity':ident(q.read_bytes())}
r=json.loads((p/'RESULT.json').read_text());m=json.loads((D/'IncomingOlderZeroActual521Plan.json').read_text())
assert r['status']=='FAILED_OR_INTERRUPTED' and [x['stage'] for x in r['stages']]==['compile','official-replay']
assert r['stages'][0]['returncode']==0 and r['stages'][1]['returncode']==-9 and r['stages'][1]['timeout']
for k in ['source','audit','object']:assert ident(Path(r[k]['path']).read_bytes())==r[k]['identity']
Path(r['object']['path']).chmod(0o444)
providers=[]
for x in m['accepted_new_modules']:
 q=Path(x['receipt_path']);assert json.loads(q.read_text())['status']=='PASS';providers.append({**x,'receipt_identity':ident(q.read_bytes())})
audit=[str(Path(m['lean_root'])/'bin/lean'),'--trust=0','-j1','-DElab.async=false','-DwarningAsError=true',r['audit']['path']]
s={'schema':'p196.unchanged-replay-audit-resume-plan.v1','module':r['module'],'attempt':'incoming-older-zero-fifth-replay-audit-v2','publication_base':'8cd7fb085bda73c4e2d6d546640119c37c56e0a1','original_result':named(p/'RESULT.json'),'original_plan':named(D/'IncomingOlderZeroActual521Plan.json'),'original_written_plan':named(p/'PLAN.json'),'source':r['source'],'object':r['object'],'original_audit':r['audit'],'audit':r['audit'],'exact_original_replay_command':r['stages'][1]['command'],'exact_replay_command':r['stages'][1]['command'],'exact_audit_command':audit,'exact_cwd':str(p/'src'),'original_lib':str(p/'lib'),'accepted_provider_receipts':providers,'limits':{'cpu_seconds':180,'wall_seconds':210,'address_space_bytes':8589934592},'failure_guard':{'returncode':-9,'timeout':True},'namespace_patch':{'kind':'NONE_IDENTICAL_AUDIT'},'baseline_driver':named(D/'run_new_module_v2.py'),'completed_stage_repeats':0,'source_compile_invocations':0,'new_replay_stages':1,'new_audit_stages':1,'automatic_retry':False,'rationale':'Continue only original failed official replay and previously unrun full audit on unchanged original object; source compile success remains untouched.'}
q=D/'OlderZeroReplayResume522Plan.json';q.write_text(json.dumps(s,indent=2)+'\n');print(json.dumps({'plan':named(q),'object':r['object']['identity'],'providers':len(providers)}))
