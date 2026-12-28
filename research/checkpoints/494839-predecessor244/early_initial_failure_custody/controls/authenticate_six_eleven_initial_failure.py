from pathlib import Path
import hashlib, json, os, re
ROOT=Path('/workspace/scratch/494839441414')
BASE=ROOT/'runtime_pending/actual_continuation/six_eleven_fifth_pair'
ATT=BASE/'local_ba9ecf_af503_attempt01'
E=ATT/'source_0'
ALLOWED={'propext','Classical.choice','Quot.sound'}
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
cfg=read(BASE/'CONFIG.json');imp=read(BASE/'IMPORTS.json');g=read(ATT/'RESULT.json');r=read(E/'RESULT.json')
batch=read(ATT/'BATCH_CONSUMED.json');intent=read(E/'CONSUMED.json')
source=(E/'SOURCE.lean.txt').read_bytes();out=(E/'STDOUT.txt').read_bytes();err=(E/'STDERR.txt').read_bytes()
ck('exact failed source',pin(source)==cfg['sources'][0]['pin']==r['source'] and r['source']['git_blob']=='ba9ecf6ddda58420d02d14d3a584a25bddec61c5')
ck('complete global record',g['results'][0]==dict(r,result_pin=pin((E/'RESULT.json').read_bytes())))
ck('one original entered',r['compiler_invocations']==g['compiler_invocations']==1)
ck('config bound',g['config']==pin((BASE/'CONFIG.json').read_bytes()))
ck('imports bound',g['hydration']==pin((BASE/'IMPORTS.json').read_bytes()))
ck('batch consumed first',g['batch_consumed']==pin((ATT/'BATCH_CONSUMED.json').read_bytes()) and batch['status']=='CONSUMED_BEFORE_FIRST_COMPILER_INVOCATION')
ck('source consumed first',r['consumed']==pin((E/'CONSUMED.json').read_bytes()) and intent['status']=='CONSUMED_BEFORE_COMPILER_INVOCATION' and intent['batch']==g['batch_consumed'])
ck('process failure observed',r['status']=='FAILURE' and r['returncode']==1 and r['termination'] is None and r['launch_error'] is None and not r['adoptable_object'])
ck('global failure and blocked counts',g['status']=='MIXED_OR_FAILURE' and (g['pass_count'],g['failure_count'],g['blocked_count'])==(0,1,1))
ck('limits unchanged',r['limits']==cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1})
tool=read(ROOT/'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json')
ck('official compiler identity',g['executable']==tool['executable']==pin(Path(r['command'][0]).read_bytes())==intent['executable'])
ck('official toolchain record',g['toolchain']==pin((ROOT/'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json').read_bytes()))
ck('source command and working directory',r['command']==intent['command'] and r['cwd']==intent['cwd'] and r['command'][1]=='-j1')
ck('full stdout',r['stdout']==pin(out) and r['stdout']['git_blob']=='016413d1a13ce55a23c3842cd899264f025bf1d2')
ck('full empty stderr',r['stderr']==pin(err) and not err)
audits=[{'declaration':m.group(1),'axioms':[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]} for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out.decode(),re.S)]
ck('all ten exact audit selectors',[a['declaration'] for a in audits]==cfg['sources'][0]['prints'] and len(audits)==10 and r['print_names_exact'])
ck('original audit records exact',audits==r['printed_axioms'])
rejected=[a for a in audits if not set(a['axioms'])<=ALLOWED]
ck('two sorryAx audits rejected',[a['declaration'] for a in rejected]==['W20ScalarT240.Terminal0SixElevenFifth.step3_9137','W20ScalarT240.Terminal0SixElevenFifth.fourteen_pair_cuts'] and all('sorryAx' in a['axioms'] for a in rejected) and not r['standard_axioms_only'])
ck('both diagnostic locations retained',':53:45: error: unsolved goals' in out.decode() and ':109:6: error: omega could not prove the goal:' in out.decode())
ck('no failed object accepted',r['object'] is None and r['object_path'] is None and not (ATT/'objects/P196/W20ScalarT240/Terminal0SixElevenFifthAlgebra.olean').exists())
blocked=g['results'][1]
ck('actual unchanged and uninvoked',blocked['source']==cfg['sources'][1]['pin'] and blocked['source']['git_blob']=='af503abace3e5a15770bfea2957b48055e139605' and blocked['status']=='BLOCKED_NOT_INVOKED' and blocked['compiler_invocations']==0 and not (ATT/'source_1').exists())
ck('thirty unique accepted imports',len(imp['installed'])==len({x['module'] for x in imp['installed']})==30)
for row in imp['installed']:
 p=Path(row['path']);q=ATT/'objects'/Path(*row['module'].split('.')).with_suffix('.olean')
 ck('unchanged read-only original '+row['module'],pin(p.read_bytes())==row['object']==pin(q.read_bytes()) and p.stat().st_mode&0o222==q.stat().st_mode&0o222==0)
ck('zero accepted replay or original requests',r['old_source_replays']==r['original_endpoint_requests']==g['old_source_replays']==g['original_endpoint_requests']==0)
auth={'schema':'p196-six-eleven-fifth-initial-failure-authentication-v1','status':'ONE_FAILED_ORIGINAL_AUTHENTICATED_ACTUAL_NOT_INVOKED','scope':cfg['scope'],'source':r['source'],'blocked_source':blocked['source'],'source_result':pin((E/'RESULT.json').read_bytes()),'global_result':pin((ATT/'RESULT.json').read_bytes()),'stdout':r['stdout'],'stderr':r['stderr'],'process':{k:r[k] for k in ['elapsed_seconds','returncode','termination','launch_error','limits','command','cwd','lean_path','compiler_invocations']},'printed_axioms':audits,'rejected_audits':rejected,'accepted_object':None,'source_handoff':cfg['authorization'],'checks':checks,'pass_checks':len(checks),'fail_checks':0,'accepted_source_compiles':0,'original_endpoint_requests':0,'canonical_acceptance':False,'ledger_adoption':False}
b=(json.dumps(auth,indent=2)+'\n').encode();p=BASE/'INITIAL_FAILURE_AUTHENTICATION.json'
with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
assert p.read_bytes()==b
print(json.dumps({'authentication':pin(b),'checks':len(checks),'original_invocations':1,'blocked_invocations':0,'accepted_objects':0}))
