from pathlib import Path
import json,hashlib,re,os
ROOT=Path('/workspace/scratch/494839441414')
BASE=ROOT/'runtime_pending/actual_continuation/third_cover_repair'
ATT=BASE/'local_96062a_attempt01'
E=ATT/'source_0'
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
cfg=read(BASE/'CONFIG.json');imp=read(BASE/'IMPORTS.json');g=read(ATT/'RESULT.json');r=read(E/'RESULT.json')
source=(E/'SOURCE.lean.txt').read_bytes();out=(E/'STDOUT.txt').read_bytes();err=(E/'STDERR.txt').read_bytes()
ck('exact source',pin(source)==cfg['sources'][0]['pin']==r['source'] and r['source']['git_blob']=='96062a511b4f1924936d5847080232aca8cb9efb')
ck('single original entered',r['compiler_invocations']==g['compiler_invocations']==1)
ck('global source receipt exact',g['results'][0]==dict(r,result_pin=pin((E/'RESULT.json').read_bytes())))
ck('config exact',g['config']==pin((BASE/'CONFIG.json').read_bytes()))
ck('original hydration exact',g['hydration']==pin((BASE/'IMPORTS.json').read_bytes()))
ck('batch pre-invocation latch',g['batch_consumed']==pin((ATT/'BATCH_CONSUMED.json').read_bytes()) and read(ATT/'BATCH_CONSUMED.json')['status']=='CONSUMED_BEFORE_FIRST_COMPILER_INVOCATION')
ck('source pre-invocation latch',r['consumed']==pin((E/'CONSUMED.json').read_bytes()) and read(E/'CONSUMED.json')['status']=='CONSUMED_BEFORE_COMPILER_INVOCATION')
ck('process pass',r['status']=='PASS' and r['returncode']==0 and r['termination'] is None and r['launch_error'] is None and r['adoptable_object'])
ck('one pass no failure',g['pass_count']==1 and g['failure_count']==g['blocked_count']==0)
ck('exact bounded limits',r['limits']==cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1})
tool=read(ROOT/'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json')
ck('official compiler',g['executable']==tool['executable']==pin(Path(r['command'][0]).read_bytes()))
ck('full stdout',r['stdout']==pin(out))
ck('empty stderr',r['stderr']==pin(err) and not err)
audits=[{'declaration':m.group(1),'axioms':[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]} for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out.decode(),re.S)]
ck('all3 exact audit selectors',[a['declaration'] for a in audits]==cfg['sources'][0]['prints'] and len(audits)==3)
ck('original audit records exact',audits==r['printed_axioms'])
ck('standard axioms only',all(set(a['axioms'])<={'propext','Classical.choice','Quot.sound'} for a in audits))
ck('28 unique accepted imports',len(imp['installed'])==len({a['module'] for a in imp['installed']})==28)
for row in imp['installed']:
    p=Path(row['path']);q=ATT/'objects'/Path(*row['module'].split('.')).with_suffix('.olean')
    ck('unchanged read-only original '+row['module'],pin(p.read_bytes())==row['object']==pin(q.read_bytes()) and p.stat().st_mode&0o222==q.stat().st_mode&0o222==0)
raw=Path(r['object_path']).read_bytes()
ck('new raw full identity',pin(raw)==r['object'])
ck('gzip exact',pin(Path(r['compressed_path']).read_bytes())==r['compressed'])
ck('zero replay and original requests',r['old_source_replays']==r['original_endpoint_requests']==g['old_source_replays']==g['original_endpoint_requests']==0)
prior=ROOT/'runtime_pending/actual_continuation/third_cover/local_54c453_attempt01/source_0/RESULT.json'
ck('prior failed original retained',pin(prior.read_bytes())['git_blob']=='dd39089ce90975eb855959b271528b7f9acff313' and read(prior)['status']=='FAILURE' and not read(prior)['adoptable_object'])
target=ROOT/'runtime_cache/accepted_imports'/Path(*r['module'].split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True)
assert not target.exists(),'reconcile existing accepted object before another write'
with target.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
os.chmod(target,0o444)
ck('accepted copy read-only full identity',pin(target.read_bytes())==r['object'] and target.stat().st_mode&0o222==0)
auth={'schema':'p196-third-cover-repair-original-authentication-v1','status':'ONE_ACTUAL_SOURCE_CHANGED_PROOF_ORIGINAL_PASS_AUTHENTICATED','scope':cfg['scope'],'source':r['source'],'source_result':pin((E/'RESULT.json').read_bytes()),'global_result':pin((ATT/'RESULT.json').read_bytes()),'stdout':r['stdout'],'stderr':r['stderr'],'process':{k:r[k] for k in ['elapsed_seconds','returncode','termination','launch_error','limits','command','cwd','lean_path','compiler_invocations']},'object':r['object'],'compressed':r['compressed'],'accepted_object_path':str(target),'printed_axioms':audits,'prior_failed_original':pin(prior.read_bytes()),'source_repair_handoff':cfg['authorization'],'checks':checks,'pass_checks':len(checks),'fail_checks':0,'accepted_source_compiles':0,'original_endpoint_requests':0,'canonical_acceptance':False,'ledger_adoption':False}
b=(json.dumps(auth,indent=2)+'\n').encode();p=BASE/'AUTHENTICATION.json'
with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
assert p.read_bytes()==b
row={'module':r['module'],'source':r['source'],'object':r['object'],'path':str(target),'read_only':True,'process':pin((E/'RESULT.json').read_bytes()),'authentication':pin(b),'stdout':r['stdout'],'compressed':r['compressed'],'compressed_path':r['compressed_path'],'qualification':'LOCAL_OFFICIAL_SOURCE_PROCESS_AXIOMS_PASS_RAW_VERIFIED_RESTORE_ONLY','history':{'failed_source':read(prior)['source'],'failed_result':pin(prior.read_bytes()),'scope':cfg['scope']}}
rb=(json.dumps(row,indent=2)+'\n').encode();p=BASE/'ACCEPTED_ORIGINAL.json'
with p.open('xb') as f:f.write(rb);f.flush();os.fsync(f.fileno())
assert p.read_bytes()==rb
print(json.dumps({'authentication':pin(b),'accepted_row':pin(rb),'checks':len(checks),'raw':r['object'],'readonly_object':str(target)}))
