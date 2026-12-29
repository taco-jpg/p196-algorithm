import pathlib,json,hashlib,os,time
r=pathlib.Path('/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115/attempt3-correct-unused-labels')
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
p=json.loads((r/'PLAN.json').read_text());v=json.loads((r/'ROOT_REVIEW.json').read_text());fam=json.loads((r/'FAMILY_HISTORY.json').read_text())
assert all(v['checks'].values());assert p['claim']==v['claim'];assert int(time.time()*1000)+305000<p['claim']['expiresAt']
for n,k in [('PLAN.json','plan'),('INPUT.json','input'),('RUN.py','runner'),('GUARD.py','guard'),('FAMILY_HISTORY.json','family')]:assert sha(r/n)==v[k]['sha256']
assert not (r/'RESULT.json').exists() and not (r/'NATIVE_ATTEMPT_STARTED.json').exists()
old=(r/'ACTIVATION.json').read_bytes();assert json.loads(old)['enabled'] is False
with (r/'ACTIVATION_DISABLED.json').open('xb') as f:f.write(old);f.flush();os.fsync(f.fileno())
a={'enabled':True,'reviewer':370,'operator':387,'review_receipt':'58162ab99f347f7c9528e075b25d9c5d2c01038b','claim':p['claim'],'family_active_seconds':float(fam['prior_active_seconds_decimal']),'additional_active_seconds':p['bounds']['cumulative_active_seconds'],'replay_cap_seconds':120,'plan_sha256':sha(r/'PLAN.json'),'input_sha256':sha(r/'INPUT.json'),'runner_sha256':sha(r/'RUN.py'),'guard_sha256':sha(r/'GUARD.py'),'family_history_sha256':sha(r/'FAMILY_HISTORY.json'),'only_exact_target':p['module'],'no_provider_execution':True,'new_allowance_seconds':0}
with (r/'ACTIVATION.json').open('w') as f:json.dump(a,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
b=(r/'ACTIVATION.json').read_bytes();print(json.dumps({'raw':b.decode(),'pin':{'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()},'native_calls':0}))
