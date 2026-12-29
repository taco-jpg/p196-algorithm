import pathlib,json,hashlib,time,os
r=pathlib.Path('/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
p=json.loads((r/'PLAN.json').read_text());rv=json.loads((r/'ROOT_REVIEW.json').read_text())
assert all(rv['checks'].values()) and p['claim']==rv['claim']
assert int(time.time()*1000)+305000<p['claim']['expiresAt']
for n,k in [('PLAN.json','plan'),('INPUT.json','input'),('RUN.py','runner'),('GUARD.py','guard')]:assert sha(r/n)==rv[k]['sha256']
assert not (r/'RESULT.json').exists() and not (r/'NATIVE_ATTEMPT_STARTED.json').exists()
old=(r/'ACTIVATION.json').read_bytes();assert json.loads(old)['enabled'] is False
a={'enabled':True,'reviewer':370,'operator':387,'review_receipt':'564292c3cce6988d189b055e2fda7d6b8a32c718','claim':p['claim'],'family_active_seconds':0,'additional_active_seconds':300,'replay_cap_seconds':120,'plan_sha256':sha(r/'PLAN.json'),'input_sha256':sha(r/'INPUT.json'),'runner_sha256':sha(r/'RUN.py'),'guard_sha256':sha(r/'GUARD.py'),'only_exact_target':p['module'],'no_provider_execution':True}
with (r/'ACTIVATION.json').open('w') as f:json.dump(a,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
b=(r/'ACTIVATION.json').read_bytes();print(json.dumps({'raw':b.decode(),'pin':{'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()},'native_calls':0}))
