import hashlib,json,subprocess,time
from pathlib import Path

root=Path('/workspace/p196-root301-work/docs32/current-source')
command=['node','--max-old-space-size=512','docs32/run_fixtures.cjs']
start=time.monotonic(); error=None
try:
    result=subprocess.run(command,cwd='/workspace/p196-root301-work',capture_output=True,timeout=90)
    code=result.returncode; stdout=result.stdout; stderr=result.stderr
except subprocess.TimeoutExpired as exc:
    code=124; stdout=exc.stdout or b''; stderr=exc.stderr or b''; error='timeout'
elapsed=time.monotonic()-start
def pin(body):
    return {'bytes':len(body),'sha256':hashlib.sha256(body).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(body)).encode()+b'\0'+body).hexdigest()}
for name,body in [('fixture.stdout',stdout),('fixture.stderr',stderr)]:
    with (root/name).open('xb') as stream: stream.write(body)
receipt={'schema':'p196.docs32.author-fixture-process.v1','argv':command,'cwd':'/workspace/p196-root301-work','timeout_seconds':90,'elapsed_seconds':elapsed,'returncode':code,'error':error,'stdout':pin(stdout),'stderr':pin(stderr),'source_manifest':pin((root/'authoring.json').read_bytes()),'real_native_values_bound':0,'native_execution':False,'network_calls_by_fixture':0}
if (root/'fixture-result.json').exists(): receipt['result']=pin((root/'fixture-result.json').read_bytes())
with (root/'fixture-process.json').open('xb') as stream: stream.write((json.dumps(receipt,indent=2)+'\n').encode())
print(json.dumps(receipt),flush=True)
print(stdout.decode(),end=''); print(stderr.decode(),end='')
raise SystemExit(code)
