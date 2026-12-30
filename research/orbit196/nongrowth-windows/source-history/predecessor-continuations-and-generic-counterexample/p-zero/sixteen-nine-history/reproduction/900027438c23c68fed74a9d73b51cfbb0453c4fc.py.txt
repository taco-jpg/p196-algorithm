from pathlib import Path
import sys,json,traceback,hashlib
ROOT=Path('/dev/shm/p196_2fda_native149/orbit-sixteen-nine-peer159')
attempt=sys.argv[1];out=ROOT/('attempt'+attempt);out.mkdir()
def T(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def H(s):
 b=s.encode() if isinstance(s,str) else s
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(n,s):
 with (out/n).open('x') as f:f.write(s)
source=(ROOT/'verify_current.py').read_text();cfg=json.loads((ROOT/sys.argv[2]).read_text());mapping=json.loads((ROOT/sys.argv[3]).read_text())
save('verifier.py',source);save('configuration.json',T(cfg));save('invocation.json',T({'schema':'Orbit.SixteenNine159.IndependentInvocation.v1','attempt':attempt,'source':H(source),'configuration':H(T(cfg)),'native_invocations':0,'codec_invocations':0,'author_reproduction_invocations':0}))
raw={r:Path(x['path']).read_text() for r,x in mapping['inputs'].items()}
namespace={}
try:
 exec(compile(source,'complete-published-verifier','exec'),namespace)
 result=namespace['build'](raw,cfg)
 for name,value in result['outputs'].items():save(name,value)
 summary={'schema':'Orbit.SixteenNine159.IndependentResult.v1','status':'PASS','counts':result['counts'],'input_roles':len(raw),'outputs':{n:H(s) for n,s in result['outputs'].items()},'complete_objects':{n:H(T(v)) for n,v in result['objects'].items()},'directions':result['directions'],'verifier':H(source),'configuration':H(T(cfg))}
 save('result.json',T(summary));print(json.dumps(summary))
except BaseException as error:
 checks=getattr(error,'audit',None)
 tb=error.__traceback__
 while tb:
  if checks is None and isinstance(tb.tb_frame.f_locals.get('checks'),list):checks=tb.tb_frame.f_locals['checks']
  tb=tb.tb_next
 failure={'schema':'Orbit.SixteenNine159.IndependentFailedAttempt.v1','status':'PRESERVED_FAILED_REVIEWER_ATTEMPT','error':repr(error),'trace':traceback.format_exc(),'complete_checks':checks,'candidate_changes':[],'native_invocations':0,'codec_invocations':0,'author_reproduction_invocations':0}
 save('failure.json',T(failure));print(json.dumps({'status':failure['status'],'error':repr(error),'checks':len(checks or []),'trace':failure['trace']}));sys.exit(1)
