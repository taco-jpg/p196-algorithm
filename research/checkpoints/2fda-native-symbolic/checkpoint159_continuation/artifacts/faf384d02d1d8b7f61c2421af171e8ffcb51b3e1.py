from pathlib import Path
import json,hashlib,traceback
ROOT=Path('/dev/shm/p196_2fda_native149/orbit-sixteen-nine-peer159')
OUT=ROOT/'standalone';OUT.mkdir()
def T(o):return json.dumps(o,ensure_ascii=False,indent=2)+'\n'
def H(s):
 b=s.encode();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(n,s):
 with (OUT/n).open('x') as f:f.write(s)
h=json.loads((ROOT/'helpers.json').read_text());m=json.loads((ROOT/'input-map001.json').read_text())['inputs']
save('invocation.json',T({'schema':'Orbit.SixteenNine159.StandaloneInvocation.v1','helper':H((ROOT/'helpers.json').read_text()),'source':h['source_identity'],'native_invocations':0,'codec_invocations':0,'author_reproduction_invocations':0}))
try:
 raw={r:Path(x['path']).read_text() for r,x in m.items()};ns={};exec(compile(h['complete_standalone_source'],'standalone-peer-source','exec'),ns)
 result=ns['reproduce'](raw,h);save('reproduction.json',T(result['report']))
 comparisons=[]
 for n,s in result['result']['outputs'].items():
  expected=(ROOT/'attempt001'/n).read_text();assert expected==s,n
  comparisons.append({'name':n,'whole_text_equal':True,'pin':H(s)})
 save('whole-output-comparisons.json',T({'status':'PASS','comparisons':comparisons,'count':len(comparisons),'native_invocations':0,'codec_invocations':0,'author_reproduction_invocations':0}))
 print(json.dumps({'status':'PASS','counts':result['report']['counts'],'reproduction':H(T(result['report'])),'comparisons':len(comparisons)}))
except BaseException as e:
 save('failure.json',T({'status':'FAILED_PRESERVED','error':repr(e),'trace':traceback.format_exc(),'candidate_changes':[],'native_invocations':0,'codec_invocations':0}));raise
