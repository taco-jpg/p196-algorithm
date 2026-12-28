import pathlib,json,hashlib,subprocess,datetime
r=pathlib.Path('/workspace/scratch/p196-root370-G14-rank-native-v106')
def pin(p):
 n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+bytes([0]))
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b);g.update(b)
 return {'path':str(p),'bytes':n,'sha256':h.hexdigest(),'git_blob':g.hexdigest()}
p=json.loads((r/'PLAN.json').read_text());d=json.loads((r/'RESULT.json').read_text())
trace=r/'logs/1-compile.memory.jsonl'
with trace.open('rb') as f:
 f.seek(max(0,trace.stat().st_size-3000));tail=f.read().decode().splitlines()
last=json.loads(tail[-1])
search=subprocess.run(['rg','--files',str(r),'-g','*.json','-g','*pid*','-g','*receipt*','-g','*process*'],capture_output=True,text=True,check=False)
print(json.dumps({'observed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'result':pin(r/'RESULT.json'),'status':d['status'],'completed_stages':d['stages'],
 'started_receipt':pin(r/'NATIVE_ATTEMPT_STARTED.json'),'trace':pin(trace),'last_sample':last,
 'stdout':pin(r/'logs/1-compile.stdout'),'stderr':pin(r/'logs/1-compile.stderr'),
 'outputs':{k:pin(pathlib.Path(v)) if pathlib.Path(v).exists() else {'path':v,'exists':False} for k,v in p['outputs'].items()},
 'bounded_receipt_file_listing':search.stdout.splitlines(),'listing_exit':search.returncode,
 'process_liveness':'not inferred from a new PID namespace','new_native_processes':0}))
