import hashlib,json,os,pathlib,resource,signal,subprocess,sys,time
ROOT=pathlib.Path(__file__).resolve().parent
BP=ROOT/'EXTRACTION_BINDINGS.json'
def pin(raw):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def require(condition,message):
 if not condition:raise RuntimeError(message)
def exact(path,expected):
 raw=path.read_bytes();require(pin(raw)==expected,'PIN_MISMATCH '+str(path));return raw
Braw=BP.read_bytes();B=json.loads(Braw)
AP=ROOT/'ACTIVATION.json'
require(len(sys.argv)==2 and pathlib.Path(sys.argv[1]).resolve()==AP,'Use the fixed independent-review activation file')
A=json.loads(AP.read_bytes())
require(A['schema']=='p196-selected16-shorter-extraction-activation-v1' and A['ready'] is True,'INERT_NO_ACTIVATION')
require(A['bindings']==pin(Braw),'Activation bindings mismatch')
peer=A.get('independent_peer',{})
require(isinstance(peer,dict) and set(peer)=={'git_blob','bytes','sha256'} and len(peer['git_blob'])==40 and len(peer['sha256'])==64 and peer['bytes']>0,'Independent peer pin missing')
for name,expected in B['control_pins'].items():exact(ROOT/name,expected)
require(B['limits']=={'wall_seconds':60,'rss_bytes':2147483648,'node_old_space_mib':1536,'result_bytes':134217728,'max_new_states':250000,'max_reconstructed_carries':500000},'Fixed resource limits changed')
OUT=ROOT/'extraction_attempt01'
require(pathlib.Path(B['output_dir'])==OUT,'Fixed output path changed')
OUT.mkdir(exist_ok=False)
def record(name,value):
 raw=(json.dumps(value,indent=2)+'\n').encode()
 with (OUT/name).open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
 return pin(raw)
command=[B['node'],'--max-old-space-size='+str(B['limits']['node_old_space_mib']),str(ROOT/'extract_worker.js'),str(BP)]
control={**B['control_pins'],'EXTRACTION_BINDINGS.json':pin(Braw),'ACTIVATION.json':pin(AP.read_bytes())}
record('ATTEMPT_STARTED.json',{'command':command,'control':control,'independent_peer':peer,'new_feasibility_calls':0,'utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())})
def child_limits():
 resource.setrlimit(resource.RLIMIT_CPU,(60,60))
 resource.setrlimit(resource.RLIMIT_FSIZE,(B['limits']['result_bytes'],B['limits']['result_bytes']))
env=dict(os.environ);env.pop('NODE_OPTIONS',None)
started=time.monotonic();peak=0;kill=None;p=None;signal_number=None
def interrupted(number,frame):
 global signal_number
 signal_number=number
signal.signal(signal.SIGTERM,interrupted);signal.signal(signal.SIGINT,interrupted)
with (OUT/'STDOUT.txt').open('xb') as stdout,(OUT/'STDERR.txt').open('xb') as stderr:
 try:
  p=subprocess.Popen(command,stdout=stdout,stderr=stderr,env=env,preexec_fn=child_limits,start_new_session=True)
  while p.poll() is None:
   try:
    rows=pathlib.Path('/proc/'+str(p.pid)+'/status').read_text().splitlines()
    memory={r.split(':')[0]:int(r.split()[1])*1024 for r in rows if r.startswith(('VmRSS:','VmHWM:'))}
    peak=max(peak,memory.get('VmRSS',0),memory.get('VmHWM',0))
   except FileNotFoundError:pass
   if signal_number is not None:kill='MONITOR_SIGNAL_'+str(signal_number)
   elif peak>B['limits']['rss_bytes']:kill='RSS_OR_HWM_LIMIT'
   elif time.monotonic()-started>B['limits']['wall_seconds']:kill='WALL_LIMIT'
   if kill is not None:
    try:os.killpg(p.pid,signal.SIGKILL)
    except ProcessLookupError:pass
    break
   time.sleep(0.02)
  rc=p.wait()
 except BaseException as e:
  kill='MONITOR_ERROR_'+type(e).__name__
  if p is not None:
   try:os.killpg(p.pid,signal.SIGKILL)
   except ProcessLookupError:pass
   rc=p.wait()
  else:rc=None
  record('MONITOR_FAILURE.json',{'error':repr(e),'result_not_adopted':True})
wall=time.monotonic()-started
if wall>B['limits']['wall_seconds'] and kill is None:kill='WALL_LIMIT_OBSERVED_AFTER_EXIT'
if signal_number is not None and kill is None:kill='MONITOR_SIGNAL_'+str(signal_number)
if peak==0 and kill is None:kill='RSS_UNOBSERVABLE'
artifacts={f.name:pin(f.read_bytes()) for f in OUT.iterdir() if f.is_file()}
ok=rc==0 and kill is None and 'RESULT_DATA.json' in artifacts and 'FAILURE.json' not in artifacts
receipt={'schema':'p196-selected16-shorter-extraction-execution-v1','status':'COMPLETE_FIXED_DATA_EXTRACTION_LEAN_PENDING' if ok else 'EXTRACTION_FAILED_OR_RESOURCE_BOUNDARY','command':command,'control':control,'inputs':B['inputs'],'returncode':rc,'kill_reason':kill,'wall_seconds':wall,'peak_rss_or_hwm_bytes':peak,'artifacts':artifacts,'limits':B['limits'],'query_invocations':0,'original_query_replays':0,'Lean_invocations':0,'all_original_failure_bytes_retained':True}
rp=record('EXECUTION_RECEIPT.json',receipt)
print(json.dumps({'status':receipt['status'],'returncode':rc,'wall_seconds':wall,'peak_bytes':peak,'receipt':rp,'result':artifacts.get('RESULT_DATA.json')}))
if not ok:raise SystemExit(1)
