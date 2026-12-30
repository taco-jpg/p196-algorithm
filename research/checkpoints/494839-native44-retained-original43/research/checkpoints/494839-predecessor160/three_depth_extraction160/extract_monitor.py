import hashlib,json,os,pathlib,resource,subprocess,time
ROOT=pathlib.Path(__file__).resolve().parent
BP=ROOT/'EXTRACTION_BINDINGS.json'
B=json.loads(BP.read_text())
OUT=pathlib.Path(B['output_dir'])
def pin(raw):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
OUT.mkdir(exist_ok=False)
command=[B['node'],'--max-old-space-size='+str(B['limits']['node_old_space_mib']),str(ROOT/'extract_worker.js'),str(BP)]
control={p.name:pin(p.read_bytes()) for p in [ROOT/'extract_monitor.py',ROOT/'extract_worker.js',BP,ROOT/'extract_saved_three_depth_closure.js']}
(OUT/'ATTEMPT_STARTED.json').write_text(json.dumps({'command':command,'control':control,'new_feasibility_calls':0,'utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())},indent=2)+'\n')
def child_limits():
 resource.setrlimit(resource.RLIMIT_CPU,(60,60))
 resource.setrlimit(resource.RLIMIT_FSIZE,(B['limits']['result_bytes'],B['limits']['result_bytes']))
env=dict(os.environ);env.pop('NODE_OPTIONS',None)
started=time.monotonic();peak=0;kill=None
with (OUT/'STDOUT.txt').open('wb') as stdout,(OUT/'STDERR.txt').open('wb') as stderr:
 p=subprocess.Popen(command,stdout=stdout,stderr=stderr,env=env,preexec_fn=child_limits)
 while p.poll() is None:
  try:
   rows=pathlib.Path('/proc/'+str(p.pid)+'/status').read_text().splitlines()
   memory={r.split(':')[0]:int(r.split()[1])*1024 for r in rows if r.startswith(('VmRSS:','VmHWM:'))}
   peak=max(peak,memory.get('VmRSS',0),memory.get('VmHWM',0))
  except FileNotFoundError:pass
  if peak>B['limits']['rss_bytes']:kill='RSS_OR_HWM_LIMIT';p.kill();break
  if time.monotonic()-started>B['limits']['wall_seconds']:kill='WALL_LIMIT';p.kill();break
  time.sleep(0.02)
 rc=p.wait()
wall=time.monotonic()-started
if wall>B['limits']['wall_seconds'] and kill is None:kill='WALL_LIMIT_OBSERVED_AFTER_EXIT'
artifacts={p.name:pin(p.read_bytes()) for p in OUT.iterdir() if p.is_file()}
ok=rc==0 and kill is None and 'RESULT_DATA.json' in artifacts
receipt={'schema':'p196-three-depth-negative-extraction-execution-v1','status':'COMPLETE_EXTRACTION_NOT_A_FEASIBILITY_QUERY' if ok else 'EXTRACTION_FAILED_OR_RESOURCE_BOUNDARY','command':command,'control':control,'inputs':B['inputs'],'returncode':rc,'kill_reason':kill,'wall_seconds':wall,'peak_rss_or_hwm_bytes':peak,'artifacts':artifacts,'limits':B['limits'],'query_invocations':0,'original_query_replays':0,'Lean_invocations':0,'all_original_failure_bytes_retained':True}
(OUT/'EXECUTION_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'status':receipt['status'],'returncode':rc,'wall_seconds':wall,'peak_bytes':peak,'receipt':pin((OUT/'EXECUTION_RECEIPT.json').read_bytes()),'result':artifacts.get('RESULT_DATA.json')}))
if not ok:raise SystemExit(1)
