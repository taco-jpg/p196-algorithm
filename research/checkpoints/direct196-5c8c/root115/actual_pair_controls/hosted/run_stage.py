#!/usr/bin/env python3
"""Run only the reviewed pure preparation or the exact two-target native engine."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
from io_exact import exact
D=Path(__file__).resolve().parent;P=D.parent
raw=(D/'activation_policy.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()==os.environ['P196_POLICY_SHA256']
p=json.loads(raw);W=Path(p['workspace'])
for name,row in p['repository_files'].items():
 if name!='hosted/activation_policy.json':exact((P/name).read_bytes(),row)
assert os.environ['GITHUB_RUN_ATTEMPT']=='1' and os.environ['GITHUB_REF']=='refs/heads/'+p['branch']
cpu=json.loads((W/'input/hosted_cpu.json').read_bytes());assert cpu['cpu_count']==1
os.sched_setaffinity(0,{cpu['selected_cpu']})
assert os.sched_getaffinity(0)=={cpu['selected_cpu']}
if sys.argv[1]=='prepare':
 assert not (W/'stage/attempts').exists() and not (W/'controls/manifest.json').exists()
 for name in ['prepare_ram.py','preflight.py','seal_controls.py']:
  subprocess.run([sys.executable,'-B',str(W/name)],check=True)
 print(json.dumps({'status':'PURE_PREPARATION_AND_SEAL_COMPLETE','manifest_sha256':hashlib.sha256((W/'controls/manifest.json').read_bytes()).hexdigest(),'native_actions':0}))
elif sys.argv[1]=='native':
 ready=json.loads((W/'readiness.json').read_bytes());assert ready['status']=='PASS_NO_NATIVE' and ready['failed']==0
 assert not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists()
 m=W/'controls/manifest.json';digest=hashlib.sha256(m.read_bytes()).hexdigest()
 assert json.loads(m.read_bytes())['new_required_actions']==8
 os.execv(sys.executable,[sys.executable,'-B',str(W/'controls/run_pair.py'),digest])
else:raise RuntimeError('Unknown fixed stage')
