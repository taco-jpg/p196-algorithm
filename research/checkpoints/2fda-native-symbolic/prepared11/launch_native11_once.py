from pathlib import Path
import datetime, hashlib, json, os, subprocess, sys

ROOT = Path('/workspace/scratch/2fda1e9ac317/recovery_after_hosted10')
CONTROLS = ROOT / 'native11_controls'
OUT = ROOT / 'native11_attempt01'
MARKER = ROOT / 'native11_invocation.json'
LOG = ROOT / 'native11_controller.log'
PLAN_SHA = 'f94287a78a9d100a1c9997c8b72149a5a34e6cf47b73ef2eaa36d9ca2995710c'
REVIEW_SHA = '9fd66a49426a405e5bbde082ec338436373858bef9457d80ac93920d588808b7'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

assert not OUT.exists() and not MARKER.exists() and not LOG.exists(), 'Sole invocation already reserved or executed'
assert sha(CONTROLS / 'native_plan.json') == PLAN_SHA
assert sha(ROOT / 'native11_controls_review.json') == REVIEW_SHA
review = json.loads((ROOT / 'native11_controls_review.json').read_text())
assert review['status'] == 'SOURCE_CONTROLS_REVIEW_PASS' and not review['issues']
plan = json.loads((CONTROLS / 'native_plan.json').read_text())
assert sha(CONTROLS / 'native_gate.py') == plan['controller_sha256']
audit = json.loads((ROOT / 'native11_root_static_audit.json').read_text())
assert audit['accepted_inputs'] == 237 and audit['pending_targets'] == 41
assert audit['pending_endpoints'] == 94 and audit['plan_sha256'] == PLAN_SHA
cpu = min(os.sched_getaffinity(0))
os.sched_setaffinity(0, {cpu})
command = [sys.executable, '-u', str(CONTROLS / 'native_gate.py'), str(OUT)]
record = {'schema':'p196-native11-single-invocation-v1','status':'CONTROLLER_DISPATCH_STARTING',
          'started_utc':now(),'pid':os.getpid(),'controller_invocations':1,'reruns':0,
          'query_invocations':0,'accepted_proof_rebuilds':0,'accepted_inputs':237,
          'pending_targets':41,'pending_endpoints':94,'plan_sha256':PLAN_SHA,
          'controller_sha256':plan['controller_sha256'],'controls_review_sha256':REVIEW_SHA,
          'controls_packet_blob':'a9343856e42482d43c78667dfdc20ae680492734',
          'controls_packet_sha256':'566e7c8c6efb5a060ac640b61f6178d799d2dcadc69674ba05d6de29409c1872',
          'review_blob':'f107808ce879f9777d579c6b417fd65065a9955a',
          'checkpoint_before_invocation':'34998d5195afdc1f42d6340e8ef4d2fd23c78294',
          'command':command,'output':str(OUT),'log':str(LOG),'cpu_affinity':[cpu],
          'limits':plan['limits'],'p196_status':'UNRESOLVED'}
with MARKER.open('x') as f:
    json.dump(record,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
env = dict(os.environ, PINS_SHA256=PLAN_SHA)
print(json.dumps({'status':'SOLE_NATIVE11_CONTROLLER_STARTING','output':str(OUT),'marker':str(MARKER)}),flush=True)
with LOG.open('xb') as stream:
    process = subprocess.run(command,env=env,stdout=stream,stderr=subprocess.STDOUT)
record.update(status='CONTROLLER_TERMINAL',completed_utc=now(),exit_code=process.returncode)
master = OUT / 'strict-object-verification.json'
if master.exists():
    m = json.loads(master.read_text())
    record.update(master_status=m.get('status'),completed_targets=m.get('completed_targets',[]),
                  blocked_targets=m.get('blocked_targets',[]),master_sha256=sha(master))
temp = MARKER.with_suffix('.tmp')
temp.write_text(json.dumps(record,indent=2)+'\n');temp.replace(MARKER)
print(json.dumps({'status':record['status'],'exit_code':process.returncode,'completed_targets':record.get('completed_targets',[])}),flush=True)
sys.exit(process.returncode if process.returncode>=0 else 128-process.returncode)
