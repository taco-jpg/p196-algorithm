"""Exact621 RAM preparation only; no compiler/checker invocation."""
from pathlib import Path
import ast,difflib,hashlib,json,os,stat,sys,datetime
sys.dont_write_bytecode=True
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc');O=B/'root105-six-two-one-native-v1';W=B/'root107-six-two-one-ram-native-retry-v2'
R=Path('/dev/shm/p196-5c8c-root107-621-ram-v2');E=W/'stage'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(p.read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(p.read_bytes()))
def exact(b,p):assert all(dig(b)[k]==p.get(k,p.get('blob')) for k in ['bytes','sha256','git_blob'])
def put(p,b):p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists(),str(p);p.write_bytes(b)
def dump(p,d):put(p,(json.dumps(d,indent=2,ensure_ascii=False)+'\n').encode())
def rel(n,k):return ('sources/' if k=='source' else 'lib/')+n.replace('.','/')+('.lean' if k=='source' else '.olean')
assert not W.exists() and not R.exists(),'fresh isolated retry required'
M=json.loads((O/'controls/manifest.json').read_bytes());C=json.loads((O/'controls/config.json').read_bytes());P=json.loads((O/'input/providers.json').read_bytes())
assert pin(O/'controls/manifest.json')['sha256']=='9baf3c8cfc1dc70a9b8de822ecf351da6c3d0064bd5e8ff84055eefeb3c9fbf4'
for x in M['files']:exact((O/x['relative_path']).read_bytes(),x)
n=C['targets'][0]['module'];A=O/'stage/attempts'/n.rsplit('.',1)[1]/'attempt01'
out=(A/'outcome.json').read_bytes();q=json.loads(out);log=(A/'strict-build.log').read_bytes()
assert q['status']=='RUNNING' and q['actions']==[] and log==b''
assert not (O/'stage'/rel(n,'object')).exists() and not (O/'stage/accepted.json').exists()
W.mkdir();D=W/'input/host_interruption';D.mkdir(parents=True)
put(D/'outcome.original.json',out);put(D/'strict-build.original.log',log)
dump(D/'observation.json',dict(status='ABANDONED_AFTER_HOST_LOSS_WITHOUT_RESULT',original_context=str(O),root_session=60305,original_outcome=pin(A/'outcome.json'),original_log=pin(A/'strict-build.log'),completed_actions=0,target_object_exists=False,accepted_registry_exists=False,root_report='Original broker session could not resume after host loss; Root observed the native lock free. No mathematical failure or acceptance is inferred.',captured_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),native_actions_by_preparer=0))
put(D/'original_manifest.json',(O/'controls/manifest.json').read_bytes())
for x in M['files']:
 name=x['relative_path']
 if name.startswith('stage/'):continue
 dest=name
 if name in ['readiness.json','prepare_recovery.py','preflight.py','seal_controls.py','controls/control_delta.json','controls/config.json','controls/common.py','controls/common.template.py','controls/run_six_two_one.py']:dest='reference/interrupted/'+name
 put(W/dest,(O/name).read_bytes())
assert len(P['providers'])==124 and C['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1)
total=sum(x['object']['bytes'] for x in P['providers'].values())
assert R.parent==Path('/dev/shm') and not R.parent.is_symlink()
assert any(line.split()[4]=='/dev/shm' and line.split(' - ')[1].split()[0]=='tmpfs' for line in Path('/proc/self/mountinfo').read_text().splitlines())
v=os.statvfs(R.parent);assert v.f_bavail*v.f_frsize>total+33554432
R.mkdir(mode=0o700);E.mkdir();restored=[]
for module,row in P['providers'].items():
 z=dict(module=module,record=row)
 for kind in ['source','object']:
  src=O/'stage'/rel(module,kind);b=src.read_bytes();exact(b,row[kind]);dst=R/rel(module,kind);put(dst,b);exact(dst.read_bytes(),row[kind]);z[kind]=dict(original=pin(src),staged=pin(dst))
 restored.append(z)
for t in C['targets']:
 for key,path in [('source',t['source_path']),('audit',t['audit_path'])]:
  b=(W/path).read_bytes();exact(b,t[key]);put(R/path,b)
dump(E/'restoration.json',dict(schema='p196.621.ram-exact-stage-copy.v2',status='STAGED_EXACT_EXISTING_124_PROVIDERS_RAM',provider_count=124,object_bytes=total,ram_stage=str(R),records=restored,old_context=str(O),old_interruption=rec(D/'observation.json'),new_compilations=0,new_replays=0,native_actions=0,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False))
C['schema']='p196.621.ram-native-contract.v2';C['ram_stage']=str(R);C['persistent_evidence_root']=str(E)
C['host_interruption']=dict(original_context=str(O),manifest=pin(O/'controls/manifest.json'),observation=rec(D/'observation.json'),original_outcome=rec(D/'outcome.original.json'),original_log=rec(D/'strict-build.original.log'),classification='ABANDONED_AFTER_HOST_LOSS_WITHOUT_RESULT')
C['authority_inputs'] += [rec(p) for p in sorted(D.iterdir())]
dump(W/'controls/config.json',C)
common=(O/'controls/common.py').read_text();newcommon=common.replace("R=W/'stage'","R=Path(C['ram_stage'])\nE=W/'stage'",1)
oldsha=pin(O/'controls/config.json')['sha256'];newsha=pin(W/'controls/config.json')['sha256'];assert newcommon.count(oldsha)==1;newcommon=newcommon.replace(oldsha,newsha,1)
needle="    for p in C['authority_inputs']:exact((W/p['relative_path']).read_bytes(),p)"
assert newcommon.count(needle)==1;newcommon=newcommon.replace(needle,"    from ram_guard import verify_ram_stage\n    verify_ram_stage(C,W,R,need)\n"+needle,1)
put(W/'controls/common.py',newcommon.encode())
put(W/'controls/ram_guard.py',(Path(__file__).parent/'ram_stage_guard.py').read_bytes())
runner=(O/'controls/run_six_two_one.py').read_text();newrunner=runner
edits=[('from common import C,P,R,RT,L,K,U,','from common import C,P,R,E,RT,L,K,U,'),("ap=R/'accepted.json'","ap=E/'accepted.json'"),("not (R/'attempts').exists()","not (E/'attempts').exists()"),("O=R/'attempts'","O=E/'attempts'"),("pin(R/'restoration.json')","pin(E/'restoration.json')"),("outcome=R/'attempts'","outcome=E/'attempts'"),("u.atomic(R/'completion.json'","u.atomic(E/'completion.json'"),("schema='p196.six-two-one-portable-native.v1'","schema='p196.six-two-one-ram-native-retry.v2'")]
for a,b in edits:assert newrunner.count(a)==1,(a,newrunner.count(a));newrunner=newrunner.replace(a,b,1)
def block(s):return s[s.index('    try:\n     text=action'):s.index('    except BaseException')]
assert block(newrunner)==block(runner)
assert newcommon[newcommon.index('\ndef check_inputs'):]==common[common.index('\ndef check_inputs'):]
put(W/'controls/run_six_two_one.py',newrunner.encode())
dump(W/'controls/ram_delta.json',dict(schema='p196.621.ram-location-only-delta.v2',original_runner=pin(O/'controls/run_six_two_one.py'),selected_runner=pin(W/'controls/run_six_two_one.py'),runner_edits=[dict(before=a,after=b) for a,b in edits],four_gate_body_unchanged=True,four_gate_body=dig(block(runner).encode()),original_common=pin(O/'controls/common.py'),selected_common=pin(W/'controls/common.py'),shared_check_inputs_literal=True,common_diff=''.join(difflib.unified_diff(common.splitlines(True),newcommon.splitlines(True),fromfile='original/common.py',tofile='ram/common.py')),stage_location_change=dict(original=str(O/'stage'),selected=str(R),persistent_evidence=str(E)),provider_records_unchanged=True,source_unchanged=True,audit_unchanged=True,original_runtime_and_limits_unchanged=True,native_actions=0,accepted_provider_replays=0))
for name in ['preflight_ram_retry.py','seal_ram_retry.py']:put(W/name,(Path(__file__).parent/name).read_bytes())
put(W/'prepare_ram_retry.py',Path(__file__).read_bytes())
for p in list((W/'controls').glob('*.py'))+[W/'preflight_ram_retry.py',W/'seal_ram_retry.py',W/'prepare_ram_retry.py']:ast.parse(p.read_text())
print(json.dumps(dict(status='PREPARED_NO_NATIVE',root=str(W),ram=str(R),provider_count=124,objects_copied=124,object_bytes=total,config=pin(W/'controls/config.json'),runner=pin(W/'controls/run_six_two_one.py'),delta=pin(W/'controls/ram_delta.json')),indent=2))
