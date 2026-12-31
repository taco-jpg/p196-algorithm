"""Authenticate the original three successes and failed fourth without proof execution."""
from pathlib import Path
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent.parent
C=json.loads((W/'controls/config.json').read_bytes())
MODULE='P196.Direct196Overflow.BTwelveFourTwoObstruction'
ACTIONS=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
ORIGINAL=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root108-twelve-four-two-native-v1')
sys.path.insert(0,str(ORIGINAL/'controls'))
spec=importlib.util.spec_from_file_location('original1242_readonly_common',ORIGINAL/'controls/common.py')
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
us=importlib.util.spec_from_file_location('unchanged_audit_gate_utility',W/'controls/reference_gate_utility.py')
u=importlib.util.module_from_spec(us);us.loader.exec_module(u)
L=old.L;K=old.K;R=old.R
SOURCE=W/'sources/P196/Direct196Overflow/BTwelveFourTwoObstruction.lean'
AUDIT=W/'audits/BTwelveFourTwoObstruction.full1.audit.lean'
OBJECT=R/'lib/P196/Direct196Overflow/BTwelveFourTwoObstruction.olean'
def need(ok,msg):
    if not ok:raise RuntimeError(msg)
def sha(p):return old.sha(p)
def pin(p):return old.pin(p)
def identity(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def exact(body,p):return old.exact(body,p)
def rec(p):return dict(relative_path=str(Path(p).relative_to(W)),**identity(pin(p)))
def read(row):
    p=W/row['relative_path'];need(p.is_file() and not p.is_symlink(),'missing or symbolic frozen evidence')
    exact(p.read_bytes(),row);return p.read_bytes()
def check_inputs():
    old.need=need
    need(C['schema']=='p196.1242.audit-only-continuation.v2' and C['module']==MODULE,'fixed continuation scope differs')
    need(C['execution_owner']=='/root' and C['native_action_names']==['full-type-audit'] and C['reused_action_names']==list(ACTIONS[:3]),'only the failed fourth action may execute')
    need(C['source']['git_blob']=='474571e2bfd8f6bd14b962d79bafd75a857a1533' and C['original_audit']['git_blob']=='aae3d89586b72410feeec21e691a37c9aa4aa34f' and C['selected_audit']['git_blob']=='aae3d89586b72410feeec21e691a37c9aa4aa34f','selected immutable source/audits differ')
    need(C['original_outcome']['git_blob']=='39ee572683c44ea708041994d5035cb25e8b99f0' and C['original_manifest']['git_blob']=='d3917d7fdfc0c750542d689b39d03908b26d1c9d','original failure or frozen context differs')
    need(C['object']['git_blob']=='2ec5bb42e12f2ffa73e2b064dbd1e7b738f56c6c' and C['object']['bytes']==181168 and C['object']['sha256']=='6c71194d185cae5f15a4a93295eeac00cc6c85804cbf279e1d41d2599d0db274','exact already compiled/replayed object differs')
    manifest=json.loads(read(C['original_manifest']))
    for e in manifest['files']:
        p=ORIGINAL/e['relative_path'];need(p.is_file() and not p.is_symlink(),'original frozen file missing')
        exact(p.read_bytes(),e)
    need(C['runtime']==old.C['runtime'] and C['limits']==old.C['limits']==dict(seconds_per_action=1200,address_space_bytes=8589934592,threads=1),'unchanged runtime/resources differ')
    need(C['allowed_axioms']==old.C['allowed_axioms'] and u.ALLOWED_AXIOMS==set(C['allowed_axioms']),'unchanged axiom policy differs')
    need(sha(W/'controls/reference_gate_utility.py')==old.C['utility']['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9','original gate utility differs')
    old.check_inputs(current=MODULE)
    out=json.loads(read(C['original_outcome']))
    need(out['status']=='FAILED_PRESERVED' and out['module']==MODULE and len(out['actions'])==4,'original failure status differs')
    need([a['name'] for a in out['actions']]==list(ACTIONS) and [a['status'] for a in out['actions']]==['passed','passed','passed','failed'],'three passed plus one failed original actions differ')
    need([a['exit_code'] for a in out['actions']]==[0,0,0,-9] and [a['wall_timeout'] for a in out['actions']]==[False,False,False,True],'original terminal gate results differ')
    need(out['source']==C['original_source_locator'] and out['object']==C['original_object_locator'],'original exact source/object locators differ')
    need(identity(out['source'])==identity(C['source']) and identity(out['object'])==identity(C['object']) and identity(out['audit'])==identity(C['original_audit']),'original source/object/audit identities differ')
    need(out['control_manifest']['git_blob']==C['original_manifest']['git_blob'] and out['contract']['git_blob']=='e131deed1593d6f617778c5daa368990529e75bc' and out['runner']['git_blob']=='3065e2cda2469e191b04259a47c21e5b13389eb7','original controller joins differ')
    for key,rel in [('contract','controls/config.json'),('runner','controls/run_twelve_four_two.py'),('input_closure','input/providers.json'),('runtime_readiness','input/runtime_readiness.json'),('restoration','stage/restoration.json')]:exact((ORIGINAL/rel).read_bytes(),out[key])
    exact(SOURCE.read_bytes(),C['source']);exact(OBJECT.read_bytes(),C['object']);exact(AUDIT.read_bytes(),C['selected_audit'])
    need(SOURCE.read_bytes()==(ORIGINAL/'sources/P196/Direct196Overflow/BTwelveFourTwoObstruction.lean').read_bytes()==(W/'input/original_attempt/selected_source.lean').read_bytes(),'source literal across original/repaired scopes')
    original_audit=read(C['original_audit']);selected=AUDIT.read_bytes()
    need(original_audit==selected==Path(out['audit']['path']).read_bytes(),'complete audit byte-identical; no type repair')
    A=Path(C['ram_audit_root']);ra=Path(C['ram_audit_path'])
    import os,stat
    need(A==Path('/dev/shm/p196-5c8c-root110-1242-audit-v2') and ra==A/'selected_audit.lean','fixed fresh RAM audit location')
    need(A.is_dir() and not A.is_symlink() and A.stat().st_uid==os.getuid() and stat.S_IMODE(A.stat().st_mode)==0o700,'owned real mode0700 RAM audit directory')
    need(list(A.iterdir())==[ra] and ra.is_file() and not ra.is_symlink(),'only exact audit file in private directory');exact(ra.read_bytes(),C['selected_audit'])
    need(any(l.split()[4]=='/dev/shm' and l.split(' - ')[1].split()[0]=='tmpfs' for l in Path('/proc/self/mountinfo').read_text().splitlines()),'actual tmpfs audit location')
    need(C['source_changed'] is False and C['audit_changed'] is False and C['provider_source_object_bytes_changed'] is False,'no source/audit/provider change')
    need(C['historical_boundaries']==old.C['historical_boundaries'],'original qualifications retained')
    eps=out['endpoints'];need(eps==C['endpoints']==out['source_endpoints'] and len(eps)==1,'complete single endpoint differs')
    need(out['full_theorem_assertions']==C['full_theorem_assertions']==1 and out['definition_signatures']==C['definition_signatures']==C['definition_body_assertions']==0,'full1/no-predicate accounting differs')
    need(re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',selected.decode(),re.M)==eps,'selected full audit prints differ')
    need(len(re.findall(r'^#check\s*\(',selected.decode(),re.M))==0 and len(re.findall(r'^example\b',selected.decode(),re.M))==1 and selected.decode().count(':= rfl')==0,'complete full-type/predicate audit form differs')
    need(len(C['original_action_files'])==4,'incomplete original action custody')
    for i,(action,files) in enumerate(zip(out['actions'],C['original_action_files'])):
        need(json.loads(read(files['record']))==action and files['name']==action['name'],'original action record changed')
        log=read(files['log']);need(hashlib.sha256(log).hexdigest()==action['log_sha256'],'original action log changed')
        need(action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1' and action['cpu_affinity']==[7],'original gate limits changed')
        if i==3:need(log==b'','original failed audit empty log retained; cause undetermined')
        if i in (0,2):need(u.audit_axioms(log.decode(),eps)==out['axioms'],'original successful axiom inspection differs')
    need(out['actions'][0]['command']==[str(L),'-j1','-DwarningAsError=true','-o',out['object']['path'],out['actions'][0]['cwd']+'/'+MODULE.replace('.','/')+'.lean'],'original strict source/object command differs')
    need(out['actions'][1]['command']==[str(K),MODULE] and len({a['LEAN_PATH'] for a in out['actions']})==1,'original official checker/module library differs')
    need(out['accepted_dependency_compilation'] is False and out['accepted_dependency_replay'] is False and out['active_provider_count']==125 and out['p196_status']=='UNDECIDED','old scope qualification changed')
    need((ORIGINAL/'stage/attempts/BTwelveFourTwoObstruction/attempt01/outcome.json').read_bytes()==read(C['original_outcome']),'original failed outcome unchanged')
    need(C['new_planned_native_actions']==1 and C['successful_original_actions_reused']==3 and C['accepted_dependency_rebuilds']==C['accepted_dependency_replays']==0,'fourth-only continuation boundary differs')
    return out
