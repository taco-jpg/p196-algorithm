"""Authenticate the original three successes and failed fourth without proof execution."""
from pathlib import Path
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent.parent
C=json.loads((W/'controls/config.json').read_bytes())
MODULE='P196.Direct196Overflow.BFourFourZeroTwoReturn'
ACTIONS=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
ORIGINAL=W/'original_context'
sys.path.insert(0,str(ORIGINAL/'controls'))
spec=importlib.util.spec_from_file_location('original44_readonly_common',ORIGINAL/'controls/common.py')
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
us=importlib.util.spec_from_file_location('unchanged_audit_gate_utility',W/'controls/reference_gate_utility.py')
u=importlib.util.module_from_spec(us);us.loader.exec_module(u)
L=old.L;K=old.K;R=old.R
SOURCE=W/'sources/P196/Direct196Overflow/BFourFourZeroTwoReturn.lean'
AUDIT=W/'audits/BFourFourZeroTwoReturn.full2.audit.lean'
OBJECT=R/'lib/P196/Direct196Overflow/BFourFourZeroTwoReturn.olean'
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
    need(C['schema']=='p196.44.audit-only-continuation.v2' and C['module']==MODULE,'fixed continuation scope differs')
    need(C['execution_owner']=='/root' and C['native_action_names']==['full-type-audit'] and C['reused_action_names']==list(ACTIONS[:3]),'only the failed fourth action may execute')
    need(C['source']['git_blob']=='49b50afac271c6ba30de9d81e6b5954ad21c3bde' and C['original_audit']['git_blob']=='cf9152b00d3dfd2e19f3869d7800fa69e90003ba' and C['selected_audit']['git_blob']=='e81fed2feedd2d77c992a093700e86cdf81b3754','selected immutable source/audits differ')
    need(C['original_outcome']['git_blob']=='1e40f7586493393b88e5ffe282c095a09200752a' and C['original_manifest']['git_blob']=='7f65d6d4b0a0241caba956b1145fd4c9bf622aa1','original failure or frozen context differs')
    need(C['object']['git_blob']=='48549e3343b29ebcccf74af4ac3b142bb984ef9a' and C['object']['bytes']==2200024 and C['object']['sha256']=='2656e14c92ba7691491f163a2ebc73447f0a430af152851365cd51628edd1f84','exact already compiled/replayed object differs')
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
    need([a['exit_code'] for a in out['actions']]==[0,0,0,1] and all(a['wall_timeout'] is False for a in out['actions']),'original terminal gate results differ')
    need(out['source']==C['original_source_locator'] and out['object']==C['original_object_locator'],'original exact source/object locators differ')
    need(identity(out['source'])==identity(C['source']) and identity(out['object'])==identity(C['object']) and identity(out['audit'])==identity(C['original_audit']),'original source/object/audit identities differ')
    need(out['control_manifest']['git_blob']==C['original_manifest']['git_blob'] and out['contract']['git_blob']=='68fc620755b866454ff15622ceec0c0fef9b1e87' and out['runner']['git_blob']=='19aea0b222a5715504f684932e3919a5525d987f','original controller joins differ')
    for key,rel in [('contract','controls/config.json'),('runner','controls/run_four_four.py'),('input_closure','input/providers.json'),('runtime_readiness','input/runtime_readiness.json'),('restoration','stage/restoration.json')]:exact((ORIGINAL/rel).read_bytes(),out[key])
    exact(SOURCE.read_bytes(),C['source']);exact(OBJECT.read_bytes(),C['object']);exact(AUDIT.read_bytes(),C['selected_audit'])
    need(SOURCE.read_bytes()==(ORIGINAL/'sources/P196/Direct196Overflow/BFourFourZeroTwoReturn.lean').read_bytes()==(W/'input/original_attempt/selected_source.lean').read_bytes(),'source literal across original/repaired scopes')
    original_audit=read(C['original_audit']);repair=json.loads(read(C['repair']))
    removed=repair['removed_literal'].encode();selected=AUDIT.read_bytes()
    need(len(removed)==153 and original_audit.count(removed)==1 and original_audit.replace(removed,b'',1)==selected,'unique153-byte audit-only deletion differs')
    need(repair['preserved_successes']==out['actions'][:3] and repair['preserved_failure']==out['actions'][3] and repair['source_changed'] is False and repair['providers_changed'] is False,'repair changed original action records or source')
    need(identity(repair['selected_audit'])==identity(C['selected_audit']) and identity(repair['compiled_object'])==identity(C['object']),'repair selected audit/object differs')
    eps=out['endpoints'];need(eps==C['endpoints']==out['source_endpoints'] and len(eps)==3,'complete three endpoints differ')
    need(out['full_theorem_assertions']==C['full_theorem_assertions']==2 and out['definition_signatures']==C['definition_signatures']==C['definition_body_assertions']==1,'full2/predicate accounting differs')
    need(re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',selected.decode(),re.M)==eps,'selected full audit prints differ')
    need(len(re.findall(r'^#check\s*\(',selected.decode(),re.M))==3 and len(re.findall(r'^example\b',selected.decode(),re.M))==1 and selected.decode().count(':= rfl')==1,'complete full-type/predicate audit form differs')
    need(len(C['original_action_files'])==4,'incomplete original action custody')
    for i,(action,files) in enumerate(zip(out['actions'],C['original_action_files'])):
        need(json.loads(read(files['record']))==action and files['name']==action['name'],'original action record changed')
        log=read(files['log']);need(hashlib.sha256(log).hexdigest()==action['log_sha256'],'original action log changed')
        need(action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1','original gate limits changed')
        if i in (0,2):need(u.audit_axioms(log.decode(),eps)==out['axioms'],'original successful axiom inspection differs')
    need(out['actions'][0]['command']==[str(L),'-j1','-DwarningAsError=true','-o',out['object']['path'],out['actions'][0]['cwd']+'/'+MODULE.replace('.','/')+'.lean'],'original strict source/object command differs')
    need(out['actions'][1]['command']==[str(K),MODULE] and len({a['LEAN_PATH'] for a in out['actions']})==1,'original official checker/module library differs')
    need(out['accepted_dependency_compilation'] is False and out['accepted_dependency_replay'] is False and out['active_provider_count']==127 and out['p196_status']=='UNDECIDED','old scope qualification changed')
    for e in C['repair_files']+C['peer_files']:read(e)
    from audit_peer_binding import verify_audit_peer
    verify_audit_peer(C,W,exact,need)
    need(C['new_planned_native_actions']==1 and C['successful_original_actions_reused']==3 and C['accepted_dependency_rebuilds']==C['accepted_dependency_replays']==0,'fourth-only continuation boundary differs')
    return out
