"""Independent narrow review of the two-hunk15915 native successor."""
from pathlib import Path
import copy,hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-four-native-retry-v2')
O=W.parent/'root124-next687-four-native-v1'
C=json.loads((W/'controls/config.json').read_bytes());before=copy.deepcopy(C)
M=json.loads((W/'controls/manifest.json').read_bytes());checks=[]
def need(ok,label):
 checks.append({'check':label,'passed':bool(ok)})
 if not ok:raise AssertionError(label)
def pin_bytes(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return pin_bytes(Path(p).read_bytes())
def exact(b,p):need(pin_bytes(b)=={k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')},'complete bytes '+p.get('relative_path',p.get('git_blob','input')))
need(pin(W/'controls/manifest.json')['git_blob']=='fe76b50eedb971c697200213d9bb19f0296bd86e','exact frozen v2 manifest')
for row in M['files']:exact((W/row['relative_path']).read_bytes(),row)
sys.path.insert(0,str(W/'controls'))
spec=importlib.util.spec_from_file_location('source_repair',W/'controls/source_repair.py');s=importlib.util.module_from_spec(spec);spec.loader.exec_module(s)
view=s.verified_historical_source_view(C,W,exact,need)
need(C==before,'actual C not mutated by historical checks')
expected=copy.deepcopy(C);expected['targets'][0]['source']=copy.deepcopy(s.OLD)
need(view==expected,'historical view changes only one source identity')
need(C['targets'][0]['source']==s.NEW,'actual runtime still selects repaired source')
for name in ('run_pair.py','scope_authority.py','reference_gate_utility.py'):
 need((W/'controls'/name).read_bytes()==(O/'controls'/name).read_bytes(),'entire original controller component '+name)
need((W/'controls/common.py').read_text().split('def check_inputs',1)[1]==(O/'controls/common.py').read_text().split('def check_inputs',1)[1],'literal live source/object input checker')
need((W/'reference/provider131.original.py').read_bytes()==(O/'controls/provider_authority.py').read_bytes(),'literal original131 helper')
need((W/'reference/source_peer.original.py').read_bytes()==(O/'controls/source_peer.py').read_bytes(),'literal original four-source peer helper')
for name,method,rel in [('provider_authority.py','verify_provider_authority','reference/provider131.original.py'),('source_peer.py','verify_source_peers','reference/source_peer.original.py')]:
 body=(W/'controls'/name).read_text()
 need('verified_historical_source_view(C,W,exact,need)' in body and rel in body and 'original.'+method+'(historical' in body,'wrapper invokes exact verifier then literal original '+name)
need(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'review precedes successor native invocation')
result={'schema':'p196.root-next687-retry-controller-peer.v1','status':'PASS_NARROW_REPAIR_CONTROLLER_NATIVE_NOT_RUN','reviewer':'/root','controller_author':'/root/lean_environment','manifest':pin(W/'controls/manifest.json'),'context_map_computed':'d7c8d1de036852afdc9797c6d86b2e71433fabf7','source_repair_helper':pin(W/'controls/source_repair.py'),'source':s.NEW,'original_source':s.OLD,'audit':s.AUDIT,'passed':len(checks),'failed':0,'checks':checks,'assessments':['The complete185-byte two-hunk inverse and distinct41/0 repair peer bind the selected source to the original whole-source review.','The historical view is a deep copy with only the source identity restored for original metadata checks. Actual runtime C, full source checks and registration retain d83a50cc.','All four original plans,131 provider rows, other three targets and four audits are immutable; the saturated consumer has an explicit source-only repair join.','Original39998 is terminal FAILED with zero accepted targets and three NOT_RUN successors. No status or object is promoted.','Runner, scope, native gate utility, registration and shared live source/object checker are byte-identical; original authority and peer helpers are run unchanged after the bounded view is verified.'],'native_actions':0,'source_edits':0,'code':pin(Path(__file__))}
out=Path('/workspace/library-files/p196-root122-recovery/next687_retry_controller_review.json');out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'passed':len(checks),'failed':0,'code':pin(Path(__file__)),'report':pin(out)}))
