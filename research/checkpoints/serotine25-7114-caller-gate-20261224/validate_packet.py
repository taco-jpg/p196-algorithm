"""Actual data-only checks; this script never calls a compiler or checker."""
from pathlib import Path
import ast, hashlib, json, re
import yaml

p=Path(__file__).resolve().parent
c=json.loads((p/'control.json').read_text())
b=json.loads(Path('/tmp/p196-r25-7114-data-final/before.json').read_text())
checks=[]
def check(name,ok):
    assert ok,name
    checks.append(name)
for f in ['prepare.py','run_gate.py','bootstrap_runtime.py','successor_gate.py','lean_source.py','build_control.py']:
    ast.parse((p/f).read_text());checks.append('AST '+f)
check('exact27_originals',len(b['dependencies'])==len(c['imports'])==27)
check('no_native_data_stage',b['native_invocations']==b['old_proof_compilations']==b['old_proof_replays']==0)
check('exact_source_592c',c['target']['source_sha256']=='592c39be6f0c2b41ba94677fca68772a72d5075a3d0de87e84a10d74527cfb25')
check('exact_audit_79d9',c['target']['audit_sha256']=='79d9dded5734ed2197639e43a8bb1cb7f50f6f2cce014778e2814c1a893d2724')
check('scope_1_2_3',(c['new_modules'],c['new_endpoints'],c['new_native_stages'])==(1,2,3))
check('three_context_only',len(c['compiled_cache_context_rows'])==3 and all(c['imports'][m]['original_replay_key'] is None for m in c['compiled_cache_context_rows']))
check('no_target_trace',not any(m==c['target']['module'] for m in c['imports']))
y=yaml.load((p/'workflow.candidate.yml').read_text(),Loader=yaml.BaseLoader)
check('same_root_route',y['on']['push']['branches']==[c['authorized_branch']])
check('fixed_workflow_control',y['jobs']['verify']['env']['CONTROL_SHA256']==hashlib.sha256((p/'control.json').read_bytes()).hexdigest())
check('only_root_concurrency',y['concurrency']['group']=='p196-r10-prior10-frozen-nine' and y['concurrency']['cancel-in-progress']=='false')
check('read_only_workflow_permissions',y['permissions']=={'contents':'read'})
check('two_fulltype_and_predicate_examples',len(re.findall(r'^example\b',(p/'audits/ImportedAudit.lean.txt').read_text(),re.M))==3)
check('two_axiom_requests',len(re.findall(r'^#print axioms ',(p/'audits/ImportedAudit.lean.txt').read_text(),re.M))==2)
for m,row in b['dependencies'].items():
    check('old_pair '+m,row['source_sha256']==c['imports'][m]['source']['sha256'] and row['object_sha256']==c['imports'][m]['object']['sha256'])
r={'status':'DATA_ONLY_PREPARATION_AND_STATIC_CONTROLS_PASS','assertions':len(checks),'checks':checks,
   'control_sha256':hashlib.sha256((p/'control.json').read_bytes()).hexdigest(),'native_invocations':0,
   'data_preparation_command':'python prepare.py --repo /tmp/p196-r25-recovery/repo --packet '+str(p)+' --output /tmp/p196-r25-7114-data-final --expected-control '+hashlib.sha256((p/'control.json').read_bytes()).hexdigest()+' --local-originals '+str(p/'local-originals.json'),
   'validation_command':'python '+str(p/'validate_packet.py'),
   'original_r94_transport_note':'Local validation reads the genuine Actions ZIP; CI restores the pinned permanent tar wrapping and rechecks every selected member.'}
(p/'local-data-validation.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'status':r['status'],'assertions':len(checks),'control_sha256':r['control_sha256'],'native_invocations':0}))
