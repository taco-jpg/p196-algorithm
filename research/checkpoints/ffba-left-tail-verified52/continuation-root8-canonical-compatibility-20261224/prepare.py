"""Freeze accepted root8 objects for one reviewed frame-compatibility replay.
This preparation never invokes Lean or the official checker.
"""
from pathlib import Path
import hashlib, importlib.util, json, re

HERE = Path(__file__).resolve().parent
B = HERE.parent
W = Path('/workspace/scratch/ffba608bf883')
BASE = Path('/tmp/p196_ffba_root8_width6_4mhedflo')
ROOT9 = Path('/tmp/p196_ffba_root9_gate_jfqtpuda')
OLD = B/'root9_bridge'
AUTHOR_CLOSING = Path('/tmp/p196_root8_closing_refinement_a6e1f2_a')
TAIL = Path('/tmp/p196_root8_fifth_lkafckz3')
FRAME = 'P196.N76WidthFourExclusion.WidthFourFrames'
STD = {'propext','Classical.choice','Quot.sound'}
LEAN_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
helper_path = B/'accepted_ci_intake/reviewed_importer_4c5b.py'
assert sha(helper_path) == '4c5bbaaccbb05bf9cd2f68641aa1b53b0182e91bd2ce1c16a47c14cac3bac1d7'

def load_module(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

helper=load_module('checked_source_parser',helper_path)
imports=helper.source_imports
immutable=helper.immutable_bytes
encoded=helper.encoded
rel=lambda m,e:helper.module_path(m,e)

def evidence(label,path,expected=None):
    path=Path(path)
    h=sha(path)
    if expected is not None:assert h==expected,(label,'evidence pin')
    q=HERE/'evidence'/label
    immutable(q,path.read_bytes())
    return {'path':str(q),'sha256':h,'origin':str(path)}

def audit(a):
    assert a and all(set(x)<=STD for x in a.values()),'axiom audit'
    return a

def local_acceptance(module,source,object_path,receipt_path,expected=None,label='accepted'):
    source,object_path,receipt_path=map(Path,(source,object_path,receipt_path))
    r=json.loads(receipt_path.read_text())
    if expected is not None:assert sha(receipt_path)==expected
    hs,ho=sha(source),sha(object_path)
    assert r['module']==module and r['passed'] is True
    assert r['source_sha256']==hs and r['olean_sha256']==ho
    assert r['source_unchanged'] is True and r['axiom_audit_passed'] is True
    assert sha(r['source_snapshot'])==hs
    assert r['lean_sha256']==LEAN_SHA and r['checker_sha256']==CHECKER_SHA
    steps={s['name']:s for s in r['steps']}
    assert set(steps)=={'compile','official_kernel_replay'}
    assert all(s['exit_code']==0 for s in steps.values())
    logs=[evidence(label+'/'+module.replace('.','_')+'/'+n+'.log',s['log'],s['log_sha256']) for n,s in steps.items()]
    return {'kind':'EXACT_ORIGINAL_COMPILE_OFFICIAL_REPLAY_AND_AXIOM_PASS','receipt':evidence(label+'/'+module.replace('.','_')+'/receipt.json',receipt_path,expected),'logs':logs,'axioms':audit(r['axioms'])}

# Validate the complete already accepted canonical197 chain structurally.
# Calling these imported validation functions never launches the checker.
assert sha(OLD/'replay_bridge.py')=='e5cad3c34278715d4ff34788037af38f040d1f6b117f8848c084ff24376a1d21'
old_runner=load_module('accepted_bridge_reader',OLD/'replay_bridge.py')
old_manifest=json.loads((OLD/'manifest.json').read_text())
assert sha(OLD/'manifest.json')=='203cfbefe727c3c5284d884a7e587ec830e7dbb2e3c2d4d1fe98d182c756f122'
old_status=json.loads((OLD/'STATUS.json').read_text())
assert sha(OLD/'STATUS.json')=='904e943d0fe4721a427677d7695d7ad10e4d81cb151cb6c99fb3184d9737da74'
assert old_status['status']=='COMPLETE_EXACT_ACCEPTANCE_PLUS_OFFICIAL_FRAME_COMPATIBILITY'
assert old_status['compatibility_replay_count']==33
old_runner.verify_all(old_manifest)
chain={'original_bridge_manifest':evidence('base/bridge_manifest.json',OLD/'manifest.json'),'original_bridge_status':evidence('base/bridge_STATUS.json',OLD/'STATUS.json'),'original_bridge_replays':[]}
for m,p in old_status['completed_compatibility'].items():
    r=old_runner.read_pass(p,m,old_manifest)
    chain['original_bridge_replays'].append({'module':m,'receipt':evidence('base/bridge_replays/'+m.replace('.','_')+'/receipt.json',p['receipt'],p['receipt_sha256']),'log':evidence('base/bridge_replays/'+m.replace('.','_')+'/replay.log',r['log'],r['log_sha256'])})

base_pre=json.loads((BASE/'preflight.json').read_text())
assert sha(BASE/'preflight.json')=='c6d02428134e47b05521d1299b799e8799c1f041214a30dff5a22775349df31f'
assert len(base_pre['dependencies'])==196
assert sha(ROOT9/'preflight.json')==base_pre['accepted_prior_gate_preflight_sha256']
nine_pre=json.loads((ROOT9/'preflight.json').read_text())
assert len(nine_pre['dependencies'])==187 and len(nine_pre['new_targets'])==9
chain['root9_preflight']=evidence('base/root9_preflight.json',ROOT9/'preflight.json')
chain['width6_preflight']=evidence('base/width6_preflight.json',BASE/'preflight.json')
base_expected={m:{'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256']} for m,r in old_manifest['modules'].items()}
chain['root9_acceptance']={}
for t in nine_pre['new_targets']:
    m=t['module'];s=ROOT9/rel(m,'.lean');o=s.with_suffix('.olean')
    assert sha(s)==t['source_sha256']
    p=Path(json.loads((ROOT9/'verification'/m.replace('.','_')/'latest.json').read_text())['receipt'])
    chain['root9_acceptance'][m]=local_acceptance(m,s,o,p,label='base/root9')
    base_expected[m]={'source_sha256':sha(s),'object_sha256':sha(o)}
assert len(base_expected)==196
for r in base_pre['dependencies']:
    assert base_expected[r['module']]=={'source_sha256':r['source_sha256'],'object_sha256':r['olean_sha256']}
m='P196.UniformCapLeftTailDynamics.RootEightWidthSix'
s=BASE/rel(m,'.lean');o=s.with_suffix('.olean')
assert sha(s)=='5c22d073e2e56471bc6bb0b18e3fa3a3578ce6a3c55d48e206564afd401cab34'
p=Path(json.loads((BASE/'verification'/m.replace('.','_')/'latest.json').read_text())['receipt'])
chain['width6_acceptance']=local_acceptance(m,s,o,p,'f876ec03409d654a03396262fbd93a3b2658428c0bb1ff4529ad526bfc08f045','base/width6')
base_expected[m]={'source_sha256':sha(s),'object_sha256':sha(o)}
assert len(base_expected)==197
records={}
for m,r in base_expected.items():
    s=BASE/rel(m,'.lean');o=s.with_suffix('.olean')
    assert sha(s)==r['source_sha256'] and sha(o)==r['object_sha256'],m
    records[m]={'module':m,**r,'imports':imports(s.read_bytes()),'origin':'CANONICAL197_PREVIOUSLY_ACCEPTED','source_origin':str(s),'object_origin':str(o)}
    immutable(HERE/'lean'/rel(m,'.lean'),s.read_bytes())
    immutable(HERE/'lean'/rel(m,'.olean'),o.read_bytes())
actual={'.'.join(p.relative_to(BASE).with_suffix('').parts) for p in BASE.glob('P196/**/*.lean')}
assert actual==set(base_expected),'Canonical197 has unexpected/missing source'
assert records[FRAME]['source_sha256']=='7842663ed80001f9fa893720c91d851ad7e74b308aa07426fdc82b92bcdcb4bc'

# Recover exact author inputs without selecting active outputs by glob.
ap=AUTHOR_CLOSING/'preflight.json'
assert sha(ap)=='127e4d2d58dbdef8a7305fb09fca94002a365176b20b64465e8905036ea59c65'
ad=json.loads(ap.read_text())
author={m:{**r,'source':r['frozen_source'],'object':r['frozen_object']} for m,r in ad['dependencies'].items()}
assert len(author)==145
author_evidence={'preflight145':evidence('author/preflight145.json',ap)}
tp=W/'provenance/root8_local_gates_20261224/checkpoint.json'
assert sha(tp)=='652374d83faa597bc6e85db4996542048a7566fbd09b42579ff752910353999f'
td=json.loads(tp.read_text())
assert td['status']=='ACCEPTED_6_TARGETS' and len(td['accepted'])==6
author_evidence['tail_checkpoint']=evidence('author/tail_checkpoint.json',tp)
for r in td['accepted']:
    m='P196.UniformCapLeftTailDynamics.'+r['module']
    assert r['status']=='FULL_PASS'
    s=TAIL/rel(m,'.lean');o=s.with_suffix('.olean')
    assert sha(s)==r['source_sha256'] and sha(o)==r['object_sha256']
    if m in author:
        assert author[m]['source_sha256']==r['source_sha256'] and author[m]['object_sha256']==r['object_sha256']
    author[m]={'module':m,'source':str(s),'object':str(o),'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'imports':imports(s.read_bytes()),'receipt':r['receipt'],'receipt_sha256':r['receipt_sha256']}
post=AUTHOR_CLOSING/'postflight.json'
assert sha(post)=='ce5b001760dc3a85f5fe4eecfd4752aa03855b3b6548ab3c5d588d8aa0386236'
pd=json.loads(post.read_text())
assert pd['status']=='COMPLETE_NEW_TARGETS_STRICT_PASS'
author_evidence['closing_postflight']=evidence('author/closing_postflight.json',post)
for m,r in pd['targets'].items():
    author[m]={'module':m,'source':r['source'],'object':r['object'],'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'imports':imports(Path(r['source']).read_bytes()),'receipt':r['receipt'],'receipt_sha256':r['receipt_sha256']}
intake=B/'accepted_ci_intake/accepted_ci_intake_receipt.json'
assert sha(intake)=='cc1c0b26fce504b7014ad3c67372af2a80d468a61f1d26416458d0e20d8050c6'
ci=json.loads(intake.read_text())
cm='P196.UniformCapLeftTailDynamics.RootEightOpeningArithmetic'
cr=ci['modules'][cm]
assert cr['status']=='EXACT_ACCEPTED_CI_REUSE_IN_SEPARATE_OVERLAY'
self_record=[r for r in cr['effective_project_closure'] if r['module']==cm]
assert len(self_record)==1
sr=self_record[0]
author[cm]={'module':cm,'source':sr['source_path'],'object':sr['object_path'],'source_sha256':cr['source_sha256'],'object_sha256':cr['object_sha256'],'imports':cr['imports'],'ci':True}
author_evidence['ci_intake']=evidence('author/ci_intake.json',intake)
for m,r in author.items():
    assert sha(r['source'])==r['source_sha256'] and sha(r['object'])==r['object_sha256'],(m,'author pair')
    ai=imports(Path(r['source']).read_bytes())
    assert [i for i in ai if i.startswith('P196.')]==[i for i in r['imports'] if i.startswith('P196.')],m
    r['imports']=ai
assert author[FRAME]['source_sha256']=='99940b2a6cf8f2b5749e566831636d5972abd2850480583ab5f40466d73f7911'

def original_acceptance(m,r):
    if r.get('ci'):
        p=B/'accepted_ci_intake/evidence/arithmetic4/verification.json'
        assert sha(p)=='2608e62266f08e5e40a227929affd317137cb07b61385db7410e77c0c90e41f2'
        j=json.loads(p.read_text())
        assert j['status']=='passed' and j['errors']==[] and j['schema']==1
        assert j['toolchain']=='leanprover/lean4:v4.19.0'
        assert j['verification_script_sha256']=='825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
        assert j['source_modules_sha256'][m]==r['source_sha256']
        assert all(j['phases'][k]['status']=='passed' for k in ['rules','build','kernel_replay','axioms'])
        replay=j['phases']['kernel_replay']
        assert replay['incomplete_count']==replay['accepted_unchanged_count']==0 and replay['errors']==[]
        assert m in replay['accepted_module_keys']
        a={}
        for item in j['endpoint_audits'].values():a.update(item['observed_axioms'])
        return {'kind':'EXACT_ORIGINAL_CANONICAL_CI_ACCEPTANCE_INIT_ONLY','receipt':evidence('accepted/'+m.replace('.','_')+'/ci_receipt.json',p),'original_source_commit':j['source_commit'],'all_original_endpoint_axioms':audit(a),'intake_binding':author_evidence['ci_intake']}
    if 'receipt' in r:
        return local_acceptance(m,r['source'],r['object'],r['receipt'],r['receipt_sha256'])
    choices=[e for e in r['verified_evidence'] if e['kind']=='complete_local_receipt']
    assert len(choices)==1,(m,'expected one exact original local receipt')
    e=choices[0]
    return local_acceptance(m,r['source'],r['object'],e['path'],e['sha256'])

roots=['RootEightSmallWidths','RootEightBackward','RootEightClosingFifth','RootEightOpeningSeed','RootEightFifthDomain','RootEightFifthIntersection','Phase226NinePrefix','RootEightClosingFifthRefined','RootEightMinimumWidth','RootEightFifthRefinedIntersection']
pins={'P196.UniformCapLeftTailDynamics.'+n:author['P196.UniformCapLeftTailDynamics.'+n]['source_sha256'] for n in roots}
immutable(HERE/'requested_source_pins.json',encoded(pins))

def add_module(m):
    if m in records:return
    assert m in author,(m,'missing exact accepted author dependency')
    r=author[m]
    rec={'module':m,'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'imports':r['imports'],'origin':'EXACT_ORIGINAL_ACCEPTED_ROOT8_OBJECT','source_origin':r['source'],'object_origin':r['object'],'acceptance':original_acceptance(m,r)}
    immutable(HERE/'lean'/rel(m,'.lean'),Path(r['source']).read_bytes())
    immutable(HERE/'lean'/rel(m,'.olean'),Path(r['object']).read_bytes())
    records[m]=rec
    for dep in rec['imports']:
        if dep.startswith('P196.'):add_module(dep)

for m,h in pins.items():
    add_module(m)
    assert records[m]['source_sha256']==h

def closure(m):
    done=set();busy=set()
    def visit(n):
        assert n not in busy,('cyclic import',n)
        if n in done:return
        busy.add(n)
        for d in records[n]['imports']:
            if d.startswith('P196.'):
                assert d in records,(n,'missing import',d)
                visit(d)
            else:assert d in ['Init','Std','Lean','Lean.PrivateName'],(n,'runtime import',d)
        busy.remove(n);done.add(n)
    visit(m)
    return done

order=[];seen=set()
def topo(m):
    if m in seen:return
    seen.add(m)
    for d in records[m]['imports']:
        if d.startswith('P196.'):topo(d)
    if m not in base_expected:order.append(m)
for m in sorted(records):
    closure(m)
    topo(m)
replay=[];exact=[]
for m in order:
    sub=closure(m)
    differences=[]
    for d in sorted(sub):
        assert d in author,(m,'unbound original author dependency',d)
        old={k:author[d][k] for k in ['source_sha256','object_sha256']}
        new={k:records[d][k] for k in old}
        if old!=new:differences.append({'module':d,'author':old,'canonical':new})
    if FRAME in sub:
        assert [d['module'] for d in differences]==[FRAME],(m,'difference beyond reviewed frame',differences)
        records[m]['bridge_classification']='PENDING_OFFICIAL_REPLAY_ONLY_CHANGED_FRAME_COMPATIBILITY'
        records[m]['changed_dependencies']=differences
        replay.append(m)
    else:
        assert not differences,(m,'unexpected exact-closure mismatch',differences)
        records[m]['bridge_classification']='EXACT_ACCEPTED_NO_CHANGED_FRAME_DEPENDENCY'
        exact.append(m)
    records[m]['transitive_modules']=sorted(sub)

for m,r in records.items():
    assert sha(HERE/'lean'/rel(m,'.lean'))==r['source_sha256']
    assert sha(HERE/'lean'/rel(m,'.olean'))==r['object_sha256']
for m,r in base_expected.items():
    assert sha(BASE/rel(m,'.lean'))==r['source_sha256']
    assert sha(BASE/rel(m,'.olean'))==r['object_sha256']
migration=evidence('frame_migration_review.json',W/'provenance/offline_cloud_reviews_20261224T1125/reviews/width_four_current_main_migration_review.json','4bf0f088d90571afdbcfa453ba89103dc7ba22e42b6eddc575c60def1d46bcc7')
manifest={'schema':'p196-canonical-frame-compatibility-bridge/v1','status':'PREPARED_NOT_REPLAYED','base_root':str(BASE),'frozen_root':str(HERE/'lean'),'base_module_count':len(base_expected),'modules':records,'topological_added_modules':order,'replay_modules':replay,'exact_reuse_modules':exact,'frame_migration_review':migration,'source_pins':evidence('requested_source_pins.json',HERE/'requested_source_pins.json'),'base_acceptance_chain':chain,'author_environment_evidence':author_evidence,'author_source_object_bindings':{m:{k:r[k] for k in ['source_sha256','object_sha256','imports']} for m,r in author.items()},'preparation_script_sha256':sha(__file__),'local_compilation_performed':False,'base_module_replays_requested':False,'p196_decided':False}
immutable(HERE/'manifest.json',encoded(manifest))
print(json.dumps({'manifest':str(HERE/'manifest.json'),'sha256':sha(HERE/'manifest.json'),'base_count':len(base_expected),'total_count':len(records),'added_count':len(order),'replay_count':len(replay),'exact_reuse_count':len(exact),'replay_order':replay,'exact_reuse':exact}))
