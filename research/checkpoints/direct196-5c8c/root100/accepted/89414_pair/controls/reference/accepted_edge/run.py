#!/usr/bin/env python3
"""Root-only new BSixNineEdgeReturn; the established four native gate bodies/limits."""
from pathlib import Path
import fcntl,hashlib,importlib.util,json,os,re,sys
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent;R=W/'stage';M=W/'manifest.json'
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(Path(p).read_bytes()))
def norm(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
assert len(sys.argv)==2 and dig(M.read_bytes())['sha256']==sys.argv[1]
manifest=json.loads(M.read_bytes());C=json.loads((W/'config.json').read_bytes())
assert os.sched_getaffinity(0)=={7},'Root CPU7 lane required'
assert C['provider_count']==132 and C['full_theorems']==3 and C['predicates']==3
assert C['seconds_per_action']==1200 and C['address_space_bytes']==8589934592 and C['threads']==1
assert C['allowed_axioms']==['propext','Classical.choice','Quot.sound']
assert manifest['peer_status']=='COMPLETE_INDEPENDENT_SOURCE_REVIEW_NO_FINDINGS'
assert manifest['source']==C['source'] and manifest['audit']==C['audit']
def frozen():
 for e in manifest['files']:
  p=Path(e['path']);assert p.is_file() and not p.is_symlink() and dig(p.read_bytes())==norm(e),str(p)
 assert pin(Path(C['compiler']['path']))==C['compiler']
 assert pin(Path(C['checker']['path']))==C['checker']
def inputs(allow_new_object=False):
 frozen()
 for p in C['providers']:
  for kind in ('source','object'):assert pin(Path(p[kind]['path']))==p[kind]
 expected={Path(p['object']['path']) for p in C['providers']}
 if allow_new_object and obj.exists():expected.add(obj)
 assert set((R/'lib').rglob('*.olean'))==expected
 expected_sources={Path(p['source']['path']) for p in C['providers']}|{src}
 assert set((R/'sources').rglob('*.lean'))==expected_sources
 assert pin(src)==C['source'] and pin(audit)==C['audit']
name=C['module'];src=Path(C['source']['path']);audit=Path(C['audit']['path'])
obj=R/'lib'/(name.replace('.','/')+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
lock=(W.parent/'native_lane.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX)
inputs();assert not obj.exists() and not (R/'attempts').exists() and not (R/'accepted.json').exists()
assert pin(W/'reference_gate_utility.py')['sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
spec=importlib.util.spec_from_file_location('unchanged_gate_utility',W/'reference_gate_utility.py')
u=importlib.util.module_from_spec(spec);spec.loader.exec_module(u)
assert u.ALLOWED_AXIOMS==set(C['allowed_axioms'])
O=R/'attempts'/name.rsplit('.',1)[1]/'attempt01';O.mkdir(parents=True,exist_ok=False)
(O/'selected_source.lean').write_bytes(src.read_bytes());(O/'selected_audit.lean').write_bytes(audit.read_bytes())
env=dict(os.environ)
for key in list(env):
 if key.startswith(('GIT_','GITHUB_','ACTIONS_')) or key in ('GH_TOKEN','PYTHONPATH','PYTHONHOME','LEAN_PATH','LEAN_SYSROOT'):env.pop(key,None)
L=Path(C['compiler']['path']);K=Path(C['checker']['path'])
env.update(LEAN_NUM_THREADS='1',LEAN_PATH=str(R/'lib'),LEAN_SYSROOT=str(L.parent.parent),PYTHONNOUSERSITE='1',PYTHONDONTWRITEBYTECODE='1',ELAN_TOOLCHAIN=C['toolchain'])
env['PATH']=str(L.parent)+':'+env.get('PATH','')
endpoints=C['endpoints'];receipt=dict(schema='p196.six-nine-edge.native.v1',status='RUNNING',module=name,source=pin(src),audit=pin(audit),
 control_manifest=pin(M),config=pin(W/'config.json'),compiler=C['compiler'],checker=C['checker'],endpoints=endpoints,actions=[],
 full_theorem_assertions=3,predicate_signatures=3,predicate_body_audits=3,axiom_endpoint_count=6,provider_count=132,
 accepted_dependency_compilation=False,accepted_dependency_replay=False,p196_status='UNDECIDED',native_lock=str(W.parent/'native_lane.lock'))
def save():u.atomic(O/'outcome.json',receipt)
def action(n,args):
 inputs(True);a=u.run(n,args,O,env,R/'sources',wall=1200);receipt['actions'].append(a);save()
 assert a['status']=='passed' and a['exit_code']==0 and not a['wall_timeout'],(n,a['log'])
 return Path(a['log']).read_text()
save()
try:
 text=action('strict-build',[str(L),'-j1','-DwarningAsError=true','-o',str(obj),str(src)])
 receipt['axioms']=u.audit_axioms(text,endpoints);receipt['object']=pin(obj);save()
 action('official-same-object-replay',[str(K),name])
 simple=O/'ImportedAudit.lean';simple.write_text('import '+name+'\n'+''.join('#print axioms '+e+'\n' for e in endpoints))
 assert u.audit_axioms(action('imported-axiom-audit',[str(L),'-j1','-DwarningAsError=true',str(simple)]),endpoints)==receipt['axioms']
 assert u.audit_axioms(action('full-type-audit',[str(L),'-j1','-DwarningAsError=true',str(O/'selected_audit.lean')]),endpoints)==receipt['axioms']
 assert pin(obj)==receipt['object'];inputs(True)
 receipt.update(status='SCOPED_RESEARCH_ACCEPTANCE',all_actions=4,completed_utc=u.utc());save()
 u.atomic(R/'accepted.json',{name:{k:receipt[k] for k in ('source','audit','object','axioms','full_theorem_assertions','predicate_signatures','predicate_body_audits','axiom_endpoint_count')}})
 u.atomic(R/'completion.json',dict(status='SCOPED_RESEARCH_ACCEPTANCE',targets=[name],full_theorem_assertions=3,predicate_signatures=3,predicate_body_audits=3,axiom_endpoints=6,successful_proof_actions=4,
  outcome=pin(O/'outcome.json'),accepted_registry=pin(R/'accepted.json'),accepted_dependency_compilations=0,accepted_dependency_replays=0,p196_status='UNDECIDED'))
except BaseException as e:
 receipt.update(status='FAILED_PRESERVED',error=repr(e),completed_utc=u.utc());save();raise
print(json.dumps(dict(status=receipt['status'],outcome=pin(O/'outcome.json'),object=receipt['object']),indent=2))
