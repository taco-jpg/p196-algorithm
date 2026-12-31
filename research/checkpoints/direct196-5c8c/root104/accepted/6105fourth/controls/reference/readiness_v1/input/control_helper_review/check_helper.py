"""Exercise only pure metadata authority, using an isolated owned text fixture."""
from pathlib import Path
from types import ModuleType
import copy,hashlib,json,sys,traceback
sys.dont_write_bytecode=True
D=Path(__file__).resolve().parent;F=D/'fixture'
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
I=B/'root101-thirteen-zero-eleven-native-v1'
A=Path('/workspace/library-files/p196-root102-six-ten-five-fourth-source-5c8c105226cc')
TARGET='P196.Direct196Overflow.BSixTenFiveFourthReturn'
PARENTS={'13011':I,'352':B/'root102-three-five-two-bound-native-v1'}
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(Path(p).read_bytes()))
def rec(p):return dict(relative_path=str(p.relative_to(F)),**dig(p.read_bytes()))
def normal(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def write(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 assert not p.is_symlink()
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def js(p,v):write(p,(json.dumps(v,indent=2)+'\n').encode())
def cp(a,b):assert a.is_file() and not a.is_symlink();write(b,a.read_bytes())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
cp(A/'dependency_plan.json',F/'input/source_packet/dependency_plan.json')
for p in (I/'input').rglob('*'):
 if p.is_file():
  assert p.suffix!='.olean';cp(p,F/'input/inherited13011'/p.relative_to(I))
for name in ('config.json','manifest.json','provider_authority.py','portable_authority.py','baseline120_authority.py'):
 cp(I/'controls'/name,F/'input/inherited13011/controls'/name)
frozen=json.loads((A/'dependency_plan.json').read_bytes())
oldC=json.loads((I/'controls/config.json').read_bytes())
P={k:copy.deepcopy(oldC[k]) for k in ('runtime','limits','allowed_axioms')}
P['providers']=copy.deepcopy(frozen['accepted_providers'])
C={k:copy.deepcopy(oldC[k]) for k in ('runtime','limits','allowed_axioms','runtime_paths','runtime_manifest','original_runtime_manifest')}
C.update(accepted_proof_replays=0,targets=[frozen['target']],retained_acceptances={},provider_authority=dict(inherited_root='input/inherited13011',inherited_helpers=[rec(F/'input/inherited13011/controls'/n) for n in ('provider_authority.py','portable_authority.py','baseline120_authority.py')],exact_parent_roots={tag:'input/accepted'+tag for tag in PARENTS},pending_join_path='input/pending_parent_acceptance_join.json',accepted_dependency_rebuilds=0,accepted_dependency_replays=0))
joins={}
for tag,root in PARENTS.items():
 reg=json.loads((root/'stage/accepted.json').read_bytes());assert len(reg)==1
 n=next(iter(reg));rr=reg[n];outcome=Path(rr['outcome']);o=json.loads(outcome.read_bytes());pc=json.loads((root/'controls/config.json').read_bytes())
 dest=F/('input/accepted'+tag)
 paths={'controls/config.json','controls/manifest.json','input/providers.json','input/runtime_readiness.json','stage/accepted.json','stage/completion.json','stage/restoration.json','controls/'+Path(o['runner']['path']).name,pc['targets'][0]['source_path'],pc['targets'][0]['audit_path']}
 paths.update(str(p.relative_to(root)) for p in outcome.parent.iterdir() if p.is_file() and p.suffix!='.olean')
 for rel in sorted(paths):cp(root/rel,dest/rel)
 selected=copy.deepcopy(frozen['pending_parents'][n]);selected.update(status='EXACT_SCOPED_RESEARCH_ACCEPTANCE_ADDED_AFTER_SOURCE_FREEZE',object=rr['object'],original_accepted_record=rr,evidence=dict(outcome=pin(outcome),registry=pin(root/'stage/accepted.json'),completion=pin(root/'stage/completion.json'),original_actions=[{k:x[k] for k in ('name','exit_code','status','log_sha256')} for x in o['actions']]))
 P['providers'][n]=selected
 joins[n]=dict(original_row=frozen['pending_parents'][n],selected_row=selected)
 attempt=dest/outcome.parent.relative_to(root)
 C['retained_acceptances'][n]=dict(**joins[n],files=[rec(p) for p in sorted(dest.rglob('*')) if p.is_file()],outcome=rec(attempt/'outcome.json'),registry=rec(dest/'stage/accepted.json'),completion=rec(dest/'stage/completion.json'),audit=rr['audit'],actions=[dict(record=rec(attempt/(x['name']+'.json')),log=rec(attempt/(x['name']+'.log'))) for x in o['actions']])
js(F/'input/pending_parent_acceptance_join.json',joins)
js(F/'fixture_config.json',C);js(F/'fixture_providers.json',P)
helper=ModuleType('_fixture6105_authority');helper.__file__=str(D/'provider_authority.py')
exec(compile((D/'provider_authority.py').read_bytes(),helper.__file__,'exec'),helper.__dict__)
checks=[]
def need(ok,label):
 checks.append(dict(check=label,passed=bool(ok)))
 if not ok:raise RuntimeError(label)
def exact(raw,e):need(dig(raw)==normal(e),'complete fixture metadata identity')
def run(c,p,req):return helper.verify_provider_authority(c,p,F,F/'unused_stage',Path(c['runtime_paths']['compiler']),Path(c['runtime_paths']['checker']),lambda b,e:req(dig(b)==normal(e),'whole metadata identity'),req,sha,pin)
error=None;result=None
try:result=run(C,P,need)
except BaseException:error=traceback.format_exc()
negatives=[]
if error is None:
 def reject(ok,label):
  if not ok:raise RuntimeError(label)
 for label in ('frozen130_import_changed','original_pending_row_changed','selected_actual_object_changed','provider_replay_enabled'):
  c=copy.deepcopy(C);p=copy.deepcopy(P)
  if label=='frozen130_import_changed':p['providers'][next(iter(frozen['accepted_providers']))]['imports'].append('Unowned.Supplier')
  elif label=='original_pending_row_changed':c['retained_acceptances']['P196.Direct196Overflow.BThirteenZeroElevenReturn']['original_row']['status']='REWRITTEN'
  elif label=='selected_actual_object_changed':p['providers']['P196.Direct196Overflow.BThreeFiveTwoFourthBound']['object']['sha256']='0'*64
  else:c['provider_authority']['accepted_dependency_replays']=1
  caught=None
  try:run(c,p,reject)
  except (RuntimeError,ValueError) as e:caught=str(e)
  negatives.append(dict(case=label,rejected=caught is not None,reason=caught))
  if caught is None:error='Negative fixture was not rejected: '+label
inventory=[rec(p) for p in sorted(F.rglob('*')) if p.is_file()]
report=dict(schema='p196.6105fourth.authority-helper-check.v1',status='PASS_READONLY_METADATA' if error is None else 'FAILED_PREPARATION',helper=pin(D/'provider_authority.py'),passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,result=result,negative_fixtures=negatives,fixture_inventory=inventory,fixture_config=rec(F/'fixture_config.json'),fixture_providers=rec(F/'fixture_providers.json'),native_actions=0,provider_object_reads=0,provider_rebuilds=0,provider_replays=0,object_restorations=0,compiler_checker_execution=0)
(D/'checks.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('checks','fixture_inventory','result')},indent=2))
if error:raise SystemExit(1)
