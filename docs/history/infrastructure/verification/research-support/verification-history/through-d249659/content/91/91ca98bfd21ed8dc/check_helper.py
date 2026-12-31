"""Exercise the pure subset adapter on exact saved metadata; forbid object reads."""
from pathlib import Path
import copy,hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
D=Path(__file__).resolve().parent
OLD=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root101-six-fourteen-fifteen-native-v1')
SOURCE=Path('/workspace/library-files/p196-root104-three-seven-seven-nine-source-5c8c105226cc/dependency_plan.json')
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def pin(p):return dict(path=str(p),**dig(Path(p).read_bytes()))
def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
(D/'input').mkdir(exist_ok=True)
selected=D/'input/dependency_plan.json'
if not selected.exists():selected.write_bytes(SOURCE.read_bytes())
assert selected.read_bytes()==SOURCE.read_bytes()
spec=importlib.util.spec_from_file_location('pure_subset98',D/'subset98_authority.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
plan=json.loads(selected.read_bytes());C=json.loads((OLD/'controls/config.json').read_bytes());P=json.loads((OLD/'input/providers.json').read_bytes())
C=copy.deepcopy(C);P=copy.deepcopy(P);C['targets']=[plan['target']];P['providers']=plan['providers'];P['topological_order']=plan['topological_order'][:-1]
references={r['relative_path']:dict(relative_path=r['relative_path'],**normal(r)) for r in C['authority_inputs']}
for key,relative in [('config','controls/config.json'),('manifest','controls/manifest.json'),('helper','controls/provider_authority.py')]:references[relative]=dict(relative_path=relative,**mod.ANCHORS[key])
referencefile=D/'input/original99_reference.json';referencefile.write_text(json.dumps(dict(original_root=str(OLD),files=[references[n] for n in sorted(references)]),indent=2)+'\n')
C['provider_authority']=dict(original_root=str(OLD),**{'original_'+k:v for k,v in mod.ANCHORS.items() if k!='plan'},original_reference_inventory=dict(relative_path='input/original99_reference.json',**dig(referencefile.read_bytes())),selected_plan=dict(relative_path='input/dependency_plan.json',**mod.ANCHORS['plan']),accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
C['historical_boundaries']['additional_scoped_parents']=1
C['retained_acceptances']={'P196.Direct196Overflow.BSixFourteenFourteenReturn':C['retained_acceptances']['P196.Direct196Overflow.BSixFourteenFourteenReturn']}
checks=[];read_paths=set();original_read=Path.read_bytes
def need(ok,msg):
 checks.append(dict(check=msg,passed=bool(ok)))
 if not ok:raise AssertionError(msg)
def exact(b,p):need(dig(b)==dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob'))),'complete bytes/SHA/Git identity')
def read_guard(p):
 if str(p).endswith('.olean'):raise AssertionError('provider object access forbidden '+str(p))
 read_paths.add(str(p));return original_read(p)
Path.read_bytes=read_guard
try:
 result=mod.verify_provider_authority(C,P,D,OLD/'stage',Path(C['runtime_paths']['compiler']),Path(C['runtime_paths']['checker']),exact,need,lambda p:dig(Path(p).read_bytes())['sha256'],pin)
finally:Path.read_bytes=original_read
assert all(x['passed'] for x in checks)
negatives=[]
for tag,change in [('extra_provider',lambda q:q['providers'].update({'Bogus':{}})),('changed_whole_record',lambda q:q['providers'][next(iter(q['providers']))].update({'unauthorized_note':'changed'}))]:
 q=copy.deepcopy(P);change(q)
 try:mod.verify_provider_authority(C,q,D,OLD/'stage',Path(C['runtime_paths']['compiler']),Path(C['runtime_paths']['checker']),lambda b,p:None,lambda ok,msg:(_ for _ in ()).throw(AssertionError(msg)) if not ok else None,lambda p:dig(Path(p).read_bytes())['sha256'],pin)
 except AssertionError as e:negatives.append(dict(case=tag,rejected=True,message=str(e)))
 else:raise AssertionError('bad provider selection accepted')
report=dict(schema='p196.3779.literal98-helper-checks.v1',status='PASS_READ_ONLY_AUTHORITY_METADATA',passed=len(checks),failed=0,checks=checks,result=result,negative_cases=negatives,object_reads=0,native_actions=0,provider_replays=0,source_helper=pin(D/'subset98_authority.py'),original_manifest=pin(OLD/'controls/manifest.json'),original_helper=pin(OLD/'controls/provider_authority.py'),selected_plan=pin(selected),consumed_metadata=[pin(Path(p)) for p in sorted(read_paths)])
(D/'checks.json').write_text(json.dumps(report,indent=2)+'\n')
(D/'configuration_contract.json').write_text(json.dumps(C['provider_authority'],indent=2)+'\n')
print(json.dumps(dict(status=report['status'],passed=len(checks),failed=0,negative_rejections=len(negatives),metadata_files=len(read_paths),helper=pin(D/'subset98_authority.py')),indent=2))
