"""Exercise the pure authority adapter on the owned evidence without preparing a stage."""
from pathlib import Path
import ast,copy,hashlib,json
ROOT=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root101-six-fourteen-fifteen-native-v1')
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
reads=[]
def read(p):
    p=Path(p)
    if p.suffix=='.olean':raise RuntimeError('object-byte read is outside this helper test')
    reads.append(str(p));return p.read_bytes()
def pin(p):return dict(path=str(p),**dig(read(p)))
def rec(p):return dict(relative_path=str(p.relative_to(W)),**dig(read(p)))
def load(p):return json.loads(read(p))
checks=[]
def need(ok,message):
    checks.append(dict(pass_=bool(ok),message=message))
    if not ok:raise RuntimeError(message)
def exact(b,p):need(dig(b)=={k:p.get(k,p.get('blob')) for k in ('bytes','sha256','git_blob')},'exact complete byte identity')
def sha(p):return hashlib.sha256(read(p)).hexdigest()
source=read(ROOT/'provider_authority.py');ast.parse(source)
ns={'__file__':str(ROOT/'provider_authority.py'),'__name__':'pure99_test'}
exec(compile(source,str(ROOT/'provider_authority.py'),'exec'),ns)
old=load(W/'input/inherited61414/controls/config.json')
author=load(W/'input/source_packet/dependency_plan.json')
C={k:copy.deepcopy(old[k]) for k in ('runtime','limits','allowed_axioms','original_runtime_manifest','runtime_paths')}
C['provider_authority']=dict(inherited_root='input/inherited61414',inherited_helpers=[rec(W/'input/inherited61414/controls/subset_authority.py')],exact_parent_roots={'61414':'input/accepted61414','1518':'input/accepted1518'},accepted_dependency_rebuilds=0,accepted_dependency_replays=0)
C['historical_boundaries']=dict(original84=84,additional_historical=13,additional_scoped_parents=2,original_historical_gate_count=3,historical_wall_seconds=1210,historical_fourth_gate_imputed=False,canonical_adoption_imputed=False)
C['retained_acceptances']={}
for tag,module,_,_ in ns['PARENTS']:
    D=W/('input/accepted'+tag);attempt=D/'stage/attempts'/module.rsplit('.',1)[1]/'attempt01';o=load(attempt/'outcome.json');row=author['providers'][module]
    C['retained_acceptances'][module]=dict(files=[rec(p) for p in sorted(D.rglob('*')) if p.is_file()],outcome=rec(attempt/'outcome.json'),registry=rec(D/'stage/accepted.json'),completion=rec(D/'stage/completion.json'),audit=row['audit'],source=row['source'],object=row['object'],contract=rec(D/'controls/config.json'),manifest=rec(D/'controls/manifest.json'),actions=[dict(record=rec(attempt/(a['name']+'.json')),log=rec(attempt/(a['name']+'.log'))) for a in o['actions']])
P={k:copy.deepcopy(author[k]) for k in ('providers','runtime','limits','allowed_axioms')}
result=ns['verify_provider_authority'](C,P,W,W/'stage',Path(C['runtime_paths']['compiler']),Path(C['runtime_paths']['checker']),exact,need,sha,pin)
passed=len(checks)
negative=[]
for name,mutate in [
 ('historical gate upgrade',lambda c,p:c['historical_boundaries'].__setitem__('historical_fourth_gate_imputed',True)),
 ('provider replay authority',lambda c,p:c['provider_authority'].__setitem__('accepted_dependency_replays',1)),
 ('dropped parent',lambda c,p:p['providers'].pop('P196.Direct196Overflow.BFifteenEightFamilyReturn')),
 ('altered inherited source tuple',lambda c,p:p['providers']['P196.Agent104P620Witness.PrefixCertificate']['source'].__setitem__('sha256','0'*64))]:
    c,p=copy.deepcopy(C),copy.deepcopy(P);mutate(c,p)
    try:
        ns['verify_provider_authority'](c,p,W,W/'stage',Path(c['runtime_paths']['compiler']),Path(c['runtime_paths']['checker']),exact,need,sha,pin)
    except RuntimeError as error:negative.append(dict(name=name,rejected=True,reason=str(error)))
    else:raise AssertionError('negative case accepted '+name)
report=dict(status='PASS_PURE_METADATA_AUTHORITY_CHECKS_NO_NATIVE',positive_need_checks=passed,positive_failures=0,negative_cases=negative,helper=pin(ROOT/'provider_authority.py'),literal_inherited_helper=pin(W/'input/inherited61414/controls/subset_authority.py'),result=result,scope='Contract-shaped fixture uses existing owned evidence. Main preparation/config/stage/controls were not executed or modified.',native_actions=0,provider_object_reads=0,provider_rebuilds=0,provider_replays=0,source_author_participation_disclosed=True)
(ROOT/'checks.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
