from pathlib import Path
import hashlib,json,re,shutil
ROOT=Path('/tmp/p196_aaec_shifted_non_nine_gate');OVER=ROOT/'overlay'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
parent=Path('/tmp/p196_aligned_parity_encoding_gate_aaec22e94ece/DEPENDENCIES.json')
data=json.loads(parent.read_bytes());known={d['module']:d for d in data['dependencies']}
source=ROOT/'authored_sources/RightShiftedNonNine.lean'
imports=['P196.UniformCapGluing.RightAlignedParity','P196.UniformCapGluing.RightSpatialFifthCoherence']
assert re.findall(r'^import (\S+)\s*$',source.read_text(),re.M)==imports
selected=set()
def visit(m):
    if m in selected:return
    d=known[m];selected.add(m)
    assert sha(Path(d['source']))==d['source_sha256'] and sha(Path(d['object']))==d['object_sha256']
    for q in d['imports']:
        if q.startswith('P196.'):visit(q)
for m in imports:visit(m)
assert not OVER.exists();OVER.mkdir()
deps=[]
for m in sorted(selected):
    d=known[m];s=OVER/Path(m.replace('.','/')).with_suffix('.lean');o=s.with_suffix('.olean');s.parent.mkdir(parents=True,exist_ok=True)
    s.symlink_to(Path(d['source']).resolve());o.symlink_to(Path(d['object']).resolve())
    deps.append(dict(d,source=str(s),object=str(o)))
module='P196.UniformCapGluing.RightShiftedNonNine';target=OVER/'P196/UniformCapGluing/RightShiftedNonNine.lean';shutil.copy2(source,target)
contract={'schema':'p196.exact_native_consumer_dependencies.v1','dependencies':deps,'targets':[{'module':module,'source':str(target),'source_sha256':sha(source),'original_source':str(source),'dependency_modules':sorted(selected),'endpoints':['N76RightShiftedNonNine.physical_shifted_non_nine','N76RightShiftedNonNine.right228_high_non_nine_pair']}],'origin':{'accepted_contract':str(parent),'accepted_contract_sha256':sha(parent),'accepted_parity_source_sha256':'3e5c3dcc391040b5b60ed8ea8269307264fc66d2c7254fc066dd013b934c66a3','prior_acceptance_commit':'50937d72ef5b69eaceabb67e3cf67aab6d118b58'},'dependency_rebuilds':0,'limits':data['limits']}
(ROOT/'DEPENDENCIES.json').write_text(json.dumps(contract,indent=2,sort_keys=True)+'\n')
old=Path('/tmp/p196_aaec_zero_boundary_gate/runner.py');assert sha(old)=='622b2355a818ad669722a5450f3beb2c49a51c34e71192db70523de0429eca6e'
runner=old.read_text().replace('/tmp/p196_aaec_zero_boundary_gate/overlay',str(OVER));(ROOT/'runner.py').write_text(runner)
print(json.dumps({'module':module,'source_sha256':sha(source),'dependencies':len(deps),'contract_sha256':sha(ROOT/'DEPENDENCIES.json'),'runner_sha256':sha(ROOT/'runner.py'),'native_runs':0}))
