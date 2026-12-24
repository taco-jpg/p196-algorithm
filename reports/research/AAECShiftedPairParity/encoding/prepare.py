from pathlib import Path
import hashlib,json,re,shutil
ROOT=Path('/tmp/p196_aaec_shifted_parity_encoding_gate');OVER=ROOT/'overlay'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
sources=[('/tmp/p196_aligned_parity_encoding_gate_aaec22e94ece','RightAlignedParityEncoding','attempt02','13d76b17688c7ffc1617caba439d9c2280f11ec71d9bbb55ba1b031afbfd2cc1'),('/tmp/p196_aaec_shifted_non_nine_gate','RightShiftedNonNine','attempt01','74e36d9bb7cde8e13c3905d8915773b6da1a682c8653d727e4dc91ac78e6dbb1')]
known={};origins=[]
for base,name,attempt,pin in sources:
    root=Path(base);c=json.loads((root/'DEPENDENCIES.json').read_bytes());rp=root/f'overlay/verification/{name}/{attempt}/receipt.json';assert sha(rp)==pin;r=json.loads(rp.read_bytes());assert r['passed'] and all(s['exit']==s['native_returncode']==0 for s in r['steps'])
    for d in c['dependencies']:
        if d['module'] in known:
            old=known[d['module']];assert all(old[k]==d[k] for k in ['source_sha256','object_sha256','imports'])
        known[d['module']]=d
    t=next(x for x in c['targets'] if x['module'].endswith('.'+name));s=Path(t['source']);o=s.with_suffix('.olean');assert sha(s)==r['source_sha256'] and sha(o)==r['object_sha256']
    known[t['module']]={'module':t['module'],'source':str(s),'source_sha256':sha(s),'object':str(o),'object_sha256':sha(o),'imports':re.findall(r'^import (\S+)\s*$',s.read_text(),re.M)}
    origins.append({'contract':str(root/'DEPENDENCIES.json'),'contract_sha256':sha(root/'DEPENDENCIES.json'),'receipt':str(rp),'receipt_sha256':pin})
source=ROOT/'authored_sources/RightShiftedParityEncoding.lean';selected=set()
def visit(m):
    if m in selected:return
    d=known[m];selected.add(m)
    assert sha(Path(d['source']))==d['source_sha256'] and sha(Path(d['object']))==d['object_sha256']
    for q in d['imports']:
        if q.startswith('P196.'):visit(q)
for m in re.findall(r'^import (\S+)\s*$',source.read_text(),re.M):visit(m)
assert not OVER.exists();OVER.mkdir();deps=[]
for m in sorted(selected):
    d=known[m];s=OVER/Path(m.replace('.','/')).with_suffix('.lean');o=s.with_suffix('.olean');s.parent.mkdir(parents=True,exist_ok=True)
    s.symlink_to(Path(d['source']).resolve());o.symlink_to(Path(d['object']).resolve());deps.append(dict(d,source=str(s),object=str(o)))
module='P196.UniformCapGluing.RightShiftedParityEncoding';target=OVER/'P196/UniformCapGluing/RightShiftedParityEncoding.lean';shutil.copy2(source,target)
endpoints=['foldCube_sound','foldCube_cover','shiftedParityLiteral_exact','right228_high_pair_parity_clause']
contract={'schema':'p196.exact_native_consumer_dependencies.v1','dependencies':deps,'targets':[{'module':module,'source':str(target),'source_sha256':sha(source),'original_source':str(source),'dependency_modules':sorted(selected),'endpoints':['N76RightShiftedParityEncoding.'+s for s in endpoints]}],'origin':origins,'dependency_rebuilds':0,'limits':c['limits']}
(ROOT/'DEPENDENCIES.json').write_text(json.dumps(contract,indent=2,sort_keys=True)+'\n')
old=Path('/tmp/p196_aaec_zero_boundary_gate/runner.py');assert sha(old)=='622b2355a818ad669722a5450f3beb2c49a51c34e71192db70523de0429eca6e'
(ROOT/'runner.py').write_text(old.read_text().replace('/tmp/p196_aaec_zero_boundary_gate/overlay',str(OVER)))
print(json.dumps({'source_sha256':sha(source),'dependencies':len(deps),'contract_sha256':sha(ROOT/'DEPENDENCIES.json'),'runner_sha256':sha(ROOT/'runner.py'),'native_runs':0}))
