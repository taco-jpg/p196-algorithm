from pathlib import Path
import json,hashlib,shutil,re,os
old=Path('/dev/shm/p196_2fda_native149/recovered158-orbit-nine-eighteen-local')
dur=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-firsthit159-research')
base=Path('/dev/shm/p196_2fda_native149/recovered159-orbit-fourth-counterexample')
module='P196.GenericLowGrowthFourthCounterexample'
def pin(b):
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(p,x): p.write_text(json.dumps(x,indent=2)+'\n')
assert not base.exists()
base.mkdir()
for name in ['sources','lib','accepted/sources','reports']: (base/name).mkdir(parents=True,exist_ok=True)
prior=json.loads((old/'reports/import-closure.json').read_text())
rows=[]
for row in prior['rows'][:4]:
    body=Path(row['source_path']).read_bytes();obj=Path(row['object_path']).read_bytes()
    assert pin(body)==row['source'] and pin(obj)==row['object']
    sp=base/'accepted/sources'/(row['module'].replace('.','/')+'.lean')
    op=base/'lib'/(row['module'].replace('.','/')+'.olean')
    sp.parent.mkdir(parents=True,exist_ok=True);op.parent.mkdir(parents=True,exist_ok=True)
    sp.write_bytes(body);op.write_bytes(obj);sp.chmod(0o444);op.chmod(0o444)
    rows.append({'module':row['module'],'source':row['source'],'object':row['object'],'imports':row['imports'],'source_path':str(sp),'object_path':str(op),'reused_source_path':row['source_path'],'reused_object_path':row['object_path']})
source=(dur/'GenericLowGrowthFourthCounterexample.lean').read_bytes()
sp=base/'sources'/(module.replace('.','/')+'.lean');sp.parent.mkdir(parents=True,exist_ok=True);sp.write_bytes(source)
endpoints=['GenericLowGrowthFourthCounterexample.'+n for n in re.findall(r'^theorem (\w+)',source.decode(),re.M)]
assert len(endpoints)==7
driver=(old/'run_gate.py').read_text()
old_driver=driver
driver=driver.replace("MODULE='P196.Actual196OneGrowthFirstHitNineEighteen'","MODULE='P196.GenericLowGrowthFourthCounterexample'")
driver=driver.replace('p196.orbit.global-k1-nine-eighteen.strict-plan.v1','p196.orbit.generic-fourth-counterexample.strict-plan.v1')
driver=driver.replace('p196.orbit.global-k1-nine-eighteen.strict-result.v1','p196.orbit.generic-fourth-counterexample.strict-result.v1')
(base/'run_gate.py').write_text(driver)
cl={'schema':'p196.GenericFourthCounterexample159.ExactFourParentClosure.v1','status':'PREPARED_NOT_EXECUTED','author':'/root/orbit_route','module':module,'candidate_source':pin(source),'candidate_imports':['P196.Actual196OneGrowthFirstHitWord'],'candidate_object':None,'rows':rows,'project_edges':[[r['module'],d] for r in rows for d in r['imports'] if d.startswith('P196.')]+[[module,'P196.Actual196OneGrowthFirstHitWord']],'standard_edges':[[r['module'],d] for r in rows for d in r['imports'] if not d.startswith('P196.')],'expected_input_pairs':4,'expected_input_members':8,'nodes_with_candidate':5,'source_bytes':sum(r['source']['bytes'] for r in rows),'object_bytes':sum(r['object']['bytes'] for r in rows),'compiler':prior['compiler'],'checker':prior['checker'],'limits':prior['limits'],'toolchain':prior.get('toolchain','leanprover/lean4:v4.19.0'),'endpoints':endpoints,'driver':pin(driver.encode()),'prior_driver':pin(old_driver.encode()),'driver_changes':['candidate module literal','plan schema literal','result schema literal'],'reused_closure':pin((old/'reports/import-closure.json').read_bytes()),'arithmetic_only_preparation':{'blob':'6526ae51f313f56f768c4577c043b38d6e03e1d3','sha256':'f0f2ac9e1504b1514b681d94758b1f87027d59b1afcc9d0dc4f2d98bb708823a','bytes':3626},'scope':['Exact supplied seed99300070 only; no enumeration.','Disproves generic fourth-coefficient claim; zero actual196 membership or first-hit credit.','FirstHitSegment hardcodes orbit196 and is not instantiated for this unrelated seed.','Kernel decide only; no native_decide.','Reuse four exact existing source/object pairs without parent proof or codec operations.'],'accepted_rebuilds':0,'historical_proof_replays':0,'parent_codecs':0,'current_peer':None,'canonical_adoption':None}
assert len(cl['project_edges'])==4 and len(cl['standard_edges'])==1
save(base/'reports/import-closure.json',cl)
save(base/'reports/current-endpoints.json',endpoints)
hist={'schema':'p196.GenericFourthCounterexample159.DriverDerivative.v1','prior_driver':pin(old_driver.encode()),'current_driver':pin(driver.encode()),'edits':[{'old':"MODULE='P196.Actual196OneGrowthFirstHitNineEighteen'",'new':"MODULE='P196.GenericLowGrowthFourthCounterexample'"},{'old':'p196.orbit.global-k1-nine-eighteen.strict-plan.v1','new':'p196.orbit.generic-fourth-counterexample.strict-plan.v1'},{'old':'p196.orbit.global-k1-nine-eighteen.strict-result.v1','new':'p196.orbit.generic-fourth-counterexample.strict-result.v1'}],'full_prior':old_driver,'full_current':driver}
recovered=driver
for e in reversed(hist['edits']): assert recovered.count(e['new'])==1;recovered=recovered.replace(e['new'],e['old'])
assert recovered==old_driver
save(base/'reports/driver-derivative.json',hist)
for file in ['run_gate.py','reports/import-closure.json','reports/current-endpoints.json','reports/driver-derivative.json']:
    target=dur/file;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes((base/file).read_bytes())
print(json.dumps({'root':str(base),'source':pin(source),'driver':pin(driver.encode()),'closure':pin((base/'reports/import-closure.json').read_bytes()),'parents':4,'endpoints':7}))
