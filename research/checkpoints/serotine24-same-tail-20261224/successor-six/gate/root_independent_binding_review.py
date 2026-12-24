from pathlib import Path
import ast,hashlib,importlib.util,json,subprocess,os
r=Path('evidence/successor6_gate')
base=Path('evidence/hosted_v2_run_51672746052/snapshot/gate/native_gate.py')
if not base.exists():
 choices=[p for p in Path('evidence/hosted_v2_run_51672746052/snapshot/gate').glob('*.py') if hashlib.sha256(p.read_bytes()).hexdigest()=='d97263d569355c8d49eada20c32352dc18d24490618bdac5c15f9a6fb6e743b6']
 assert len(choices)==1; base=choices[0]
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def functions(p):
 s=p.read_text();ls=s.splitlines(keepends=True)
 return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
old,new=functions(base),functions(r/'gate.py')
request=read(r/'review_request.json')
assert sha(base)==request['identities']['baseline_engine_sha256']
assert sha(r/'gate.py')==request['identities']['controller_sha256']=='a74f456840e3226a4335d2d49db52d322e8c0ca82d8434e168b0cd76cb9d0f35'
changed=sorted(k for k in old.keys()&new.keys() if old[k]!=new[k])
assert changed==sorted(request['changed_functions'])
assert sorted(old.keys()-new.keys())==sorted(request['removed_functions'])
assert sorted(new.keys()-old.keys())==['verify_certificate']
assert len(request['critical_functions_byte_identical'])==22
assert all(old[k]==new[k] for k in request['critical_functions_byte_identical'])
dep=read(r/'dependencies.json');inp=read(r/'input_manifest.json');asm=read(r/'source_manifest.json')
prior=read(dep['prior_input_manifest']['path'])
a={x['module']:x for x in dep['accepted_imports']};b={x['module']:x for x in prior['imports']}
assert len(a)==156 and len(b)==155 and set(a)==set(b)|{dep['accepted_certificate']['module']}
for k in b:
 for f in ['source_sha256','object_sha256','imports']:assert a[k][f]==b[k][f]
for x in inp['imports']:
 for f in ['source_sha256','object_sha256','imports']:assert x[f]==a[x['module']][f]
seen=set()
def visit(k):
 if k in seen:return
 assert k in a,k
 seen.add(k)
 for x in a[k]['imports']:
  if x.startswith('P196.'):visit(x)
visit(dep['accepted_certificate']['module'])
assert len(seen)==156 and seen==set(a)
attempts=[]
def blocked(*args,**kwargs):
 attempts.append('process');raise AssertionError('A metadata review attempted a native process')
saved=(subprocess.Popen,subprocess.run,os.system)
subprocess.Popen=subprocess.run=os.system=blocked
try:
 spec=importlib.util.spec_from_file_location('root_successor6_gate_review',r/'gate.py')
 g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
 identities=g.review_identities();assert identities==request['identities']
 verified=g.verify_assembly(asm)
 cert=g.bridge_gate();assert cert['status']=='PASS',cert
 specs=g.stage_specs(inp);assert [x[0] for x in specs]==['compile','replay','audit-group00','audit-group01']
 assert len(specs[2][1])==len(specs[3][1])==3
 assert not Path(inp['target']['object']).exists()
finally:subprocess.Popen,subprocess.run,os.system=saved
assert not attempts
report={**identities,'schema':'p196-root-successor6-independent-binding-review-v1','status':'PASS',
'reviewer':'researcher24/root independent review','native_processes_launched':0,
'review_scope':'CURRENT_FROZEN_SOURCE_AND_ACCEPTED_DEPENDENCY_BINDINGS_ONLY',
'critical22_native_functions_byte_identical':True,'changed_functions':changed,
'added_functions':['verify_certificate'],'removed_functions':request['removed_functions'],
'actual156_transitive_accepted_pairs_unchanged':True,'source_validation':verified,
'prior_actual13_stage31_endpoint_certificate_status':cert['accepted_certificate']['status'],
'exact_planned_stages':[x[0] for x in specs],'expected_typed_endpoints':6,
'new_target_object_absent':True,'current_runtime_or_full_library_restored':False,'full_prepare_performed':False,
'limits_unchanged':True,'old_proof_rebuilds_or_replays':0,'actual_proof_status':'UNCOMPILED_NATIVE_PENDING',
'limitations':['This independent review executes no native proof and grants no theorem acceptance.','Fresh hosted restoration and actual full prepare remain required before the four stages.','The accepted V2 object is consumed through its original actual receipt/seal/observation chain; prior31 are never rebuilt.'],
'P196':'UNRESOLVED'}
out=r/'delta_review.json';out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'sha256':sha(out),'bytes':out.stat().st_size,'native_processes':len(attempts)}))
