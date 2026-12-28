from pathlib import Path
import json,hashlib,ast
root=Path(__file__).resolve().parent
old=Path('/workspace/scratch/uniform-original17-high100-first-native-preparation-0001')
new=Path('/workspace/scratch/uniform-high100-audit-only-continuation-0001')
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
delta=json.loads((new/'RUNNER_EXACT_DELTA.json').read_text());current=(new/'verify_audit_only.py').read_text();ast.parse(current)
assert len(delta['operations'])==30
inverse=current
for x in reversed(delta['operations']):
 assert inverse.count(x['after'])==x['occurrences'],x['label']
 inverse=inverse.replace(x['after'],x['before'],x['occurrences'])
assert inverse==(old/'verify_three_stages.py').read_text()
a=json.loads((old/'INPUT_BINDINGS.json').read_text());b=json.loads((new/'INPUT_BINDINGS.json').read_text())
def module(x):return x.get('module') or x['relative_path'][:-6].replace('/','.')
oldmap={module(x):x for x in a['objects']};assert len(oldmap)==len(b['objects'])==235
for x in b['objects']:
 y=oldmap[module(x)];assert x['binding']==y['binding'] and x['permissions']==y['permissions']
 assert pin(x['path'])==x['binding'] and Path(x['path']).stat().st_mode&0o777==x['permissions']
assert a['runtime_and_standard']==b['runtime_and_standard'] and len(b['runtime_and_standard'])==1476
for k,x in b['sources'].items():assert x['binding']==a['sources'][k]['binding'] and pin(x['path'])==x['binding']
assert len(b['preexisting_objects'])==1
module_name=b['module'];target=b['preexisting_objects'][module_name]
assert pin(target['path'])==target['binding']
assert target['binding']['sha256']=='48d189674584d354f33945945ea4b40c51ab4af60bd7f49ad7911d0df0090a37'
audit=b['selected_audit'];assert pin(audit['path'])==audit['binding'] and audit['binding']['sha256']=='67c79893e078b2b4419035f116e7d9377bb604ef27f3f0c123a321b519a73aa2'
assert b['original_binders']==17 and b['original_premises']==14 and b['conclusion_implications']==5 and b['new_premises']==0
oldreport=json.loads((old/'LEAN_VERIFICATION.json').read_text());saved=json.loads((new/'history/first_attempt/LEAN_VERIFICATION.json').read_text());assert saved==oldreport
assert saved['all_attempts_seconds']=='1105.710400911997596' and saved['remaining_seconds']=='94.289599088002404'
assert [(x['returncode'],x['timed_out']) for x in saved['stages']]==[(0,False),(0,False),(-9,True)]
tree=ast.parse(current);stage_assignments=[n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='stages' for t in n.targets)]
assert len(stage_assignments)==1 and isinstance(stage_assignments[0].value,ast.List) and len(stage_assignments[0].value.elts)==1
stage=stage_assignments[0].value.elts[0];assert ast.literal_eval(stage.elts[2])=='literal_audit'
assert '-o' not in ast.unparse(stage.elts[3])
assert "'source_compile_repeats':0" in current and "'official_replay_repeats':0" in current
assert "wall=min(Decimal(60),ceiling-prior-current_charge-Decimal(2))" in current
assert "os.sched_setaffinity(0,{1})" in current and "'memory_bytes':8589934592" in current
assert not(new/'ACTIVATION_CONSUMED.json').exists() and not(new/'LEAN_VERIFICATION.json').exists()
record={'schema':1,'status':'PASS_ROOT_CURRENT_AUDIT_ONLY_CONTROL_REVIEW','whole_current_control_bodies':5,'runner_inverse_operations':30,'full_inverse_to_prior_runner':True,'exact_input_objects_physical':235,'preexisting_target_objects_physical':1,'runtime1476_map_exact':True,'source_files_physical':3,'planned_native_processes':1,'stage':'literal_audit','source_compiles_permitted':0,'kernel_replays_permitted':0,'same_limits':{'CPU':1,'wall_seconds':60,'CPU_seconds':60,'memory_bytes':8589934592,'stack_log_bytes':67108864},'prior_spent':'1105.710400911997596','remaining':'94.289599088002404','shared_ceiling':1200,'whole_wrapper_clock_from_entry':True,'shutdown_reserve_seconds':2,'all_prior_attempts_preserved':True,'author67_suite_rerun':False,'native_executions':0,'P196':'UNDECIDED'}
(root/'ROOT_CURRENT_CONTROL_REVIEW.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record))
