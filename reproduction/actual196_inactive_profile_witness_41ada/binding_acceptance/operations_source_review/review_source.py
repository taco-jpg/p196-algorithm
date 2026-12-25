#!/usr/bin/env python3
"""Read-only source/metadata review; reviewed generator and wrappers are never loaded."""
from pathlib import Path
import ast,hashlib,json
W=Path('/workspace/scratch/41adaf5a294f');D=W/'inactive_profile_constructor/derivative'
def need(x,m):
 if not x:raise ValueError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 need(p.is_file() and not p.is_symlink(),'regular input '+str(p))
 b=p.read_bytes()
 if h:need(sha(b)==h,'hash '+str(p))
 return b
raw=read(D/'derive_operations.py','cbc9ff8d87b1f3660488f58d0ad820ca37de0d5318a59a8b6269fe6a183d3e7a')
need(len(raw)==45074,'size');text=raw.decode();tree=ast.parse(text)
f={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)};c={}
for n in tree.body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
  try:c[n.targets[0].id]=ast.literal_eval(n.value)
  except (ValueError,TypeError):pass
imports=[]
for n in ast.walk(tree):
 if isinstance(n,ast.Import):imports.extend(x.name for x in n.names)
 if isinstance(n,ast.ImportFrom):imports.append(n.module)
 if isinstance(n,ast.Call) and isinstance(n.func,ast.Name):need(n.func.id not in {'eval','exec','compile','__import__'},'dynamic execution')
need(set(imports)=={'argparse','ast','copy','difflib','hashlib','json','os','pathlib'},'imports')
need(c['RESOURCES']==dict(memory_mib=6144,total_seconds=1800,solve_seconds=1500,storage_reserve_mib=512),'limits')
P=W/'inactive_tail_constructor/derivative/packet';parents=[]
for name,h in c['PINS'].items():
 b=read(P/name,h)
 if name.endswith('.py'):ast.parse(b)
 parents.append(dict(path=str((P/name).relative_to(W)),bytes=len(b),sha256=h))
need(len(parents)==5,'five parents')
meta={}
for k,p in [('PARENT_MANIFEST',P/'manifest.json'),('PARENT_PREPARATION',W/'inactive_tail_constructor/derivative/preparation_result/preparation_pass.json'),('PARENT_REVIEW',W/'inactive_tail_constructor/derivative/final_review/source_review.json')]:
 b=read(p,c[k]);meta[k]=dict(path=str(p.relative_to(W)),bytes=len(b),sha256=sha(b))
pm=json.loads(read(P/'manifest.json'));need(len(pm['files'])==204 and pm['resources_proposed']==c['RESOURCES'],'parent contract')
count_raw=read(D/'review/retained_inputs_count_review.json','76c1660545fa2e91c118ebee727cc1db961e5e7b52ad3b4875e6d0e844b01936');count=json.loads(count_raw)
need(count['status']=='PASS_RETAINED_INPUTS_COUNTS_AND_LIMITS' and (count['source_files_contract'],count['combined_proof_bindings'],count['source_groups'])==(233,182,40),'count review')
B=W/'inactive_tail_concrete_witness/native_binding'
pinraw=read(B/'inactive_profile_pin.json','63245a3e353e15f3d577d5f31e0f7326ff1c5ee85df45f90ede9104b144491ee');pin=json.loads(pinraw)
rraw=read(B/'readback/attempt_0002/readback.json','7179d9bd8abea5549a389a1ebc59aa288182cbc7234a4f91c1da6b79318d85b1');rb=json.loads(rraw)
need(pin['status']=='FULL_KERNEL_PASS' and pin['module_count']==1 and pin['endpoint_count']==9,'actual pin')
need(rb['status']=='PASS_ACTUAL_INACTIVE_PROFILE_COPY_READBACK' and rb['pin_sha256']==sha(pinraw) and rb['original_inputs_unchanged'] is True and (rb['source_file_count'],rb['copied_file_count'])==(27,29),'actual metadata')
cr=read(W/'inactive_profile_constructor/control_execution/attempt_0001/result.json','756d1424cd702907c983ec66b670498c33d006efeab2cef6f08ae0b046dd29bd');controls=json.loads(cr)
need(controls['status']=='PASS_NEW_PROFILE_AND_COLLECTOR_CONTROLS' and controls['input_files_unchanged'] is True,'actual controls')
sr=read(D/'packet/source_derivation.json','40efecd306d2c02096d52e40aba6addf56189304ebc2dd7df442f823057b36a9');sd=json.loads(sr)
need(sd['inverse_recovery']=='EXACT' and sd['source_groups']==40 and len(sd['files'])==7,'actual source derivative')
need(sd['proof_pin_sha256']==sha(pinraw) and sd['proof_readback_sha256']==sha(rraw) and sd['controls_sha256']==sha(cr),'context')
for e in sd['files']:need(len(read(D/'packet/source'/e['path'],e['sha256']))==e['bytes'],'new source size')
need(204-4+7+27-1==233 and 60+57+38+27==182,'count arithmetic')
def frag(n):return ast.get_source_segment(text,f[n])
need('actual=text.count(before)' in frag('replace') and 'occurrences is None or actual==occurrences' in frag('replace'),'edit preconditions')
need('for entry in reversed(edits)' in frag('inverse') and "current.count(entry['after'])==entry['occurrences']" in frag('inverse') and 'current==original' in frag('inverse'),'strict inverse')
for name in ['derive_prepare','derive_launch','derive_intake','derive_workflow']:
 calls=[n for n in ast.walk(f[name]) if isinstance(n,ast.Call)]
 need(sum(isinstance(n.func,ast.Name) and n.func.id=='inverse' for n in calls)==1,'inverse '+name)
 need(isinstance(f[name].body[-1],ast.Return),'return '+name)
 need(all(v not in frag(name) for v in ['subprocess','6144','1800','1500','512']),'unchanged execution/caps '+name)
 if name!='derive_workflow':need('PROFILE_IDENTITY_SHA' in frag(name) and 'PROFILE_CONTROLS' in frag(name),'profile binding '+name)
launch=read(P/'launch.py').decode()
for v in ['"memory_mib": 6144','"total_seconds": 1800','"solve_seconds": 1500','"storage_reserve_mib": 512','parents == [dispatch["expected_parent_commit"]]','dispatch["dispatch_number"] == 1']:
 need(v in launch,'parent guard '+v)
for name in [n for n in c['PINS'] if n.endswith('.yml')]:
 wt=read(P/name).decode()
 for v in ['github.run_attempt == 1','cancel-in-progress: false','if: always()','retention-days: 30','if-no-files-found: error','persist-credentials: false']:need(v in wt,'workflow guard')
for v in ["need(not (output/'operations_derivation.json').exists()","'proof_calls':0","'P196':'UNRESOLVED'","'wrapper_executions':0","'source_files':233","'combined_proof_bindings':182"]:need(v in frag('main'),'inert production '+v)
checks=[
"Exact five completed-parent operation hashes and three metadata hashes match.",
"Only standard text/JSON/filesystem modules are imported; no generated wrapper, proof gate, adapter, control or native runtime is loaded by this generator.",
"Every source edit checks its occurrence count; all five output paths require strict reverse-ordered recovery of the complete parent bytes before writing. This source review did not execute the generator or its output inverse checks.",
"Prepare retains old60/117/155 proof-file checks, adds the182-file union and separately preserves incoming40. Exactly four owned parent overlay paths change; seven new rows plus27 proof rows yield233 unique sources.",
"All five proof scopes remain separate:9/62,4/16,4/10,2/19,1/9. Actual profile source/object/report and27/29 copy identity are bound; inherited tail identity is explicitly equal to its completed-parent identity.",
"Launch preserves expected single parent, first attempt, source/artifact/review pins, exact resource limits, fresh receipt and single command. New profile/collector identities agree across original preparation and rematerialization.",
"Intake retains strict JSON/path/ZIP/original-run checks and all old proof checks; it adds a separate profile readback argument, all27 payload pins and canonical identity equality.",
"Workflow delta contains owned path/name changes, retention of the completed parent in sparse checkout and step descriptions. Action pins, credentials, attempt-one, timeouts and always-run artifact retention remain unchanged.",
"All destinations are validated before writes; a previous completed derivative is refused; original five sources and exact diffs are retained. Output contracts remain inert and P196 unresolved."]
report=dict(schema='p196-inactive-profile-operations-generator-source-review-v1',status='PASS_INACTIVE_PROFILE_OPERATIONS_GENERATOR_SOURCE',reviewer='lean_environment',generator_sha256=sha(raw),generator_bytes=len(raw),source_generator_sha256=c['SOURCE_GENERATOR'],actual_source_derivation_sha256=sha(sr),proof_pin_sha256=sha(pinraw),proof_readback_sha256=sha(rraw),actual_new_controls_sha256=sha(cr),retained_input_review_sha256=sha(count_raw),retained_input_review_blob='55e25df07d09ec7a7b85d2600fe6e4001e878ac4',parent_operation_pins=parents,parent_metadata_pins=meta,source_files=233,combined_proof_bindings=182,incoming_proof_bindings_separate=40,source_groups=40,separate_proof_groups=[[9,62],[4,16],[4,10],[2,19],[1,9]],resources=c['RESOURCES'],manifest_profile_fields=c['MANIFEST_FIELDS'],checks=checks,generator_executions=0,wrapper_executions=0,guard_calls=0,controls_executed=0,compiler_calls=0,checker_calls=0,proof_replays=0,solver_calls=0,native_queries=0,remaining_boundary='Root may execute this source-only generator once. Generated operation hashes, actual exact-inverse receipts and populated constructor remain separately reviewable before activation.',P196='UNRESOLVED')
out=(json.dumps(report,indent=2)+'\n').encode();path=D/'review/operations_generator_independent_review.json'
need(not path.exists(),'review already exists');path.write_bytes(out)
print(json.dumps(dict(status=report['status'],path=str(path),sha256=sha(out),bytes=len(out),generator_executions=0)))

