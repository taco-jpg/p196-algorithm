"""Prepare only the remaining five targets from the genuine failed seven-target run."""
from pathlib import Path
import ast,copy,hashlib,json,re,shutil,difflib
root=Path('/workspace/scratch/4b38b451f007')
original=root/'nonfull_b_twelfth_run51674375237/evidence'
base=root/'nonfull_b_twelfth_boundary_release_v2/gate'
out=root/'nonfull_b_twelfth_boundary_continuation_v2/gate';ci=out.parent/'ci'
out.mkdir(parents=True,exist_ok=True);ci.mkdir(exist_ok=True)
p=copy.deepcopy(json.loads((base/'pins.json').read_text()));r=json.loads((original/'receipt.json').read_text())
tuples=json.loads((original.parent/'accepted_tuples.json').read_text())
assert r['status']=='FAILED' and r['phase']=='02_P196Research13.BTwelfthGrowthPrefixDefs_compile'
assert len(tuples['modules'])==2 and p['module_count']==7
sha=lambda b:hashlib.sha256(b).hexdigest()
for name in ['accepted_objects.py','runtime_reuse.py','accepted_phase.py']:shutil.copyfile(base/name,out/name)
for row in p['accepted_research_modules']+p['accepted_phase_modules']:
 dest=out/row['source_file'];dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(base/row['source_file'],dest)
profile=next(x for x in p['modules'] if x['module']=='P196Research13.BDeltaOneTwelfthProfiles')
accepted=next(x for x in tuples['modules'] if x['module']==profile['module'])
pin=tuples['artifact_pin'];label='accepted_twelfth_profiles';p['accepted_research_artifacts'][label]=pin
sf='accepted_research_sources/'+profile['module'].replace('.','/')+'.lean.txt'
dest=out/sf;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(original/'frozen_packet'/profile['source_file'],dest)
p['accepted_research_modules'].append(dict(module=profile['module'],source_file=sf,source_bytes=accepted['source_bytes'],source_sha256=accepted['source_sha256'],imports=profile['imports'],artifact_label=label,source_file_in_artifact=accepted['source_file_in_artifact'],object_file_in_artifact=accepted['object_file_in_artifact'],object_bytes=accepted['object_bytes'],object_sha256=accepted['object_sha256'],module_status=accepted['module_status'],audited_endpoints=accepted['audited_endpoints']))
p['modules']=p['modules'][2:];assert len(p['modules'])==5
repair=root/'p196_prefix_decidable_repair_v1/twelfth/BTwelfthGrowthPrefixDefs.lean.txt'
assert sha(repair.read_bytes())=='ddccd287cc74a381dfb766728ef4fdc3b0dccc98e1af06eed99b0810c7f17855'
for row in p['modules']:
 for key in ['source_file','audit_file']:
  dest=out/row[key];dest.parent.mkdir(parents=True,exist_ok=True)
  shutil.copyfile(repair if key=='source_file' and row['module'].endswith('.BTwelfthGrowthPrefixDefs') else base/row[key],dest)
 if row['module'].endswith('.BTwelfthGrowthPrefixDefs'):
  row['source_sha256']=sha(repair.read_bytes());row['source_bytes']=repair.stat().st_size
p.update(schema='p196-r13-twelfth-boundary-continuation-v2',module_count=5,preparation_hold=True,workflow_file='serotine13-twelfth-boundary-continuation.yml',prior_source_checkpoint='9e24acd112d14ef0ad9d5f57ebf89ece9e375590')
p['scope'].update(new_modules=5,new_public_endpoints=24,accepted_research_modules=57,reused_original_twelfth_profiles=1,unused_original_twelfth_clock_not_replayed=True)
p['prior_failed_execution']=dict(**pin,failed_phase=r['phase'],failed_module='P196Research13.BTwelfthGrowthPrefixDefs',failed_log_sha256=sha((original/'logs/02_P196Research13.BTwelfthGrowthPrefixDefs_compile.log').read_bytes()),original_accepted_modules=[{k:x[k] for k in ['module','source_sha256','object_sha256']} for x in tuples['modules']],original_aggregate_preserved='FAILED')
p['source_checkpoints']['original_twelfth_acceptance']='9e24acd112d14ef0ad9d5f57ebf89ece9e375590'
s=(base/'runner.py').read_text()
changes=[
("Verify seven twelfth-boundary, phase, and finite-control modules using exact original accepted objects.","Verify only the remaining five twelfth-boundary targets after genuine two-module acceptance."),
("'BDeltaOneTwelfthProfiles', 'BDeltaOneTwelfthClock',\n    'BTwelfthGrowthPrefixDefs'","'BTwelfthGrowthPrefixDefs'"),
("'p196-r13-twelfth-boundary-controls-v1', 'fixed seven-module twelfth boundary schema'","'p196-r13-twelfth-boundary-continuation-v2', 'fixed five-module selective continuation schema'"),
("self.p['module_count'] == 7","self.p['module_count'] == 5"),
("'exact seven new modules in dependency order'","'exact five remaining modules in dependency order'"),
("'serotine13-twelfth-boundary-controls.yml'","'serotine13-twelfth-boundary-continuation.yml'"),
("'only seven new mathematical targets'","'only five remaining mathematical targets'"),
("len(audited) == 29, 'exact29 public endpoints across seven new modules'","len(audited) == 24, 'exact24 public endpoints across five remaining modules'"),
("len({r['module'] for r in research}) == 56","len({r['module'] for r in research}) == 57"),
("'exact56 accepted research dependencies'","'exact57 accepted research dependencies'"),
("'accepted_eleventh_history': 4, 'accepted_nine_control': 1}","'accepted_eleventh_history': 4, 'accepted_nine_control': 1, 'accepted_twelfth_profiles': 1}"),
("candidate_module_count=7, audited_declaration_count=29,\n            accepted_research_dependency_count=56","candidate_module_count=5, audited_declaration_count=24,\n            accepted_research_dependency_count=57"),
("'exact complete closure: seven new,93 accepted P196,56 research,7 original phase imports'","'exact complete closure: five remaining,93 accepted P196,57 research,7 original phase imports'"),
("self.report['proof_module_compilations'] == 7","self.report['proof_module_compilations'] == 5"),
("self.report['mathematical_module_replays'] == 7","self.report['mathematical_module_replays'] == 5"),
("self.report['imported_audit_compilations'] == 7","self.report['imported_audit_compilations'] == 5"),
("self.report['native_processes_started'] == 21, 'all21 new native stages completed'","self.report['native_processes_started'] == 15, 'all15 remaining native stages completed'"),
("'all63 accepted research and phase objects unchanged'","'all64 accepted research and phase objects unchanged'"),
("'TWELFTH_BOUNDARY_PHASE_AND_CONTROL_GATES_PASSED'","'TWELFTH_BOUNDARY_PHASE_AND_CONTROL_CONTINUATION_PASSED'"),
("dependent_actual196_history_verified=True","dependent_actual196_history_verified=False, original_twelfth_profiles_reused=True")]
for a,b in changes:
 assert a in s,('missing',a)
 s=s.replace(a,b)
(out/'runner.py').write_text(s)
h=(base/'accepted_research.py').read_text().replace("== 56, 'exact56 accepted research objects'","== 57, 'exact57 accepted research objects'").replace("['prior_compilations_reused'] = 56","['prior_compilations_reused'] = 57")
assert h!=(base/'accepted_research.py').read_text();(out/'accepted_research.py').write_text(h)
def defs(text):return {x.name:ast.dump(x,include_attributes=False) for x in ast.walk(ast.parse(text)) if isinstance(x,(ast.FunctionDef,ast.AsyncFunctionDef))}
old,new=defs((base/'runner.py').read_text()),defs(s)
same=['run_native','parse_axioms','parse_axioms_text','artifact_path','dedup','main','utc_now','source_file']
assert all(old[k]==new[k] for k in same)
for name in ['runner.py','accepted_research.py']:
 (ci/(name+'.diff')).write_text(''.join(difflib.unified_diff((base/name).read_text().splitlines(True),(out/name).read_text().splitlines(True),fromfile='original7/'+name,tofile='remaining5/'+name)))
oldproof=(base/p['modules'][0]['source_file']).read_text();newproof=repair.read_text()
(ci/'Defs_source_repair.diff').write_text(''.join(difflib.unified_diff(oldproof.splitlines(True),newproof.splitlines(True),fromfile='original_failed_e28',tofile='repaired_ddcc')))
(out/'README.md').write_text("""# Held selective twelfth continuation\n\nThis packet compiles only the five remaining modules 和 audits24 public endpoints. Original run51674375237 failed after two modules passed all six required native stages. Original aggregate FAILED 和 the actual failed Defs log remain preserved. The accepted TwelfthProfiles source/object is reused exactly. The accepted Clock is omitted from this remaining import closure; none of its stages is repeated.\n\nOnly Defs four_column_physical_control proof changes: closed initial/nextState/emit expressions are simplified before compound decidability would be requested. All definitions, statements, imports, endpoint names, 和 four other mathematical sources remain unchanged. No mathematical acceptance is inferred from this source-only repair.\n\nThe exact closure consists of93 original P196 objects,57 accepted research objects, 和7 original R70-carried phase/value objects. No old native stage is run. The five targets receive strict Lean4.19 compilation, same-object official replay, 和 separate imported audits with the unchanged standard-axiom policy and8GiB/1200s caps. P196 remains unresolved; no twelfth-branch exclusion is claimed. preparation_hold remains true pending root review and release.\n""")
all_rows=p['dependencies']+p['accepted_research_modules']+p['accepted_phase_modules']+p['modules']
imports=lambda t:re.findall(r'^import\s+([^\s]+)',t,re.M)
graph={x['module']:x.get('imports',imports((out/x['source_file']).read_text()) if 'source_file' in x else []) for x in all_rows}
seen=set()
def visit(m):
 if m in ['Std','Lean','Init'] or m.startswith(('Std.','Lean.','Init.')):return
 assert m in graph,('missing',m)
 if m in seen:return
 seen.add(m)
 for c in graph[m]:visit(c)
for row in p['modules']:visit(row['module'])
assert seen==set(graph) and len(graph)==162 and sum(len(x['audited_endpoints']) for x in p['modules'])==24
(out/'source_closure.json').write_text(json.dumps(dict(total_modules=162,new_targets=5,accepted_dependencies=157,source_imports=graph),indent=2,sort_keys=True)+'\n')
prepared=[out/x for x in ['runner.py','accepted_objects.py','accepted_research.py','accepted_phase.py','runtime_reuse.py','README.md','source_closure.json']]
for d in ['sources','audits','accepted_research_sources','accepted_phase_sources']:prepared+=list((out/d).rglob('*.lean.txt'))
p['prepared_files']={x.relative_to(out).as_posix():sha(x.read_bytes()) for x in sorted(prepared)}
(out/'pins.json').write_text(json.dumps(p,indent=2,sort_keys=True)+'\n')
(ci/'controller_delta.json').write_text(json.dumps(dict(native_processes_started=0,new_targets=5,new_endpoints=24,critical_functions_ast_unchanged=same,accepted_research_helper_delta='two count56-to57 substitutions',unchanged_phase_helper_sha256=sha((out/'accepted_phase.py').read_bytes()),only_changed_mathematical_source='P196Research13.BTwelfthGrowthPrefixDefs',original_failed_source_sha256=sha(oldproof.encode()),repaired_source_sha256=sha(newproof.encode())),indent=2)+'\n')
shutil.copyfile(original.parent/'root_acceptance_review.json',ci/'root_original_two_acceptance_review.json')
print(json.dumps(dict(status='SELECTIVE_FIVE_CONTROLLER_PREPARED_NATIVE_PENDING',new_targets=5,new_endpoints=24,native_processes_started=0,runner_sha256=sha((out/'runner.py').read_bytes()),pins_sha256=sha((out/'pins.json').read_bytes()),prepared_files=len(prepared))))
