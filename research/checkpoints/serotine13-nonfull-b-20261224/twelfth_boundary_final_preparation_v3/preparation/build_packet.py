from pathlib import Path
from datetime import datetime,timezone
import ast,copy,difflib,hashlib,json,re,shutil
R=Path('/workspace/scratch/4b38b451f007');old=R/'nonfull_b_twelfth_boundary_continuation_release_v2/gate'
dest=R/'nonfull_b_twelfth_boundary_final_v3';gate=dest/'gate';ci=dest/'ci'
assert not dest.exists();gate.mkdir(parents=True);ci.mkdir()
sha=lambda b:hashlib.sha256(b).hexdigest()
def save(p,v):p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
p=json.loads((old/'pins.json').read_text());before=copy.deepcopy(p)
removed=p['modules'][:2];p['modules']=p['modules'][2:]
assert [x['module'] for x in p['modules']]==['P196Research13.BTwelfthTargetSplit','P196Research13.BDeltaOneWidthPhase','P196Research13.BTwelfthGrowthControl']
assert sum(len(x['audited_endpoints']) for x in p['modules'])==18
skip={x[k] for x in removed for k in ['source_file','audit_file']}
for rel,h in p['prepared_files'].items():
 if rel in skip:continue
 b=(old/rel).read_bytes();assert sha(b)==h
 f=gate/rel;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
actual=R/'nonfull_b_twelfth_continuation_run51676309238'
source=R/'p196_targetsplit_beta_repair_v1/BTwelfthTargetSplit.lean.txt'
new=source.read_bytes();previous=(actual/'evidence/frozen_packet/sources/P196Research13/BTwelfthTargetSplit.lean.txt').read_bytes()
assert sha(new)=='320a7fd957fb31e1f76deb251feaea5aba509b54b0c34b8a253398079068b8de'
assert sha(previous)=='6a7eebeca04bc2912fe57b12dbba4a6d1a3abb821b44869deb24138f70342ddd'
insertion='  change (wordPrefix q (m + 4)).take (m + 2) =\n    (ZeroGapB.target m 11).take (m + 2) at h\n'
assert previous.decode().replace('  rw [hprefix,htarget] at h\n',insertion+'  rw [hprefix,htarget] at h\n',1)==new.decode()
row=p['modules'][0];(gate/row['source_file']).write_bytes(new)
row.update(source_bytes=len(new),source_sha256=sha(new))
assert re.findall(r'^import\s+([^\s]+)',new.decode(),re.M)==row['imports']
failure=json.loads((actual/'evidence/receipt.json').read_text())
tuples=json.loads((actual/'accepted_tuples.json').read_text())
failed=failure['steps'][-1];log=actual/'evidence/logs'/ (failed['label']+'.log')
assert failed['exit']==1 and failed['label']=='02_P196Research13.BTwelfthTargetSplit_compile'
assert sha(log.read_bytes())==failed['log_sha256']
save(ci/'TargetSplit_beta_source_review.json',dict(status='SOURCE_ONLY_MINIMAL_BETA_REDUCTION_REVIEW_PASSED',reviewed_at_utc=datetime.now(timezone.utc).isoformat(),author='root',reviewer='root/control_review',original_source_sha256=sha(previous),repaired_source_sha256=sha(new),only_change='change explicit beta-reduced equality at h before existing rw',all_definitions_statements_imports_endpoints_unchanged=True,actual_failure_run=51676309238,actual_failed_log_sha256=failed['log_sha256'],actual_receipt_sha256=sha((actual/'evidence/receipt.json').read_bytes()),proof_obligation='change uses definitional beta reduction of congrArg lambda; existing hprefix and htarget then rewrite the displayed equality',native_verification_pending=True,native_processes_started=0))
(ci/'TargetSplit_beta.diff').write_text(''.join(difflib.unified_diff(previous.decode().splitlines(True),new.decode().splitlines(True),fromfile='original_failed',tofile='proof_local_beta_repair')))
shutil.copyfile(actual/'root_acceptance_review.json',ci/'root_original_two_acceptance_review.json')
p['schema']='p196-r13-twelfth-boundary-final-v3';p['preparation_hold']=True;p['module_count']=3
p['workflow_file']='serotine13-twelfth-boundary-final.yml'
p['scope']['new_modules']=3;p['scope']['new_public_endpoints']=18
p['scope']['accepted_twelfth_interfaces_not_needed_or_replayed']=2
p['prior_source_checkpoint']='9cb1d8ab0747a14d03b531a543edea1feaaca0bd'
p['source_checkpoints']['twelfth_interface_acceptance']=p['prior_source_checkpoint']
p['earlier_failed_executions']=[copy.deepcopy(p['prior_failed_execution'])]
p['prior_failed_execution']=dict(tuples['artifact_pin'],failed_module='P196Research13.BTwelfthTargetSplit',failed_phase=failed['label'],failed_log_sha256=failed['log_sha256'],original_aggregate_preserved='FAILED',original_accepted_modules=[dict(module=x['module'],source_sha256=x['source_sha256'],object_sha256=x['object_sha256']) for x in tuples['modules']])
runner=(old/'runner.py').read_text();original_runner=runner
replacements=[
('remaining five twelfth-boundary targets after genuine two-module acceptance','remaining three twelfth-boundary targets after genuine prior partial acceptance'),
("    'BTwelfthGrowthPrefixDefs', 'BTwelfthOddCenterDefs', 'BTwelfthTargetSplit',","    'BTwelfthTargetSplit',"),
("module.endswith(('BTwelfthGrowthPrefixDefs', 'BTwelfthOddCenterDefs', 'BTwelfthTargetSplit'))","module.endswith('BTwelfthTargetSplit')"),
('p196-r13-twelfth-boundary-continuation-v2','p196-r13-twelfth-boundary-final-v3'),
('fixed five-module selective continuation schema','fixed three-module selective continuation schema'),
("self.p['module_count'] == 5","self.p['module_count'] == 3"),
('exact five remaining modules in dependency order','exact three remaining modules in dependency order'),
('serotine13-twelfth-boundary-continuation.yml','serotine13-twelfth-boundary-final.yml'),
('only five remaining mathematical targets','only three remaining mathematical targets'),
("len(audited) == 24, 'exact24 public endpoints across five remaining modules'","len(audited) == 18, 'exact18 public endpoints across three remaining modules'"),
('candidate_module_count=5, audited_declaration_count=24','candidate_module_count=3, audited_declaration_count=18'),
('exact complete closure: five remaining,93 accepted P196,57 research,7 original phase imports','exact complete closure: three remaining,93 accepted P196,57 research,7 original phase imports'),
("self.report['proof_module_compilations'] == 5","self.report['proof_module_compilations'] == 3"),
("self.report['mathematical_module_replays'] == 5","self.report['mathematical_module_replays'] == 3"),
("self.report['imported_audit_compilations'] == 5","self.report['imported_audit_compilations'] == 3"),
("self.report['native_processes_started'] == 15, 'all15 remaining native stages completed'","self.report['native_processes_started'] == 9, 'all9 remaining native stages completed'"),
('TWELFTH_BOUNDARY_PHASE_AND_CONTROL_CONTINUATION_PASSED','TWELFTH_TARGET_PHASE_AND_CONTROL_GATES_PASSED')]
for a,b in replacements:
 assert a in runner,a
 runner=runner.replace(a,b)
(gate/'runner.py').write_text(runner)
(ci/'runner.py.diff').write_text(''.join(difflib.unified_diff(original_runner.splitlines(True),runner.splitlines(True),fromfile='actual_executed5',tofile='remaining3')))
def functions(t):
 return {n.name:ast.dump(n,include_attributes=False) for n in ast.walk(ast.parse(t)) if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
a,b=functions(original_runner),functions(runner)
critical=['run_native','parse_axioms','parse_axioms_text','artifact_path','dedup','main','utc_now','source_file']
assert all(a[n]==b[n] for n in critical)
for name in ['accepted_research.py','accepted_phase.py','accepted_objects.py','runtime_reuse.py']:
 assert (old/name).read_bytes()==(gate/name).read_bytes()
closure=json.loads((old/'source_closure.json').read_text());edges=closure['source_imports']
for x in p['modules']:
 edges[x['module']]=re.findall(r'^import\s+([^\s]+)',(gate/x['source_file']).read_text(),re.M)
seen=set();todo=[x['module'] for x in p['modules']]
while todo:
 m=todo.pop()
 if m in seen:continue
 if m not in edges:
  assert m in ['Std','Lean','Init'] or m.startswith(('Std.','Lean.','Init.')),m
  continue
 seen.add(m);todo.extend(edges[m])
expected={x['module'] for x in p['dependencies']+p['accepted_research_modules']+p['accepted_phase_modules']+p['modules']}
assert seen==expected,(seen-expected,expected-seen)
assert len(seen)==160
save(gate/'source_closure.json',dict(accepted_dependencies=157,new_targets=3,total_modules=160,source_imports={m:edges[m] for m in sorted(seen)}))
(gate/'README.md').write_text('''# Remaining twelfth target, phase, 和 control verification

This held packet verifies exactly3 new modules /18 public endpoints after the genuine partial result of run51676309238. TargetSplit receives only explicit beta reduction at h before its existing rewrite. WidthPhase, GrowthControl, 和 all3 imported audit harnesses remain byte-identical to that original run.

The accepted GrowthPrefixDefs 和 OddCenterDefs are absent from these targets' exact import closure, so they are not restored or reexecuted here. The closure remains93 accepted P196 modules,57 accepted research modules, 和7 original R70-carried objects. Original failed aggregates remain unchanged in their published evidence carriers.

The runtime, official checker, resource caps, native commands, stage provenance, axiom parser, 和 all4 identity helpers are unchanged from the executed five-module gate. Only3 fresh compilations,3 same-object replays, 和3 separate imported audits may run after release.

Source review 和 data-only preflight are not native acceptance. No twelfth impossibility or P196 resolution is claimed. Preparation hold remains true until root reviews 和 releases the exact packet.
''')
p['prepared_files']={rel:sha((gate/rel).read_bytes()) for rel in sorted(set(before['prepared_files'])-skip)}
save(gate/'pins.json',p)
save(ci/'controller_delta.json',dict(status='HELD_SOURCE_ONLY',native_processes_started=0,new_targets=3,new_endpoints=18,critical_functions_ast_unchanged=critical,all_four_helpers_unchanged=True,original_dependency_tuples_unchanged=True,fresh_target_order=[x['module'] for x in p['modules']],exact_accepted_closure=157,unused_accepted_interfaces=[x['module'] for x in removed],only_changed_mathematical_source='P196Research13.BTwelfthTargetSplit',original_failed_source_sha256=sha(previous),repaired_source_sha256=sha(new)))
print(json.dumps(dict(runner_sha256=sha((gate/'runner.py').read_bytes()),pins_sha256=sha((gate/'pins.json').read_bytes()),prepared_files=len(p['prepared_files']),closure=len(seen),native_processes_started=0)))
