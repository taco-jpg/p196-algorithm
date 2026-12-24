from pathlib import Path
from collections import Counter
import copy,hashlib,json,re
R=Path('/workspace/scratch/4b38b451f007');base=R/'nonfull_b_thirteenth_controls_hosted_v1';gate=base/'gate';ci=base/'ci'
old=R/'nonfull_b_twelfth_boundary_final_release_v3/gate'
p=json.loads((old/'pins.json').read_text());known=json.loads((ci/'dependency_bindings_pending.json').read_text())
intake=json.loads((ci/'source_intake.json').read_text());closure=json.loads((ci/'source_closure_pending.json').read_text())
actual=R/'nonfull_b_twelfth_final_run51678333356';data=json.loads((actual/'accepted_tuples.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
assert data['artifact_pin']['run_id']==51678333356 and data['artifact_pin']['aggregate_status']=='TWELFTH_TARGET_PHASE_AND_CONTROL_GATES_PASSED'
module='P196Research13.BTwelfthGrowthControl';x=next(x for x in data['modules'] if x['module']==module)
assert x['module_status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
assert x['source_sha256']=='5a73bfc5a58672e18f37f07a4b45a3c8a07149b6d4168e56e9c85c1a82c3db8d'
assert x['object_sha256']=='e607b63fd64f95facf7ed6b507ec8057cc5d3ce0a340c9e7315b1976eb14fe7b'
source=(actual/'evidence'/x['source_file_in_artifact']).read_bytes();obj=(actual/'evidence'/x['object_file_in_artifact']).read_bytes()
assert sha(source)==x['source_sha256'] and sha(obj)==x['object_sha256']
rel='accepted_research_sources/P196Research13/BTwelfthGrowthControl.lean.txt';(gate/rel).write_bytes(source)
keys=['module','module_status','source_file_in_artifact','source_bytes','source_sha256','object_file_in_artifact','object_bytes','object_sha256','audited_endpoints']
row={k:x[k] for k in keys};row.update(artifact_label='accepted_twelfth_control',source_file=rel,imports=re.findall(r'^import\s+([^\s]+)',source.decode(),re.M))
p['dependencies']=known['dependencies'];p['dependency_count']=91
p['accepted_research_modules']=known['accepted_research_modules']+[row]
p['accepted_research_artifacts']=known['accepted_research_artifacts'];p['accepted_research_artifacts']['accepted_twelfth_control']=data['artifact_pin']
p['accepted_phase_modules']=[]
p.pop('accepted_phase_artifact');p.pop('accepted_phase_temporal_carrier')
assert len(p['accepted_research_modules'])==61
p['modules']=copy.deepcopy(intake['modules']);p['module_count']=13;p['schema']='p196-r13-thirteenth-controls-v1';p['preparation_hold']=True
p['workflow_file']='serotine13-thirteenth-controls.yml'
p['prior_source_checkpoint']='03435c8db299348c081339de9883361433ab2820'
p['source_checkpoints'].pop('accepted_phase_carrier')
p['source_checkpoints']['twelfth_control_acceptance']=p['prior_source_checkpoint']
p['claims']['thirteenth_branch_excluded']=False
p['scope']=dict(new_modules=13,new_public_endpoints=54,full_type_imported_examples=54,accepted_p196_modules=91,accepted_research_modules=61,accepted_phase_original_modules=0,accepted_native_stages_repeated=0,all_control_seeds_not_claimed_actual196=True,fixed_word_obstruction_not_general_thirteenth_exclusion=True,p196_proved_or_disproved=False)
assert not any(p['claims'].values())
all_sources={x['module']:x['imports'] for x in p['dependencies']}
for y in p['accepted_research_modules']+p['modules']:
 all_sources[y['module']]=re.findall(r'^import\s+([^\s]+)',(gate/y['source_file']).read_text(),re.M)
seen=set();todo=[x['module'] for x in p['modules']]
while todo:
 m=todo.pop()
 if m in seen:continue
 if m not in all_sources:
  assert m in ['Std','Lean','Init'] or m.startswith(('Std.','Lean.','Init.')),m
  continue
 seen.add(m);todo.extend(all_sources[m])
assert seen==set(all_sources) and len(seen)==165
def save(path,v):path.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
save(gate/'source_closure.json',dict(accepted_dependencies=152,new_targets=13,total_modules=165,source_imports={m:all_sources[m] for m in sorted(seen)}))
(gate/'README.md').write_text('''# Held13-module original profiles, residue, 和 control gate

This packet requests strict compilation, same-object official replay, 和 full-type imported audits for exactly13 new mathematical modules /54 public endpoints. All54 typed examples 和 exact axiom-query names are frozen from the authors' source-reviewed audits.

The exact external closure is91 accepted P196 modules 和61 accepted research modules. Every object is bound to genuine original evidence, including the accepted twelfth predecessor Clock, GrowthPrefixDefs/OddCenterDefs interfaces, 和 final GrowthControl5a73/e607. Original failed aggregates remain unchanged; only explicitly accepted module subresults are reused.

No R70 phase module occurs in this closure. A fixed empty-phase override records zero restoration without a network or native call. Native/compiler/checker/parser/dedup/main logic remains unchanged; the audit preflight now verifies the complete frozen audit hash, bytes, sole target import,54 typed examples, 和54 exact axiom queries.

The new sources include both original thirteenth predecessor branches, their same-row actual history, two residue interfaces, two different-seed controls, a specific full-word inverse obstruction 和 its actual wrapper, a thirteen-row local control, 和 an original centre-search specification. No general thirteenth exclusion, orbit196 membership for a control seed, or resolution of P196 is claimed.

Preparation hold remains true. This packet has complete dependency bindings, but its13 new mathematical targets remain native-unverified until the separately authorized hosted run finishes.
''')
prepared={'runner.py','accepted_research.py','accepted_phase.py','accepted_objects.py','runtime_reuse.py','README.md','source_closure.json'}
prepared.update(x['source_file'] for x in p['accepted_research_modules'])
for x in p['modules']:prepared.update([x['source_file'],x['audit_file']])
assert len(prepared)==94
p['prepared_files']={name:sha((gate/name).read_bytes()) for name in sorted(prepared)}
save(gate/'pins.json',p)
( ci/'root_growth_control_acceptance_review.json').write_bytes((actual/'root_review.json').read_bytes())
save(ci/'genuine_dependency_binding.json',dict(status='ALL_REQUIRED_ORIGINAL_OBJECT_BINDINGS_COMPLETE',known_prior_research=60,newly_bound_research=1,accepted_p196=91,accepted_research=61,accepted_phase=0,newly_bound_control=row,original_artifact=data['artifact_pin'],control_acceptance_commit='03435c8db299348c081339de9883361433ab2820',all_13_sources_and_54_audits_unchanged=True,native_processes_started=0))
print(json.dumps(dict(module_count=13,public_endpoints=54,accepted_dependency_count=152,prepared_files=len(prepared),
runner_sha256=sha((gate/'runner.py').read_bytes()),pins_sha256=sha((gate/'pins.json').read_bytes()),helper_sha256=sha((gate/'accepted_research.py').read_bytes()),native_processes_started=0)))
