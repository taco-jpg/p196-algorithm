from pathlib import Path
import ast,difflib,json,re,hashlib
R=Path('/workspace/scratch/4b38b451f007');old=R/'nonfull_b_twelfth_boundary_final_release_v3/gate'
base=R/'nonfull_b_thirteenth_controls_hosted_v1';gate=base/'gate';ci=base/'ci'
rows=json.loads((ci/'source_intake.json').read_text())['modules']
modules=[x['module'] for x in rows];spaces={x['module']:x['namespace'] for x in rows}
runner=(old/'runner.py').read_text();original=runner
start=runner.index('MODULES = ');end=runner.index("ALLOWED = ",start)
runner=runner[:start]+'MODULES = '+repr(modules)+'\nNAMESPACES = '+repr(spaces)+'\n'+runner[end:]
changes=[
('remaining three twelfth-boundary targets after genuine prior partial acceptance','thirteen new original thirteenth-boundary, residue, and control modules'),
('p196-r13-twelfth-boundary-final-v3','p196-r13-thirteenth-controls-v1'),
('fixed three-module selective continuation schema','fixed thirteen-module source-reviewed schema'),
("self.p['module_count'] == 3","self.p['module_count'] == 13"),
('exact three remaining modules in dependency order','exact thirteen new modules in dependency order'),
('serotine13-twelfth-boundary-final.yml','serotine13-thirteenth-controls.yml'),
('only three remaining mathematical targets','only thirteen new mathematical targets'),
("len(audited) == 18, 'exact18 public endpoints across three remaining modules'","len(audited) == 54, 'exact54 public endpoints across thirteen new modules'"),
("len({r['module'] for r in deps}) == 93","len({r['module'] for r in deps}) == 91"),
('exact93 accepted P196 dependencies','exact91 accepted P196 dependencies'),
("'A6 original ledger': 29","'A6 original ledger': 28"),
("'Gate12 original accepted report; exact source/object key reused': 62","'Gate12 original accepted report; exact source/object key reused': 61"),
("len({r['module'] for r in research}) == 57","len({r['module'] for r in research}) == 61"),
('exact57 accepted research dependencies','exact61 accepted research dependencies'),
("'accepted_twelfth_profiles': 1},","'accepted_twelfth_profiles': 2, 'accepted_twelfth_prefix_interfaces': 2,\n            'accepted_twelfth_control': 1},"),
('candidate_module_count=3, audited_declaration_count=18','candidate_module_count=13, audited_declaration_count=54'),
('accepted_research_dependency_count=57, accepted_phase_dependency_count=7','accepted_research_dependency_count=61, accepted_phase_dependency_count=0'),
('exact complete closure: three remaining,93 accepted P196,57 research,7 original phase imports','exact complete closure: thirteen new,91 accepted P196,61 research,zero phase imports'),
("self.report['proof_module_compilations'] == 3","self.report['proof_module_compilations'] == 13"),
("self.report['mathematical_module_replays'] == 3","self.report['mathematical_module_replays'] == 13"),
("self.report['imported_audit_compilations'] == 3","self.report['imported_audit_compilations'] == 13"),
("self.report['native_processes_started'] == 9, 'all9 remaining native stages completed'","self.report['native_processes_started'] == 39, 'all39 new native stages completed'"),
('all64 accepted research and phase objects unchanged','all61 accepted research objects unchanged'),
('TWELFTH_TARGET_PHASE_AND_CONTROL_GATES_PASSED','THIRTEENTH_PROFILES_RESIDUE_AND_CONTROL_GATES_PASSED'),
('complete_certificate_verified=False, twelfth_necessary_conditions_verified=True,','complete_certificate_verified=False, thirteenth_requested_interfaces_verified=True,')]
for a,b in changes:
 assert a in runner,a
 runner=runner.replace(a,b)
old_audit="""            expected = 'import ' + module + '\\n' + ''.join('#print axioms ' + name + '\\n' for name in names)
            require(self.source_file(row['audit_file']).read_text() == expected, 'separate exact imported audit')"""
new_audit="""            audit_raw = self.source_file(row['audit_file']).read_bytes()
            require(len(audit_raw) == row['audit_bytes'] and digest(audit_raw) == row['audit_sha256'],
                    'exact frozen full-type imported audit')
            audit_source = audit_raw.decode()
            require(imports(audit_source) == [module], 'typed audit imports only its exact target')
            require(not re.search(r'\\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\\b', audit_source),
                    'no unchecked command in typed imported audit')
            printed = re.findall(r'^\\s*#print\\s+axioms\\s+([^\\s]+)\\s*$', audit_source, re.M)
            require(printed == names and
                    len(re.findall(r'^\\s*example\\b', audit_source, re.M)) == len(names),
                    'one complete typed example and one exact axiom query per public endpoint')"""
assert old_audit in runner
runner=runner.replace(old_audit,new_audit)
old_phase="""        require(len(phase) == len({r['module'] for r in phase}) == 7 and
                Counter(r['kind'] for r in phase) == {'clock': 1, 'legacy': 3, 'temporal': 1, 'component': 2},
                'exact seven original R70-carried imports')"""
assert old_phase in runner
runner=runner.replace(old_phase,"        require(phase == [], 'no phase objects in this exact source import closure')")
marker='    def check_closure(self, use_restored):'
empty_phase="""    def restore_accepted_phase(self):
        require(self.p['accepted_phase_modules'] == [], 'no phase object restoration outside the exact closure')
        self.report.update(accepted_phase_objects=[], accepted_phase_native_stages_repeated=0)
        self.save()

"""
assert marker in runner;runner=runner.replace(marker,empty_phase+marker)
(gate/'runner.py').write_text(runner)
(ci/'runner.py.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True),runner.splitlines(True),fromfile='reviewed_remaining3_controller',tofile='pending13_controller')))
def function_map(t):
 return {n.name:ast.dump(n,include_attributes=False) for n in ast.walk(ast.parse(t)) if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
before,after=function_map(original),function_map(runner)
critical=['run_native','parse_axioms','parse_axioms_text','artifact_path','dedup','main','utc_now','source_file']
assert all(before[n]==after[n] for n in critical)
for name in ['accepted_objects.py','accepted_phase.py','runtime_reuse.py']:
 (gate/name).write_bytes((old/name).read_bytes())
helper=(old/'accepted_research.py').read_text()
assert helper.count('== 57')==1 and helper.count("= 57")==2
changed=helper.replace("== 57, 'exact57 accepted research objects'","== 61, 'exact61 accepted research objects'").replace("self.report['prior_compilations_reused'] = 57","self.report['prior_compilations_reused'] = 61")
assert changed!=helper
(gate/'accepted_research.py').write_text(changed)
(ci/'accepted_research.py.diff').write_text(''.join(difflib.unified_diff(helper.splitlines(True),changed.splitlines(True),fromfile='executed57_helper',tofile='expected61_helper')))
report=dict(status='CONTROLLER_SOURCE_PREPARED_PENDING_ONE_GENUINE_OBJECT',source_scope=[13,54],critical_function_asts_unchanged=critical,full_type_audit_preflight='exact audit hash and bytes, exact sole import, no unchecked commands,54 typed examples and54 exact axiom queries',
accepted_phase_empty_override='asserts empty phase closure and records zero reuse; no network or native call',
accepted_research_helper_delta='only two57-to61 count substitutions',
native_processes_started=0,object_acceptance_bindings_complete=False,
runner_sha256=hashlib.sha256((gate/'runner.py').read_bytes()).hexdigest(),
accepted_research_sha256=hashlib.sha256((gate/'accepted_research.py').read_bytes()).hexdigest())
(ci/'controller_source_delta.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps(report))
