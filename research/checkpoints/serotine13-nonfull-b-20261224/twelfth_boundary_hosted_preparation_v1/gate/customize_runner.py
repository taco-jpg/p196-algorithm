from pathlib import Path
import ast, hashlib, json
root=Path('/workspace/scratch/4b38b451f007')
base=root/'nonfull_b_eleventh_growth_run51670651123/evidence/frozen_packet'
out=root/'nonfull_b_twelfth_growth_hosted_v1'
s=(base/'runner.py').read_text()
replacements=[
('Verify eleventh profiles, history, four-column growth obstruction, and actual196 nongrowth using52 accepted research objects.','Verify seven twelfth-boundary, phase, and finite-control modules using exact original accepted objects.'),
("from accepted_research import AcceptedResearch","from accepted_research import AcceptedResearch\nfrom accepted_phase import AcceptedPhase"),
("'BDeltaOneEleventhProfiles', 'BDeltaOneEleventhClock',\n    'BEleventhGrowthPrefixDefs', 'BEleventhGrowthPrefixActual', 'BDeltaOneEleventhNongrowth'","'BDeltaOneTwelfthProfiles', 'BDeltaOneTwelfthClock',\n    'BTwelfthGrowthPrefixDefs', 'BTwelfthOddCenterDefs', 'BTwelfthTargetSplit',\n    'BDeltaOneWidthPhase', 'BTwelfthGrowthControl'"),
("('P196Research13.BEleventhGrowthPrefix' if module.endswith(('BEleventhGrowthPrefixDefs', 'BEleventhGrowthPrefixActual')) else module)","('P196Research13.BTwelfthGrowthPrefix' if module.endswith(('BTwelfthGrowthPrefixDefs', 'BTwelfthOddCenterDefs', 'BTwelfthTargetSplit')) else module)"),
("class Gate(ArtifactRuntime, AcceptedObjects, AcceptedResearch):","class Gate(ArtifactRuntime, AcceptedObjects, AcceptedResearch, AcceptedPhase):"),
("'p196-r13-eleventh-growth-obstruction-v1', 'fixed five-module eleventh-growth obstruction schema'","'p196-r13-twelfth-boundary-controls-v1', 'fixed seven-module twelfth boundary schema'"),
("self.p['module_count'] == 5","self.p['module_count'] == 7"),
("'exact five new modules in dependency order'","'exact seven new modules in dependency order'"),
("'serotine13-eleventh-growth-obstruction.yml'","'serotine13-twelfth-boundary-controls.yml'"),
("'only five new mathematical targets'","'only seven new mathematical targets'"),
("len(audited) == 11, 'exact eleven public endpoints across five new modules'","len(audited) == 29, 'exact29 public endpoints across seven new modules'"),
("len({r['module'] for r in deps}) == 91","len({r['module'] for r in deps}) == 93"),
("'exact91 accepted P196 dependencies'","'exact93 accepted P196 dependencies'"),
("'A6 original ledger': 28","'A6 original ledger': 29"),
("'Gate12 original accepted report; exact source/object key reused': 61","'Gate12 original accepted report; exact source/object key reused': 62"),
("len({r['module'] for r in research}) == 52","len({r['module'] for r in research}) == 56"),
("'exact52 accepted research dependencies'","'exact56 accepted research dependencies'"),
("'accepted_ninth_history': 3, 'accepted_tenth_profiles': 2,\n            'accepted_tenth_growth_defs': 1, 'accepted_tenth_nongrowth': 2}","'accepted_ninth_history': 3, 'accepted_tenth_profiles': 1,\n            'accepted_tenth_growth_defs': 1, 'accepted_tenth_nongrowth': 2,\n            'accepted_eleventh_history': 4, 'accepted_nine_control': 1}"),
("'exact accepted39, prefix4, Earlier1, ninth3, TenthProfiles1, TenthClock1, and tenth-nongrowth3 subresults'","'exact accepted research closure; unused tenth and eleventh wrapper modules excluded'"),
("        self.accepted_research_sources = {}\n        for row in research:","        phase = self.p['accepted_phase_modules']\n        require(len(phase) == len({r['module'] for r in phase}) == 7 and\n                Counter(r['kind'] for r in phase) == {'clock': 1, 'legacy': 3, 'temporal': 1, 'component': 2},\n                'exact seven original R70-carried imports')\n        require(not set(r['module'] for r in phase).intersection(r['module'] for r in deps + research),\n                'disjoint original dependency paths')\n        self.accepted_research_sources = {}\n        for row in research + phase:"),
("candidate_module_count=5, audited_declaration_count=11,\n            accepted_research_dependency_count=52","candidate_module_count=7, audited_declaration_count=29,\n            accepted_research_dependency_count=56, accepted_phase_dependency_count=7"),
("'exact complete closure: five new,91 accepted P196,52 accepted research'","'exact complete closure: seven new,93 accepted P196,56 research,7 original phase imports'"),
("self.report['proof_module_compilations'] == 5","self.report['proof_module_compilations'] == 7"),
("self.report['mathematical_module_replays'] == 5","self.report['mathematical_module_replays'] == 7"),
("self.report['imported_audit_compilations'] == 5","self.report['imported_audit_compilations'] == 7"),
("self.report['native_processes_started'] == 15, 'all fifteen new native stages completed'","self.report['native_processes_started'] == 21, 'all21 new native stages completed'"),
("r['object_sha256'] for r in self.p['accepted_research_modules']),\n                'all52 accepted research objects unchanged'","r['object_sha256'] for r in self.p['accepted_research_modules'] + self.p['accepted_phase_modules']),\n                'all63 accepted research and phase objects unchanged'"),
("status='ACTUAL196_DELTA_ONE_ELEVENTH_NONGROWTH_GATES_PASSED', phase='complete',\n            complete_certificate_verified=True, eleventh_nongrowth_consumer_verified=True,\n            four_column_growth_obstruction_verified=True,","status='TWELFTH_BOUNDARY_PHASE_AND_CONTROL_GATES_PASSED', phase='complete',\n            complete_certificate_verified=False, twelfth_necessary_conditions_verified=True,\n            finite_different_seed_control_verified=True, twelfth_exclusion_claimed=False,"),
("            gate.restore_accepted_research()\n            gate.check_closure","            gate.restore_accepted_research()\n            gate.restore_accepted_phase()\n            gate.check_closure"),
]
for old,new in replacements:
 assert old in s,('missing replacement',old)
 s=s.replace(old,new)
(out/'runner.py').write_text(s)
h=(base/'accepted_research.py').read_text().replace("== 52, 'exact52 accepted research objects'","== 56, 'exact56 accepted research objects'").replace("['prior_compilations_reused'] = 52","['prior_compilations_reused'] = 56")
assert h!=(base/'accepted_research.py').read_text()
(out/'accepted_research.py').write_text(h)
def defs(t):
 return {n.name:ast.dump(n,include_attributes=False) for n in ast.walk(ast.parse(t)) if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
a,b=defs((base/'runner.py').read_text()),defs(s)
unchanged=['run_native','parse_axioms','parse_axioms_text','artifact_path','dedup','utc_now','source_file']
assert all(a[k]==b[k] for k in unchanged)
summary={'native_processes_started':0,'critical_functions_ast_unchanged':unchanged,'new_native_targets':7,'new_public_audit_endpoints':29,'accepted_p196_modules':93,'accepted_research_modules':56,'accepted_phase_modules':7,'whole_project_pass_claimed':False,'p196_resolved_claimed':False}
(out/'controller_delta.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary))
