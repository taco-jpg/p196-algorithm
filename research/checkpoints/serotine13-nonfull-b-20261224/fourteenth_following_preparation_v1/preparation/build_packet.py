from pathlib import Path
from collections import Counter
import ast,copy,difflib,hashlib,json,re,shutil
R=Path('/workspace/scratch/4b38b451f007')
BASE=R/'nonfull_b_fourteenth_following_v1';GATE=BASE/'gate';CI=BASE/'ci'
OLD=R/'nonfull_b_thirteenth_controls_canonical_residue_release_v4_complete/gate'
ACTUAL=R/'nonfull_b_thirteenth_canonical_run51687877016'
PHASE=R/'nonfull_b_twelfth_final_run51678333356';GUARD=R/'p196_following_r70_guard_reuse'
INVENTORY=R/'p196_fourteenth_filter_inventory_v2/source_dependency_inventory.json'
sha=lambda d:hashlib.sha256(d).hexdigest()
def save(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
def write(name,data):
    target=GATE/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(data)
def read_json(path):return json.loads(path.read_text())
assert not GATE.exists(), 'preserve any frozen packet or incomplete attempt'
GATE.mkdir(parents=True);CI.mkdir()
old=read_json(OLD/'pins.json');inventory=read_json(INVENTORY)
assert sha(INVENTORY.read_bytes())=='88c6c567d1d17269b1791b01a63765ffafb9c74153f78533532639a1f2c11ae9'
families=inventory['selected_by_original_evidence_family'];actual=read_json(ACTUAL/'accepted_tuples.json')
assert len(actual['modules'])==12
actual_rows={r['module']:r for r in actual['modules']};actual_pins=read_json(ACTUAL/'evidence/pins.json')
assert actual_pins==old
phase_pins=read_json(PHASE/'evidence/pins.json');width_acceptance=read_json(PHASE/'accepted_tuples.json')
guard_binding=read_json(GUARD/'genuine_guard_binding.json')
p={k:copy.deepcopy(old[k]) for k in ['repository','toolchain','resource_limits','runtime','allowed_axioms','accepted_A6','accepted_Gate12','accepted_Gate5','workflow_ref']}
p.update(schema='p196-r13-fourteenth-following-v1',preparation_hold=True,
    workflow_file='serotine13-fourteenth-following.yml',module_count=21,
    prior_source_checkpoint='240955fc8ea8bfb34f6e5d9c3ed514f440b2516e',
    dependency_acceptance_complete=True,source_closure_derived=True,dependency_count=93,
    original_job_provenance_only_dependencies=[],original_job_provenance_compatibility={},
    claims=dict(accepted_native_stages_repeated=False,canonical_whole_project_pass=False,
        checker_rebuilt=False,new_theorems_already_verified=False,p196_proved_or_disproved=False,
        runtime_rebuilt=False,unconditional_fourteenth_branch_excluded=False),
    scope=dict(new_modules=21,new_public_endpoints=43,full_type_imported_examples=43,
        accepted_p196_modules=93,accepted_research_modules=68,accepted_phase_original_modules=7,
        accepted_sharp_guard_modules=1,accepted_native_stages_repeated=0,p196_proved_or_disproved=False),
    source_checkpoints=dict(accepted_thirteenth='240955fc8ea8bfb34f6e5d9c3ed514f440b2516e',
        accepted_signature='2f727a5340ef0eb2049d8516d2f43dc1405e0fdf',exact_following_source_inventory='4a2f6972'))
p['dependencies']=copy.deepcopy(phase_pins['dependencies']);assert len(p['dependencies'])==93
dependency_map={r['module']:r for r in p['dependencies']}
assert set(dependency_map)=={r['module'] for r in families['base93']}
for row in old['dependencies']+old['original_job_provenance_only_dependencies']:assert dependency_map[row['module']]==row
old_research={r['module']:r for r in old['accepted_research_modules']};research=[]
for source_row in families['old_research']:
    row=copy.deepcopy(old_research[source_row['module']])
    assert row['source_sha256']==source_row['source_sha256'] and row['object_sha256']==source_row['object_sha256']
    raw=(OLD/row['source_file']).read_bytes();assert len(raw)==row['source_bytes'] and sha(raw)==row['source_sha256']
    write(row['source_file'],raw);research.append(row)
assert len(research)==59
signature=copy.deepcopy(old_research['P196Research13.BTwelfthResidueSignature'])
for name in [signature['source_file'],signature['full_type_audit']['file']]:write(name,(OLD/name).read_bytes())
research.append(signature)
width=next(r for r in width_acceptance['modules'] if r['module']=='P196Research13.BDeltaOneWidthPhase')
width_target=next(r for r in phase_pins['modules'] if r['module']==width['module'])
width_row={k:width[k] for k in ['module','module_status','source_bytes','source_sha256','source_file_in_artifact','object_bytes','object_sha256','object_file_in_artifact','audited_endpoints']}
width_row.update(artifact_label='accepted_twelfth_control',imports=width_target['imports'],source_file='accepted_research_sources/P196Research13/BDeltaOneWidthPhase.lean.txt')
width_source=(PHASE/'evidence'/width['source_file_in_artifact']).read_bytes();assert sha(width_source)==width_row['source_sha256']
write(width_row['source_file'],width_source);research.append(width_row)
selected_new=[]
for pending in families['pending_current13']:
    m=pending['module'];row=actual_rows[m];target=next(r for r in actual_pins['modules'] if r['module']==m)
    assert row['source_sha256']==pending['source_sha256']==target['source_sha256']
    assert row['module_status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
    new={k:row[k] for k in ['module','module_status','source_bytes','source_sha256','source_file_in_artifact','object_bytes','object_sha256','object_file_in_artifact','audited_endpoints']}
    new.update(artifact_label='accepted_thirteenth_interfaces',imports=target['imports'],source_file='accepted_research_sources/'+m.replace('.','/')+'.lean.txt',
        full_type_audit=dict(schema='original-full-type-audit-v1',file='accepted_research_audits/'+m+'.ImportedAudit.lean.txt',bytes=row['audit_bytes'],sha256=row['audit_sha256'],typed_examples=len(row['audited_endpoints'])))
    source=(ACTUAL/'evidence'/row['source_file_in_artifact']).read_bytes();audit=(ACTUAL/'evidence'/row['audit_file_in_artifact']).read_bytes()
    assert sha(source)==new['source_sha256'] and sha(audit)==new['full_type_audit']['sha256']
    assert target['typed_examples']==new['full_type_audit']['typed_examples']
    write(new['source_file'],source);write(new['full_type_audit']['file'],audit)
    research.append(new);selected_new.append(new)
assert len(selected_new)==7 and len(research)==68 and len({r['module'] for r in research})==68
p['accepted_research_modules']=research;labels={r['artifact_label'] for r in research}
p['accepted_research_artifacts']={label:copy.deepcopy(old['accepted_research_artifacts'][label]) for label in labels if label!='accepted_thirteenth_interfaces'}
assert p['accepted_research_artifacts']['accepted_twelfth_control']==width_acceptance['artifact_pin']
p['accepted_research_artifacts']['accepted_thirteenth_interfaces']=actual['artifact_pin']
for k in ['accepted_phase_artifact','accepted_phase_modules','accepted_phase_temporal_carrier']:p[k]=copy.deepcopy(phase_pins[k])
assert len(p['accepted_phase_modules'])==7
for row in p['accepted_phase_modules']:
    raw=(PHASE/'evidence/frozen_packet'/row['source_file']).read_bytes();assert len(raw)==row['source_bytes'] and sha(raw)==row['source_sha256'];write(row['source_file'],raw)
for k in ['accepted_sharp_guard_artifact','accepted_sharp_guard_module']:p[k]=copy.deepcopy(guard_binding[k])
for name,identity in guard_binding['prepared_files'].items():
    raw=(GUARD/name).read_bytes();assert sha(raw)==identity;write(name,raw)
candidates={r['module']:r for r in families['new_candidates']};order=[m for m in inventory['topological_module_order'] if m in candidates]
assert len(order)==21
p['modules']=[]
for m in order:
    r=candidates[m];source=Path(r['source_path']).read_bytes();audit=Path(r['audit_path']).read_bytes()
    assert len(source)==r['source_bytes'] and sha(source)==r['source_sha256'] and len(audit)==r['audit_bytes'] and sha(audit)==r['audit_sha256']
    namespace=r['audited_endpoints'][0].rsplit('.',1)[0];assert all(n.rsplit('.',1)[0]==namespace for n in r['audited_endpoints'])
    row=dict(module=m,namespace=namespace,source_file='sources/'+m.replace('.','/')+'.lean.txt',source_bytes=r['source_bytes'],source_sha256=r['source_sha256'],source_origin=r['source_path'],audit_file='audits/'+m+'.ImportedAudit.lean.txt',audit_bytes=r['audit_bytes'],audit_sha256=r['audit_sha256'],audit_origin=r['audit_path'],typed_examples=r['full_type_examples'],audited_endpoints=r['audited_endpoints'],imports=r['imports'],allowed_axioms=p['allowed_axioms'],compile_mode='fresh_compile')
    write(row['source_file'],source);write(row['audit_file'],audit);p['modules'].append(row)
assert sum(len(r['audited_endpoints']) for r in p['modules'])==43
for name in ['accepted_objects.py','runtime_reuse.py']:
    raw=(OLD/name).read_bytes();assert sha(raw)==old['prepared_files'][name];write(name,raw)
guard_helper=(GUARD/'accepted_phase.py').read_bytes();assert sha(guard_helper)=='3961a1a8b7846189e542a37290e41c2720c00d22a40c0d9b6378a5b62f04961c';write('accepted_phase.py',guard_helper)
helper=(OLD/'accepted_research.py').read_text()
assert helper.count("== 62, 'exact62 accepted research objects'")==1 and helper.count("self.report['prior_compilations_reused'] = 62")==1
helper=helper.replace("== 62, 'exact62 accepted research objects'","== 68, 'exact68 accepted research objects'").replace("self.report['prior_compilations_reused'] = 62","self.report['prior_compilations_reused'] = 68")
write('accepted_research.py',helper.encode())

runner=(OLD/'runner.py').read_text()
runner=runner.replace('Verify only the twelve remaining original thirteenth-boundary, residue, and control modules.',
    'Verify only twenty-one new fourteenth-history, prefix, and filter modules.')
runner=re.sub(r'^MODULES = .*$',lambda _: 'MODULES = '+repr(order),runner,flags=re.M)
namespaces={r['module']:r['namespace'] for r in p['modules']}
runner=re.sub(r'^NAMESPACES = .*$',lambda _: 'NAMESPACES = '+repr(namespaces),runner,flags=re.M)
changes=[
 ('p196-r13-thirteenth-controls-canonical-residue-v4',p['schema']),
 ('serotine13-thirteenth-controls-canonical-residue.yml',p['workflow_file']),
 ('fixed selective twelve-module source-reviewed schema','fixed twenty-one-module source-reviewed schema'),
 ("self.p['module_count'] == 12","self.p['module_count'] == 21"),
 ('exact twelve remaining modules in dependency order','exact twenty-one new modules in dependency order'),
 ('only twelve remaining mathematical targets','only twenty-one new mathematical targets'),
 ("len(audited) == 50, 'exact50 public endpoints across twelve remaining modules'","len(audited) == 43, 'exact43 public endpoints across twenty-one new modules'"),
 ("== 91,\n                'exact91 accepted P196 dependencies'","== 93,\n                'exact93 accepted P196 dependencies'"),
 ("'A6 original ledger': 28","'A6 original ledger': 29"),
 ("'Gate12 original accepted report; exact source/object key reused': 61","'Gate12 original accepted report; exact source/object key reused': 62"),
 ("== 62,\n                'exact62 accepted research dependencies'","== 68,\n                'exact68 accepted research dependencies'"),
 ('candidate_module_count=12, audited_declaration_count=50','candidate_module_count=21, audited_declaration_count=43'),
 ('accepted_research_dependency_count=62, accepted_phase_dependency_count=0','accepted_research_dependency_count=68, accepted_phase_dependency_count=7, accepted_sharp_guard_dependency_count=1'),
 ('exact complete closure: twelve remaining,91 accepted P196,62 research,zero phase imports','exact complete closure: twenty-one new,93 accepted P196,68 research,7 phase and1 guard imports'),
 ("self.report['proof_module_compilations'] == 12","self.report['proof_module_compilations'] == 21"),
 ("self.report['mathematical_module_replays'] == 12","self.report['mathematical_module_replays'] == 21"),
 ("self.report['imported_audit_compilations'] == 12","self.report['imported_audit_compilations'] == 21"),
 ("self.report['native_processes_started'] == 36, 'all36 remaining native stages completed'","self.report['native_processes_started'] == 63, 'all63 new native stages completed'"),
 ("self.p['accepted_research_modules'] + self.p['accepted_phase_modules']),","self.p['accepted_research_modules'] + self.p['accepted_phase_modules'] + [self.p['accepted_sharp_guard_module']]),"),
 ('all62 accepted research objects unchanged','all76 accepted research, phase and guard objects unchanged'),
]
for before,after in changes:
    assert before in runner,before
    runner=runner.replace(before,after)
for call in ['check_latest_partial_failure','check_prior_restoration_failure','check_prior_native_failure']:
    line='        self.'+call+'()\n';assert line in runner;runner=runner.replace(line,'',1)
start=runner.index("        provenance = self.p['original_job_provenance_only_dependencies']")
end=runner.index('        self.sources = {}',start)
runner=runner[:start]+'''        require(self.p['original_job_provenance_only_dependencies'] == [] and
                self.p['original_job_provenance_compatibility'] == {},
                'all93 original prerequisites are actual imports; no provenance exceptions')
'''+runner[end:]
start=runner.index("        require(Counter(r['artifact_label'] for r in research)")
end=runner.index('        self.accepted_research_sources = {}',start)
phase_names=[r['module'] for r in p['accepted_phase_modules']]
phase_block="        require(Counter(r['artifact_label'] for r in research) == "+repr(dict(sorted(Counter(r['artifact_label'] for r in research).items())))+",\n                'exact original accepted research families and selected seven new accepted inputs')\n"
phase_block+="        phase = self.p['accepted_phase_modules']\n        require([row['module'] for row in phase] == "+repr(phase_names)+",\n                'exact seven original phase-carried objects, with unchanged original limits')\n"
phase_block+='''        guard = self.p['accepted_sharp_guard_module']
        require(guard['module'] == 'P196Research70.BSharpFrontierTime' and
                guard['imports'] == ['P196Research70.BDeltaOneClockResidue'],
                'one separate already accepted R70 sharp-frontier guard')
        accepted_names = [row['module'] for row in deps + research + phase + [guard]]
        require(len(accepted_names) == len(set(accepted_names)) == 169,
                'disjoint93 P196,68 research,7 phase and1 guard prerequisites')
'''
runner=runner[:start]+phase_block+runner[end:]
runner=runner.replace('for row in research + phase:','for row in research + phase + [guard]:',1)
start=runner.index('    def check_latest_partial_failure(self):')
end=runner.index('    def check_closure(self, use_restored):',start)
runner=runner[:start]+'''    def restore_accepted_phase(self):
        AcceptedPhase.restore_accepted_phase(self)
        self.restore_accepted_sharp_guard()

'''+runner[end:]
start=runner.index("        self.report.update(status='THIRTEENTH_PROFILES_RESIDUE_AND_CONTROL_GATES_PASSED'")
end=runner.index('        self.save()',start)
runner=runner[:start]+'''        self.report.update(status='FOURTEENTH_HISTORY_FILTER_AND_GUARD_GATES_PASSED', phase='complete',
            complete_certificate_verified=False, fourteenth_requested_interfaces_verified=True,
            conditional_actual196_history_interfaces_verified=True,
            local_prefix_control_interfaces_verified=True,
            all_requested_module_gates_passed=True, canonical_whole_project_pass=False,
            dependency_replays=0, dependency_proof_compilations=0,
            unconditional_fourteenth_branch_excluded=False, p196_proved_or_disproved=False)
'''+runner[end:]
ast.parse(runner);write('runner.py',runner.encode())

all_sources={}
for row in p['modules']+research+p['accepted_phase_modules']+[p['accepted_sharp_guard_module']]:
    raw=(GATE/row['source_file']).read_bytes();assert len(raw)==row['source_bytes'] and sha(raw)==row['source_sha256']
    imports=re.findall(r'^import\s+([^\s]+)',raw.decode(),re.M)
    if 'imports' in row:assert imports==row['imports']
    all_sources[row['module']]=imports
needed=set();remaining=list(order)
while remaining:
    m=remaining.pop()
    if m in needed:continue
    needed.add(m)
    if m in all_sources:remaining.extend(all_sources[m])
    elif m in dependency_map:remaining.extend(dependency_map[m]['imports'])
    else:assert m in ['Std','Lean','Init'] or m.startswith(('Std.','Lean.','Init.')),m
project={m for m in needed if not(m in ['Std','Lean','Init'] or m.startswith(('Std.','Lean.','Init.')))}
assert project==set(all_sources)|set(dependency_map) and len(project)==190
save(GATE/'source_closure.json',dict(new_targets=21,new_public_endpoints=43,
    accepted_p196=93,accepted_research=68,accepted_phase=7,accepted_sharp_guard=1,
    accepted_dependencies=169,source_imports=all_sources,exact_required_p196=sorted(dependency_map),
    original_job_provenance_only_dependencies=[],original_job_provenance_compatibility={},
    all_required_previously_pending_objects_now_genuinely_accepted=True,new_native_processes=0))
write('README.md',b'''# Fourteenth history and filter verification packet

This held independent gate verifies exactly21 new modules and43 complete-type public endpoints. Its required imports are exactly93 already accepted P196 modules,68 accepted research modules, the original7 phase-carried objects, and a separately accepted R70 guard. The seven previously pending thirteenth dependencies now have genuine source/object/three-stage acceptance from run51687877016; they are reused without any native repetition. The earlier Signature result is reused with its exact original full-type audit and failed aggregate preserved.

Both formerly unused original provenance rows are now genuine required imports. The exception list and map are empty. The original7 phase objects retain their original evidence and resource limits; the separate R70 guard retains its own600-second/64MiB-stack evidence and exact249 prerequisite identities. No original proof is recompiled or replayed.

Every new target receives strict Lean4.19 compilation, official same-object replay, and a separate complete-type imported audit. Runtime, native process limits, checker invocation, parser, and stop-on-failure behavior are unchanged. All source-only From100/Time113/window packets remain outside this fixed21/43 scope. This packet starts no native process before coordinated review and release. No unconditional branch exclusion or P196 resolution is asserted.
''')
reviews=CI/'source_reviews';reviews.mkdir()
shutil.copyfile(INVENTORY,reviews/'exact_following_source_inventory.json')
for name in ['root_original_acceptance_review.json','root_original_acceptance_review.py','evidence_review.json','accepted_tuples.json','publication_readback.json']:
    shutil.copyfile(ACTUAL/name,reviews/name)
for name in ['root_source_review.json','source_and_original_evidence_review.json','original_root_evidence_review.json','genuine_guard_binding.json','accepted_phase.diff']:
    shutil.copyfile(GUARD/name,reviews/('R70_'+name))
for name in ['runner.py','accepted_research.py','accepted_phase.py']:
    delta=''.join(difflib.unified_diff((OLD/name).read_text().splitlines(True),(GATE/name).read_text().splitlines(True),fromfile='accepted_twelve_gate/'+name,tofile='new_twenty_one_gate/'+name))
    (CI/(name+'.diff')).write_text(delta)
def functions(source):return {n.name:ast.dump(n,include_attributes=False) for n in ast.walk(ast.parse(source)) if isinstance(n,ast.FunctionDef)}
before,after=functions((OLD/'runner.py').read_text()),functions(runner)
unchanged=['run_native','parse_axioms','parse_axioms_text','artifact_path','dedup','main','utc_now','source_file','imports']
assert all(before[n]==after[n] for n in unchanged)
save(CI/'controller_delta.json',dict(status='NEW_SCOPE_SOURCE_ONLY_NATIVE_PENDING',scope=[21,43],
    accepted_closure=[93,68,7,1],unchanged_critical_function_asts=unchanged,
    reused_actual_thirteenth_modules=[r['module'] for r in selected_new],
    original_failed_aggregate_inputs_preserved_by_exact_acceptance_restoration=True,
    guard_helper_exact_sha256=sha(guard_helper),native_processes=0,ref_mutations=0))
p['prepared_files']={f.relative_to(GATE).as_posix():sha(f.read_bytes()) for f in sorted(GATE.rglob('*'))
    if f.is_file() and f.relative_to(GATE).as_posix()!='pins.json' and '__pycache__' not in f.parts}
save(GATE/'pins.json',p)
print(json.dumps(dict(scope=[21,43],accepted_closure=[93,68,7,1],prepared_files=len(p['prepared_files']),
    runner_sha256=sha((GATE/'runner.py').read_bytes()),pins_sha256=sha((GATE/'pins.json').read_bytes()),
    helper_sha256=sha((GATE/'accepted_research.py').read_bytes()),native_processes=0)))
