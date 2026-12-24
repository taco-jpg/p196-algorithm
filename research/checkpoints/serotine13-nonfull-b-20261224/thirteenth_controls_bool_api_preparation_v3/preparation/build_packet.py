from pathlib import Path
import ast,copy,difflib,hashlib,json,shutil
R=Path('/workspace/scratch/4b38b451f007')
old=R/'nonfull_b_thirteenth_controls_provenance_release_v2/gate'
base=R/'nonfull_b_thirteenth_controls_bool_api_v3'
assert not base.exists(), 'preserve earlier preparation'
gate=base/'gate';ci=base/'ci';prep=base/'preparation'
gate.mkdir(parents=True);ci.mkdir();prep.mkdir()
sha=lambda b:hashlib.sha256(b).hexdigest()
save=lambda path,data:path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
p=json.loads((old/'pins.json').read_text());original_p=copy.deepcopy(p)
for name in p['prepared_files']:
 destination=gate/name;destination.parent.mkdir(parents=True,exist_ok=True)
 shutil.copyfile(old/name,destination)
failure=R/'nonfull_b_thirteenth_provenance_run51683070980'
raw_report=json.loads((failure/'evidence/receipt.json').read_text())
assert raw_report['native_processes_started']==1 and len(raw_report['steps'])==1
assert raw_report['steps'][0]['exit']==1 and raw_report['steps'][0]['status']=='FAILED'
assert not any(row['status']=='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' for row in raw_report['modules'])
repair_root=R/'p196_twelfth_residue_signature_repair'
repair_receipt=(repair_root/'source_repair_receipt.json').read_bytes()
assert sha(repair_receipt)=='3da8411ae311107c906cbf041fa6eaaa3190218b7c6ece0037392d4c72e3be8c'
(ci/'source_repair_receipt.json').write_bytes(repair_receipt)
for filename in ['BTwelfthResidueSignature.diff','BThirteenthCenterSearchSpec.diff','root_proof_local_review.json']:
 shutil.copyfile(repair_root/filename,ci/filename)

fragments={
 'BTwelfthResidueSignature':(
  '  apply Bool.and_eq_true.mpr\n  refine ⟨decide_eq_true hr,?_⟩\n',
  '  rw [decide_eq_true hr]\n',
  '750f46c0ea59dd4e0d1a39e3aa7cc4caa2dbf4f2f94f00e0c8700c0c3f8c5f99',
  'OBSERVED_COMPILER_ERROR_REPAIR'),
 'BThirteenthCenterSearchSpec':(
  '  exact Bool.and_eq_true.mpr\n    ⟨decide_eq_true ⟨hg,hlen⟩,\n      canCloseOddResidue12_complete s.node s.residue d hd hr hf⟩\n',
  '  have hh : decide (s.node.grammar = 6 ∧ s.depthCap = 14) = true :=\n    decide_eq_true ⟨hg,hlen⟩\n  change (decide (s.node.grammar = 6 ∧ s.depthCap = 14) &&\n    canCloseOddResidue12 (normalize s.node) s.residue) = true\n  rw [hh]\n  exact canCloseOddResidue12_complete s.node s.residue d hd hr hf\n',
  'de53397020c3ceabc6dfa26bcafc410fa8f7f5265943b208514690d7bc49e97c',
  'PREVENTIVE_SAME_API_REPAIR_UNRUN')}
native=gate/'prior_native_failure';native.mkdir()
for name,source in [('receipt.json',failure/'evidence/receipt.json'),('pins.json',failure/'evidence/pins.json'),('runner.py',failure/'evidence/frozen_packet/runner.py'),('compile.log',failure/'evidence/logs/00_P196Research13.BTwelfthResidueSignature_compile.log')]:
 shutil.copyfile(source,native/name)
p['proof_body_repairs']={}
for short,(before,after,expected,status) in fragments.items():
 module='P196Research13.'+short
 row=next(r for r in p['modules'] if r['module']==module)
 source=(old/row['source_file']).read_bytes()
 repaired=(repair_root/'repaired'/(short+'.lean.txt')).read_bytes()
 assert sha(source)==row['source_sha256'] and sha(repaired)==expected
 assert source.decode().count(before)==1 and source.decode().replace(before,after,1).encode()==repaired
 assert (repair_root/'repaired'/(short+'.ImportedAudit.lean.txt')).read_bytes()==(old/row['audit_file']).read_bytes()
 (native/(short+'.lean.txt')).write_bytes(source)
 (gate/row['source_file']).write_bytes(repaired)
 p['proof_body_repairs'][module]=dict(status=status,original_source_file='prior_native_failure/'+short+'.lean.txt',original_source_sha256=sha(source),original_source_bytes=len(source),repaired_source_sha256=sha(repaired),repaired_source_bytes=len(repaired),before=before,after=after,audit_sha256=row['audit_sha256'])
 row['source_sha256']=sha(repaired);row['source_bytes']=len(repaired)

p['latest_failed_native_execution']=dict(run_id=51683070980,run_attempt=1,source_commit='dd490a104678958f0c6a5bd54c5070a22d86754b',artifact_id=17807711393,zip_sha256='d39f4756e957c3ad21be75a7934593256e364227866f9c1ca10809d81d47004e',aggregate_status='FAILED',failed_phase='00_P196Research13.BTwelfthResidueSignature_compile',failed_module='P196Research13.BTwelfthResidueSignature',error=raw_report['error'],original_native_processes=1,accepted_modules=[],permanent_carrier='06571620ba562eba15de7c19cb0a9ddf5d8ea112',files={f.name:dict(path=f.relative_to(gate).as_posix(),bytes=f.stat().st_size,sha256=sha(f.read_bytes())) for f in sorted(native.iterdir())})
p['preparation_hold']=True
p['schema']='p196-r13-thirteenth-controls-bool-api-v3'
p['workflow_file']='serotine13-thirteenth-controls-bool-api.yml'
p['prior_source_checkpoint']='06571620ba562eba15de7c19cb0a9ddf5d8ea112'
runner=(gate/'runner.py').read_text()
runner=runner.replace("'p196-r13-thirteenth-controls-provenance-v2'","'p196-r13-thirteenth-controls-bool-api-v3'")
runner=runner.replace("'serotine13-thirteenth-controls-provenance.yml'","'serotine13-thirteenth-controls-bool-api.yml'")
needle="        self.check_prior_restoration_failure()\n"
assert runner.count(needle)==1;runner=runner.replace(needle,needle+"        self.check_prior_native_failure()\n")
needle="        for key in ['modules', 'dependencies', 'accepted_research_modules',\n"
replacement="        self.check_original_module_rows(original)\n        for key in ['dependencies', 'accepted_research_modules',\n"
assert runner.count(needle)==1;runner=runner.replace(needle,replacement)

methods="""    def check_original_module_rows(self, original):
        repairs = self.p['proof_body_repairs']
        require(set(repairs) == {'P196Research13.BTwelfthResidueSignature',
                                'P196Research13.BThirteenthCenterSearchSpec'},
                'only the two reviewed proof-local Bool API repairs')
        require(len(original['modules']) == len(self.p['modules']) == 13,
                'same thirteen original targets')
        for current, prior in zip(self.p['modules'], original['modules']):
            module = current['module']
            if module not in repairs:
                require(current == prior, 'unchanged other mathematical target: ' + module)
                continue
            fix = repairs[module]
            old_source = self.source_file(fix['original_source_file']).read_bytes()
            new_source = self.source_file(current['source_file']).read_bytes()
            require(len(old_source) == fix['original_source_bytes'] == prior['source_bytes'] and
                    digest(old_source) == fix['original_source_sha256'] == prior['source_sha256'],
                    'exact original failed or unrun mathematical source')
            require(len(new_source) == fix['repaired_source_bytes'] == current['source_bytes'] and
                    digest(new_source) == fix['repaired_source_sha256'] == current['source_sha256'],
                    'exact reviewed proof-local replacement source')
            require(old_source.decode().count(fix['before']) == 1 and
                    old_source.decode().replace(fix['before'], fix['after'], 1).encode() == new_source,
                    'only the exact reviewed proof fragment changes')
            restored = dict(current)
            restored.update(source_sha256=fix['original_source_sha256'],
                            source_bytes=fix['original_source_bytes'])
            require(restored == prior and current['audit_sha256'] == fix['audit_sha256'],
                    'unchanged imports, theorem inventory and full typed audit')
        require(repairs['P196Research13.BTwelfthResidueSignature']['status'] ==
                'OBSERVED_COMPILER_ERROR_REPAIR' and
                repairs['P196Research13.BThirteenthCenterSearchSpec']['status'] ==
                'PREVENTIVE_SAME_API_REPAIR_UNRUN',
                'observed failure and predictive unrun repair remain distinct')

"""

methods += """    def check_prior_native_failure(self):
        pin = self.p['latest_failed_native_execution']
        raw = {}
        for name, identity in pin['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original one-process compiler failure input')
            raw[name] = data
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        require(report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']),
                'genuine original failed native run/source/attempt')
        require(report['status'] == pin['aggregate_status'] == 'FAILED' and
                report['phase'] == pin['failed_phase'] and report['error'] == pin['error'],
                'preserve actual original compiler failure')
        require(report['pins_sha256'] == digest(raw['pins.json']) and
                report['runner_sha256'] == digest(raw['runner.py']), 'original executed controller')
        require(report['native_processes_started'] == pin['original_native_processes'] == 1 and
                len(report['steps']) == len(report['modules']) == 1 and pin['accepted_modules'] == [],
                'one actual failed compilation and no accepted new module')
        state, step = report['modules'][0], report['steps'][0]
        require(state['module'] == pin['failed_module'] ==
                'P196Research13.BTwelfthResidueSignature' and state['status'] == 'STARTING',
                'only the first target started before failure')
        require(step['label'] == pin['failed_phase'] and step['status'] == 'FAILED' and
                step['exit'] == 1 and not step['wall_timeout'] and
                step['limits'] == self.p['resource_limits'] and
                step['log_sha256'] == digest(raw['compile.log']), 'genuine failed command/log/limits')
        require(all(report[key] == 0 for key in ['proof_module_compilations',
                'mathematical_module_replays', 'imported_audit_compilations']),
                'no completed original module gate is repeated')
        command = step['command']
        require(Path(command[0]).name == 'lean' and '-j1' in command and
                '-DwarningAsError=true' in command and '-o' in command and
                command[-1].endswith('P196Research13/BTwelfthResidueSignature.lean'),
                'original strict compilation of the exact failed target')
        require("unknown constant 'Bool.and_eq_true.mpr'" in raw['compile.log'].decode(),
                'observed API error remains original failed evidence')
        self.check_original_module_rows(original)
        for key in ['dependencies', 'accepted_research_modules', 'accepted_research_artifacts',
                    'accepted_phase_modules', 'runtime', 'toolchain', 'resource_limits',
                    'allowed_axioms', 'scope', 'original_job_provenance_only_dependencies',
                    'original_job_provenance_compatibility', 'prior_restoration_failure']:
            require(self.p[key] == original[key], 'unchanged accepted input/native control: ' + key)
        self.report['latest_failed_native_execution'] = pin
        self.report['latest_failed_native_execution_preserved'] = True

"""
needle="    def restore_accepted_phase(self):\n"
assert runner.count(needle)==1;runner=runner.replace(needle,methods+needle)
(gate/'runner.py').write_text(runner)

(gate/'README.md').write_text("""# Thirteenth controls: two proof-local Bool API repairs

This held continuation keeps 13 modules 和 54 full typed audits. The first Signature compilation failed in run51683070980 on Bool.and_eq_true.mpr; no new module was accepted. Original artifact carrier06571620 preserves that failure.

Only two reviewed proof fragments change. Signature rewrites decide_eq_true hr before its existing List.any witness. The unrun SearchSpec rewrites an explicit decide=True fact before the existing centre-completeness theorem; this is predictive correction, not an observed SearchSpec failure. All theorem types, imports, definitions, endpoint lists 和 audit bytes remain exact.

Both original failures are hash-bound. The provenance correction, four identity/runtime helpers, current91 P196+61research imports, limits, native commands, parser, dedup 和 main remain unchanged. No accepted stage is rerun; all39 requested fresh native stages remain pending.
""")
for key in ['dependencies','accepted_research_modules','accepted_research_artifacts','accepted_phase_modules','runtime','resource_limits','toolchain','allowed_axioms','scope','original_job_provenance_only_dependencies','original_job_provenance_compatibility','prior_restoration_failure']:
 assert p[key]==original_p[key],key
for row,prior in zip(p['modules'],original_p['modules']):
 restored=dict(row)
 if row['module'] in p['proof_body_repairs']:
  fix=p['proof_body_repairs'][row['module']]
  restored.update(source_bytes=fix['original_source_bytes'],source_sha256=fix['original_source_sha256'])
 assert restored==prior
 assert (gate/row['audit_file']).read_bytes()==(old/row['audit_file']).read_bytes()
helpers=['accepted_objects.py','accepted_research.py','accepted_phase.py','runtime_reuse.py']
for name in helpers:assert (gate/name).read_bytes()==(old/name).read_bytes()
ast.parse(runner)
def functions(path):
 return {x.name:ast.dump(x,include_attributes=False) for x in ast.walk(ast.parse(path.read_text())) if isinstance(x,ast.FunctionDef)}
before,after=functions(old/'runner.py'),functions(gate/'runner.py')
unchanged=['run_native','parse_axioms','parse_axioms_text','artifact_path','dedup','main','utc_now','source_file','check_closure','verify_candidates','restore_accepted_phase']
assert all(before[name]==after[name] for name in unchanged)
(ci/'runner.py.diff').write_text(''.join(difflib.unified_diff((old/'runner.py').read_text().splitlines(True),runner.splitlines(True),fromfile='actual_provenance_v2/runner.py',tofile='bool_api_v3/runner.py')))
p['prepared_files']={name:sha((gate/name).read_bytes()) for name in sorted(set(original_p['prepared_files']) | {f.relative_to(gate).as_posix() for f in native.iterdir()})}
save(gate/'pins.json',p)
assert sha((ci/'root_proof_local_review.json').read_bytes())=='90bc341fe4f38a94b7ffae18d62f8928a1e8a877a3281242ab9c8a7ca350013a'
save(ci/'controller_delta.json',dict(status='TWO_EXACT_PROOF_FRAGMENT_REPAIRS_PREPARED_NATIVE_PENDING',original_failed_run=51683070980,original_accepted_modules=0,original_actual_failed_native_processes=1,scope=[13,54],current_accepted_closure=[91,61,0],source_repairs=p['proof_body_repairs'],full_type_audit_files_unchanged=13,full_type_examples_unchanged=54,unchanged_helpers={name:sha((gate/name).read_bytes()) for name in helpers},unchanged_function_asts=unchanged,new_native_processes=0,ref_mutations=0))
print(json.dumps(dict(base=str(base),runner_sha256=sha((gate/'runner.py').read_bytes()),pins_sha256=sha((gate/'pins.json').read_bytes()),prepared_files=len(p['prepared_files']),scope=[13,54],new_native_processes=0)))
