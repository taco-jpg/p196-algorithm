from pathlib import Path
import ast,copy,difflib,hashlib,json,shutil,zipfile
R=Path('/workspace/scratch/4b38b451f007')
old=R/'nonfull_b_thirteenth_controls_release_v1/gate'
base=R/'nonfull_b_thirteenth_controls_provenance_v2'
gate=base/'gate';ci=base/'ci';prep=base/'preparation'
assert not base.exists(), 'do not overwrite an earlier preparation'
gate.mkdir(parents=True);ci.mkdir();prep.mkdir()
p=json.loads((old/'pins.json').read_text())
for name in p['prepared_files']:
 f=old/name;d=gate/name;d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,d)
sha=lambda b:hashlib.sha256(b).hexdigest()
save=lambda path,obj:path.write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
failure=R/'nonfull_b_thirteenth_run51680417434'
failure_report=json.loads((failure/'evidence/receipt.json').read_text())
assert failure_report['native_processes_started']==0 and failure_report['steps']==[] and failure_report['modules']==[]
root_review=R/'p196_thirteenth_provenance_review_v1/original_selected_closure_review.json'
assert sha(root_review.read_bytes())=='7b56945becc37b08dad1088553fad63589bbff4235c98eb9c74dba7824495ab5'
review=json.loads(root_review.read_text())
records=json.loads((failure/'restoration_failure_review.json').read_text())['unused_original_provenance_records']
assert [r['module'] for r in records]==['P196.Direct196Overflow.ZeroGapBValue','P196.Foundations.IncomingCarry']
p['original_job_provenance_only_dependencies']=records
p['original_job_provenance_compatibility']={}
for carrier in review['carriers']:
 label=carrier['label'];pin=p['accepted_research_artifacts'][label]
 assert carrier['pins_sha256']==pin['pins_sha256']
 assert carrier['receipt_sha256']==pin['receipt_sha256']
 assert sorted(carrier['selected_modules'])==sorted(r['module'] for r in p['accepted_research_modules'] if r['artifact_label']==label)
 assert carrier['unused_original_records']=={r['module']:r for r in records}
 assert set(carrier['selected_original_p196_closure'])<=set(r['module'] for r in p['dependencies'])
 assert not set(carrier['selected_original_p196_closure'])&set(r['module'] for r in records)
 p['original_job_provenance_compatibility'][label]=dict(original_pin=copy.deepcopy(pin),unused_original_dependencies=copy.deepcopy(records),selected_modules=carrier['selected_modules'])
frozen=gate/'prior_restoration_failure';frozen.mkdir()
for name,source in [('receipt.json',failure/'evidence/receipt.json'),('pins.json',failure/'evidence/pins.json'),('runner.py',failure/'evidence/frozen_packet/runner.py')]:
 shutil.copyfile(source,frozen/name)
provenance=gate/'provenance';provenance.mkdir()
shutil.copyfile(root_review,provenance/root_review.name)
p['prior_restoration_failure']=dict(run_id=51680417434,run_attempt=1,source_commit='d5f55f6d918dc5eee6933b9f3c84e6d6604b85d1',artifact_id=17805479900,zip_sha256='7a17dc32da528be0d9dcf01592b14834f8c7dfd51644e83b5984fb19924e0dca',aggregate_status='FAILED',failed_phase='accepted_research_identity',error='ValueError: original research P196 dependencies are exact current accepted subset',new_native_processes=0,accepted_modules=[],permanent_carrier='ee1e3d3981af4839e2e22114856c0e071ba9b7b1',files={name:dict(path='prior_restoration_failure/'+name,bytes=(frozen/name).stat().st_size,sha256=sha((frozen/name).read_bytes())) for name in ['receipt.json','pins.json','runner.py']})
p['preparation_hold']=True
p['schema']='p196-r13-thirteenth-controls-provenance-v2'
p['workflow_file']='serotine13-thirteenth-controls-provenance.yml'
p['prior_source_checkpoint']='ee1e3d3981af4839e2e22114856c0e071ba9b7b1'
# Current mathematical scope, dependencies, runtime, sources and imported audits remain exact.
original_p=json.loads((old/'pins.json').read_text())
for key in ['modules','dependencies','accepted_research_modules','accepted_research_artifacts','accepted_phase_modules','runtime','resource_limits','toolchain','allowed_axioms','scope']:
 assert p[key]==original_p[key],key

objects=(gate/'accepted_objects.py').read_text()
before="""            for pin in self.p['dependencies']:
"""
after="""            provenance = self.p['original_job_provenance_only_dependencies']
            require([pin['module'] for pin in provenance] == [
                'P196.Direct196Overflow.ZeroGapBValue', 'P196.Foundations.IncomingCarry'],
                'only the two observed unused original-job provenance records')
            provenance_names = {pin['module'] for pin in provenance}
            require(not provenance_names.intersection(pin['module'] for pin in self.p['dependencies']),
                    'provenance-only records are outside the current mathematical closure')
            self.validated_provenance_only_dependencies = {}
            for pin in self.p['dependencies'] + provenance:
"""
assert objects.count(before)==1;objects=objects.replace(before,after)
before="""                local = self.object_root / Path(*module.split('.'))
"""
after="""                if module in provenance_names:
                    # Same original byte/key checks, with no current source/object/trace copy.
                    self.validated_provenance_only_dependencies[module] = pin
                    continue
                local = self.object_root / Path(*module.split('.'))
"""
assert objects.count(before)==1;objects=objects.replace(before,after)
before="""            self.report['accepted_dependencies'] = checked
"""
after="""            require(set(self.validated_provenance_only_dependencies) == provenance_names,
                    'both provenance-only records passed their original acceptance checks')
            self.report['original_job_provenance_only_dependencies'] = provenance
            self.report['provenance_only_objects_materialized'] = 0
            self.report['provenance_only_native_stages'] = 0
            self.report['accepted_dependencies'] = checked
"""
assert objects.count(before)==1;objects=objects.replace(before,after)
(gate/'accepted_objects.py').write_text(objects)

research=(gate/'accepted_research.py').read_text()
before="""                all_deps = {r['module']: r for r in self.p['dependencies']}
                require(all(all_deps.get(r['module']) == r for r in original_pins['dependencies']),
                        'original research P196 dependencies are exact current accepted subset')
"""
after="""                self.check_original_dependency_provenance(label, pin, original_pins)
"""
assert research.count(before)==1;research=research.replace(before,after)
method="""    def check_original_dependency_provenance(self, label, pin, original_pins):
        current = {row['module']: row for row in self.p['dependencies']}
        original = {row['module']: row for row in original_pins['dependencies']}
        require(len(original) == len(original_pins['dependencies']),
                'unique original-job P196 provenance records')
        common = {module: row for module, row in original.items() if module in current}
        require(all(current[module] == row for module, row in common.items()),
                'every shared original prerequisite retains its complete accepted tuple')
        extra = {module: row for module, row in original.items() if module not in current}
        rule = self.p['original_job_provenance_compatibility'].get(label)
        if rule is None:
            require(not extra, 'no unreviewed original-job provenance exception')
        else:
            require(rule['original_pin'] == pin, 'exception bound to the exact original artifact/pins')
            allowed = {row['module']: row for row in rule['unused_original_dependencies']}
            require(extra == allowed == self.validated_provenance_only_dependencies,
                    'only the two independently accepted unused original provenance tuples')
            selected = [row['module'] for row in self.p['accepted_research_modules']
                        if row['artifact_label'] == label]
            require(sorted(selected) == sorted(rule['selected_modules']), 'exact independently reviewed selected closure')
        self.report.setdefault('original_job_provenance_checks', []).append({
            'artifact_label': label, 'original_pins_sha256': pin['pins_sha256'],
            'original_p196_count': len(original), 'current_exact_rows': len(common),
            'unused_original_provenance_only': sorted(extra),
            'unused_objects_materialized': 0, 'native_processes': 0})
        self.save()

"""
research=research.replace("class AcceptedResearch:\n", "class AcceptedResearch:\n"+method)
(gate/'accepted_research.py').write_text(research)

runner=(gate/'runner.py').read_text()
runner=runner.replace("'p196-r13-thirteenth-controls-v1'","'p196-r13-thirteenth-controls-provenance-v2'")
runner=runner.replace("'serotine13-thirteenth-controls.yml'","'serotine13-thirteenth-controls-provenance.yml'")
before="""        self.sources = {}
"""
after="""        self.check_prior_restoration_failure()
        provenance = self.p['original_job_provenance_only_dependencies']
        require([row['module'] for row in provenance] == [
            'P196.Direct196Overflow.ZeroGapBValue', 'P196.Foundations.IncomingCarry'],
            'fixed two unused original-job provenance records')
        rules = self.p['original_job_provenance_compatibility']
        require(set(rules) == {'accepted_twelfth_control', 'accepted_twelfth_profiles',
                              'accepted_twelfth_prefix_interfaces'},
                'only the three observed original93-module carriers')
        for label, rule in rules.items():
            require(rule['original_pin'] == self.p['accepted_research_artifacts'][label] and
                    rule['unused_original_dependencies'] == provenance,
                    'per-original-pin exact provenance whitelist')
        self.sources = {}
"""
assert runner.count(before)==1;runner=runner.replace(before,after)
method="""    def check_prior_restoration_failure(self):
        pin = self.p['prior_restoration_failure']
        raw = {}
        for name, identity in pin['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original zero-native restoration failure input')
            raw[name] = data
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        require(report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']),
                'original failed workflow identity')
        require(report['status'] == pin['aggregate_status'] == 'FAILED' and
                report['phase'] == pin['failed_phase'] == 'accepted_research_identity' and
                report['error'] == pin['error'], 'preserve the exact original restoration error')
        require(report['native_processes_started'] == pin['new_native_processes'] == 0 and
                report['steps'] == report['modules'] == pin['accepted_modules'] == [],
                'original run accepted no new module and started no native process')
        require(report['pins_sha256'] == digest(raw['pins.json']) and
                report['runner_sha256'] == digest(raw['runner.py']), 'original executed controller identity')
        for key in ['modules', 'dependencies', 'accepted_research_modules',
                    'accepted_research_artifacts', 'accepted_phase_modules',
                    'runtime', 'toolchain', 'resource_limits', 'allowed_axioms', 'scope']:
            require(self.p[key] == original[key],
                    'unchanged mathematical/native scope after provenance-only repair: ' + key)
        self.report['prior_restoration_failure'] = pin
        self.report['prior_restoration_failure_preserved'] = True

"""
needle="    def restore_accepted_phase(self):\n"
assert runner.count(needle)==1;runner=runner.replace(needle,method+needle)
(gate/'runner.py').write_text(runner)
(gate/'README.md').write_text("""# Thirteenth controls: original-provenance compatibility correction

This held packet preserves the same 13 new mathematical sources, 54 full-type imported audits, 91 current P196 prerequisites, 61 accepted research objects, runtime, 8 GiB/1200 s native limits, 和 exact native/parser/dedup implementation.

The original run51680417434 failed during accepted_research_identity before any new native process. Its raw receipt, executed pins/runner, original complete artifact carrier, 和 exact failure are bound here. No new mathematical target from that run is accepted or omitted.

Only three exact original research carriers include two historical P196 provenance rows absent from the selected mathematical closure: ZeroGapBValue 和 IncomingCarry. The existing original source/object/trace byte, kernel-key, source-report 和 ledger checks validate both rows. They are recorded separately; no current .lean, .olean or .trace is materialized for them, 和 no native process runs for them. Every shared original prerequisite retains its entire current accepted tuple. Unknown original exceptions, mismatched rows, different original pins, 和 changed selected modules fail closed.

The independent original-selected-closure review is preserved. All selected research source hashes must still equal the genuine original source hashes; the unchanged complete source-closure check requires exactly 91 P196 和 61 research prerequisites. This correction makes no theorem claim. The requested 39 new native stages remain pending.
""")
for name in ['runner.py','accepted_objects.py','accepted_research.py']:
 ast.parse((gate/name).read_text())
 (ci/(name+'.diff')).write_text(''.join(difflib.unified_diff((old/name).read_text().splitlines(True),(gate/name).read_text().splitlines(True),fromfile='original/'+name,tofile='provenance_v2/'+name)))
def ast_functions(path):
 tree=ast.parse(path.read_text())
 return {node.name:ast.dump(node,include_attributes=False) for node in ast.walk(tree) if isinstance(node,(ast.FunctionDef,ast.AsyncFunctionDef))}
before=ast_functions(old/'runner.py');after=ast_functions(gate/'runner.py')
unchanged=['run_native','parse_axioms','parse_axioms_text','artifact_path','dedup','main','utc_now','source_file','check_closure','verify_candidates','restore_accepted_phase']
assert all(before[name]==after[name] for name in unchanged)
for row in p['modules']:
 for key in ['source_file','audit_file']:
  assert (gate/row[key]).read_bytes()==(old/row[key]).read_bytes()
for name in ['runtime_reuse.py','accepted_phase.py']:
 assert (gate/name).read_bytes()==(old/name).read_bytes()
p['prepared_files']={name:sha((gate/name).read_bytes()) for name in sorted(set(original_p['prepared_files']) | {x.relative_to(gate).as_posix() for x in frozen.iterdir()} | {x.relative_to(gate).as_posix() for x in provenance.iterdir()})}
save(gate/'pins.json',p)
save(ci/'controller_delta.json',dict(status='SOURCE_ONLY_PROVENANCE_REPAIR_PREPARED',original_run=51680417434,original_failure_carrier='ee1e3d3981af4839e2e22114856c0e071ba9b7b1',scope=[13,54],mathematical_source_files_changed=0,imported_audit_files_changed=0,current_p196_count=91,current_research_count=61,provenance_only_records=records,compatible_original_carriers=p['original_job_provenance_compatibility'],native_processes=0,unchanged_function_asts=unchanged,unchanged_helpers=['runtime_reuse.py','accepted_phase.py'],root_selected_closure_review_sha256=sha(root_review.read_bytes())))
print(json.dumps(dict(base=str(base),runner_sha256=sha((gate/'runner.py').read_bytes()),pins_sha256=sha((gate/'pins.json').read_bytes()),research_helper_sha256=sha((gate/'accepted_research.py').read_bytes()),objects_helper_sha256=sha((gate/'accepted_objects.py').read_bytes()),prepared_files=len(p['prepared_files']),scope=[13,54])))
