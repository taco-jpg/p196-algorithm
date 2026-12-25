"""Restore exact accepted research objects and genuine evidence, without native replay."""
import json
import re
from pathlib import Path
from runtime_reuse import digest, require


class AcceptedResearch:
    def check_original_full_type_audit(self, row, target, audit):
        binding = row['full_type_audit']
        require(isinstance(binding, dict) and set(binding) == {
                    'schema', 'file', 'bytes', 'sha256', 'typed_examples'},
                'explicit complete full-type audit identity')
        require(binding['schema'] == 'original-full-type-audit-v1',
                'only the reviewed full-type audit format')
        require(isinstance(binding['file'], str) and binding['file'] and
                not Path(binding['file']).is_absolute() and
                '..' not in Path(binding['file']).parts and
                Path(binding['file']).parts[0] == 'accepted_research_audits',
                'current frozen accepted-audit reference')
        require(target['module'] == row['module'] and
                target['audited_endpoints'] == row['audited_endpoints'] and
                len(row['audited_endpoints']) == len(set(row['audited_endpoints'])),
                'same original full-type module and ordered unique endpoints')
        require(len(audit) == target['audit_bytes'] == binding['bytes'] and
                digest(audit) == target['audit_sha256'] == binding['sha256'] and
                self.p['prepared_files'].get(binding['file']) == binding['sha256'],
                'original target audit bytes and hash match the current frozen identity')
        require(self.source_file(binding['file']).read_bytes() == audit,
                'byte-identical original and current frozen full-type audit')
        require(target['typed_examples'] == binding['typed_examples'] ==
                len(row['audited_endpoints']) and binding['typed_examples'] > 0,
                'one original complete-type example per exact public endpoint')
        text = audit.decode('utf-8')
        require(re.findall(r'^import[ \t]+([^\r\n]+)', text, flags=re.M) == [row['module']] and
                re.findall(r'^#print axioms ([A-Za-z0-9_.]+)[ \t]*$', text, flags=re.M) ==
                    row['audited_endpoints'] and
                len(re.findall(r'^example\b', text, flags=re.M)) == binding['typed_examples'],
                'unchanged original import, complete-type examples and printed targets')

    def check_original_dependency_provenance(self, label, pin, original_pins):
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

    def restore_accepted_research(self):
        self.report['phase'] = 'accepted_research_identity'
        self.save()
        selected = self.p['accepted_research_modules']
        restored = []
        for label, pin in self.p['accepted_research_artifacts'].items():
            with self.open_zip(self.artifact_path(label, pin)) as z:
                report_raw = z.read('receipt.json')
                original_pins_raw = z.read('pins.json')
                original_runner = z.read('frozen_packet/runner.py')
                require(digest(report_raw) == pin['receipt_sha256'] and
                        digest(original_pins_raw) == pin['pins_sha256'] and
                        digest(original_runner) == pin['runner_sha256'],
                        'exact accepted research controller and raw evidence')
                report, original_pins = json.loads(report_raw), json.loads(original_pins_raw)
                require(report['workflow_commit'] == pin['source_commit'] and
                        str(report['workflow_run']) == str(pin['run_id']) and
                        str(report['workflow_attempt']) == str(pin['run_attempt']),
                        'original research run/source/attempt')
                require(report['status'] == pin['aggregate_status'],
                        'preserve original aggregate, including the later control failure')
                require(report['pins_sha256'] == digest(original_pins_raw) and
                        report['runner_sha256'] == digest(original_runner), 'executed original inputs')
                require(original_pins['runtime'] == self.p['runtime'] and
                        original_pins['toolchain'] == self.p['toolchain'], 'same official research runtime')
                require(report['runtime_reuse']['checker_sha256'] == self.p['runtime']['checker_sha256'] and
                        report['runtime_reuse']['compiler_sha256'] == self.p['runtime']['compiler_sha256'] and
                        report['runtime_reuse']['checker_source_commit'] == self.p['runtime']['checker_source_commit'],
                        'same recorded compiler and official checker')
                self.check_original_dependency_provenance(label, pin, original_pins)
                targets = {r['module']: r for r in original_pins['modules']}
                states = {r['module']: r for r in report['modules']}
                steps = {r['label']: r for r in report['steps']}
                require(len(states) == len(report['modules']) and len(steps) == len(report['steps']),
                        'unique original module and native stage records')
                saved = self.output / 'original_research_evidence' / label
                saved.mkdir(parents=True, exist_ok=True)
                for name, data in [('receipt.json', report_raw), ('pins.json', original_pins_raw),
                                   ('runner.py', original_runner)]:
                    (saved / name).write_bytes(data)
                for row in [r for r in selected if r['artifact_label'] == label]:
                    module = row['module']
                    target, state = targets[module], states[module]
                    source = z.read(row['source_file_in_artifact'])
                    obj = z.read(row['object_file_in_artifact'])
                    require(source == self.source_file(row['source_file']).read_bytes() and
                            len(source) == row['source_bytes'] and
                            digest(source) == row['source_sha256'] == target['source_sha256'] == state['source_sha256'],
                            'exact already accepted research source: ' + module)
                    object_hash = digest(obj)
                    require(len(obj) == row['object_bytes'] and object_hash == row['object_sha256'],
                            'exact accepted research object: ' + module)
                    require(state['status'] == row['module_status'], 'actual selected module status')
                    audit = z.read('frozen_packet/' + target['audit_file'])
                    if 'full_type_audit' in row:
                        self.check_original_full_type_audit(row, target, audit)
                    else:
                        expected_audit = 'import ' + module + '\n' + ''.join(
                            '#print axioms ' + name + '\n' for name in row['audited_endpoints'])
                        require(audit.decode() == expected_audit and
                                target['audited_endpoints'] == row['audited_endpoints'], 'exact original imported audit')
                    if state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED':
                        require(state['same_object'] is True and all(state[k] == object_hash for k in [
                            'object_sha256_before_replay', 'object_sha256_after_replay', 'object_sha256_after_audit']),
                            'same accepted object across all original gates')
                        index = next(i for i, r in enumerate(original_pins['modules']) if r['module'] == module)
                        prefix = str(index).zfill(2) + '_' + module
                        for phase in ['compile', 'replay', 'imported_audit']:
                            stage = steps[prefix + '_' + phase]
                            log_name = 'logs/' + prefix + '_' + phase + '.log'
                            log = z.read(log_name)
                            require(stage['status'] == 'PASSED' and stage['exit'] == 0 and
                                    not stage['wall_timeout'] and stage['limits'] == self.p['resource_limits'] and
                                    digest(log) == stage['log_sha256'], 'genuine completed original native stage')
                            command = stage['command']
                            if phase == 'replay':
                                require(len(command) == 2 and Path(command[0]).name == 'lean4checker' and
                                        command[1] == module, 'original sole explicit module replay')
                            elif phase == 'compile':
                                require(Path(command[0]).name == 'lean' and '-o' in command and
                                        command[-1].endswith(module.replace('.', '/') + '.lean'),
                                        'original exact mathematical source compilation')
                            else:
                                require(Path(command[0]).name == 'lean' and '-o' not in command,
                                        'original separate imported audit')
                                require(self.parse_axioms_text(log.decode()) == state['axioms'],
                                        'actual original axiom stdout')
                            destination = saved / log_name
                            destination.parent.mkdir(parents=True, exist_ok=True)
                            destination.write_bytes(log)
                    else:
                        require(label == 'accepted_history_core' and module in [
                            'DeltaOneTripleOverflowDefs', 'DeltaOneTripleOverflowWeights'] and
                            state['status'] == 'PRIOR_COMPILE_REPLAY_IMPORTED_AUDIT_REUSED',
                            'only the two established original-stage reuse cases')
                        prior = state['prior_native_stage_evidence']
                        require(state['restored_object_sha256'] == prior['object_sha256'] == object_hash and
                                prior['source_sha256'] == row['source_sha256'] and
                                state['new_native_stages'] == prior['new_native_processes'] == 0,
                                'same unchanged previously accepted source/object')
                        require(prior['original_aggregate_status'] == 'FAILED' and
                                prior['original_aggregate_failure_preserved'] is True,
                                'preserve historical failed aggregate and successful subresult distinction')
                        prior_pin = original_pins['prior_completed_candidates']
                        for name, identity in prior_pin['files'].items():
                            data = z.read('original_candidate_evidence/' + name)
                            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                                    'exact original prior-stage evidence')
                            destination = saved / 'original_candidate_evidence' / name
                            destination.parent.mkdir(parents=True, exist_ok=True)
                            if not destination.exists():
                                destination.write_bytes(data)
                        old_report = json.loads(z.read('original_candidate_evidence/receipt.json'))
                        require(old_report['status'] == 'FAILED' and
                                old_report['phase'] == '01_DeltaOneTripleOverflowWeights_imported_audit',
                                'unchanged original scripted axiom-policy failure')
                        old_row = next(r for r in prior_pin['modules'] if r['module'] == module)
                        require(prior['original_post_audit_hash_recorded'] ==
                                old_row['post_audit_object_hash_recorded_in_original'],
                                'retain historical missing post-audit hash caveat')
                        old_stages = {s['label']: s for s in old_report['steps']}
                        for phase, stage_label in old_row['phase_labels'].items():
                            stage = old_stages[stage_label]
                            log = z.read('original_candidate_evidence/logs/' + stage_label + '.log')
                            require(stage == prior['original_steps'][phase] and stage['status'] == 'PASSED' and
                                    stage['exit'] == 0 and not stage['wall_timeout'] and
                                    stage['limits'] == self.p['resource_limits'] and digest(log) == stage['log_sha256'],
                                    'genuine original passed stage retained without replay')
                            if phase == 'imported_audit':
                                require(self.parse_axioms_text(log.decode()) == state['axioms'],
                                        'genuine original stdout under accepted standard-axiom policy')
                    require(set(state['axioms']) == set(row['audited_endpoints']) and
                            all(set(xs) <= {'propext', 'Classical.choice', 'Quot.sound'}
                                for xs in state['axioms'].values()), 'only accepted standard axioms')
                    destination = self.object_root / Path(*module.split('.'))
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    require(not destination.with_suffix('.lean').exists() and
                            not destination.with_suffix('.olean').exists(), 'no shadow research object')
                    destination.with_suffix('.lean').write_bytes(source)
                    destination.with_suffix('.olean').write_bytes(obj)
                    restored.append({'module': module, 'source_sha256': digest(source),
                        'object_sha256': object_hash, 'original_run_id': pin['run_id'],
                        'original_aggregate_status': report['status'], 'original_module_status': state['status'],
                        'current_native_stages': 0})
        require(len(restored) == len({r['module'] for r in restored}) == 82, 'exact82 accepted research objects')
        self.report['accepted_research_objects'] = restored
        self.report['accepted_research_native_stages_repeated'] = 0
        self.report['prior_compilations_reused'] = 82
        self.save()
