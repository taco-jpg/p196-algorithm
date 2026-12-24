"""Reuse exact completed native stages from the preserved failed first run.

The old aggregate failure remains unchanged. Its only failed condition was the
overly narrow scripted axiom set for canClose_low. This validator permits the
reviewed standard axiom Classical.choice, never custom axioms, and does not
execute a compiler, a checker, or an imported audit.
"""
import json
from pathlib import Path
from runtime_reuse import digest, require


class PriorCandidates:
    def restore_prior_candidates(self):
        pin = self.p['prior_completed_candidates']
        self.report['phase'] = 'completed_candidate_stage_identity'
        self.save()
        archive_path = self.artifact_path('prior_completed_candidates', pin)
        require(Path(archive_path).stat().st_size == pin['zip_bytes'], 'exact prior artifact size')
        with self.open_zip(archive_path) as archive:
            pieces = {}
            for name, identity in pin['files'].items():
                data = archive.read(name)
                require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                        'exact original candidate evidence: ' + name)
                pieces[name] = data
            raw_report, raw_pins = pieces['receipt.json'], pieces['pins.json']
            require(digest(raw_report) == pin['report_sha256'] and
                    digest(raw_pins) == pin['original_pins_sha256'], 'original failed-run metadata')
            report, original_pins = json.loads(raw_report), json.loads(raw_pins)
            require(report['status'] == 'FAILED' and report['error'] == pin['original_error'] and
                    report['phase'] == '01_DeltaOneTripleOverflowWeights_imported_audit',
                    'preserve the actual original axiom-policy failure')
            require(report['workflow_commit'] == pin['source_commit'] and
                    str(report['workflow_run']) == str(pin['run_id']) and
                    str(report['workflow_attempt']) == str(pin['run_attempt']),
                    'exact original source/run/attempt')
            require(report['runner_sha256'] == pin['original_runner_sha256'] and
                    report['pins_sha256'] == pin['original_pins_sha256'],
                    'original executed runner and frozen input bindings')
            require(report['accepted_dependencies'] == self.p['dependencies'] and
                    original_pins['dependencies'] == self.p['dependencies'] and
                    original_pins['runtime'] == self.p['runtime'], 'unchanged accepted proof/runtime inputs')
            require(report['runtime_reuse']['compiler_sha256'] == self.p['runtime']['compiler_sha256'] and
                    report['runtime_reuse']['checker_sha256'] == self.p['runtime']['checker_sha256'] and
                    report['runtime_reuse']['checker_source_commit'] == self.p['runtime']['checker_source_commit'],
                    'original stages used the same official compiler and checker')
            require(report['native_processes_started'] == 5 and
                    report['proof_module_compilations'] == 1 and
                    report['prior_compilations_reused'] == 1, 'exact observed original stage counts')
            steps = {step['label']: step for step in report['steps']}
            require(len(steps) == len(report['steps']) == 5, 'five unique original native stages')
            current = {row['module']: row for row in self.p['modules']}
            previous = {row['module']: row for row in report['modules']}
            previous_inputs = {row['module']: row for row in original_pins['modules']}
            self.prior_objects = self.work / 'prior_candidate_objects'
            self.prior_objects.mkdir()
            self.completed_candidates = {}
            records = []
            for row in pin['modules']:
                module = row['module']
                target, old = current[module], previous[module]
                require(target['compile_mode'] == 'reuse_completed_gates', 'explicit selective reuse')
                require(row['source_sha256'] == target['source_sha256'] == old['source_sha256'] ==
                        previous_inputs[module]['source_sha256'] == digest(pieces[row['source_file']]),
                        'unchanged candidate mathematical source')
                require(pieces[row['source_file']].decode() == self.sources[module],
                        'byte-identical current source of reused module')
                require(digest(pieces[row['audit_source_file']]) == row['audit_source_sha256'] and
                        pieces[row['audit_source_file']] == self.source_file(target['audit_file']).read_bytes(),
                        'same original import-only declaration audit')
                obj = pieces[row['object_file']]
                require(len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256'] ==
                        old['object_sha256_before_replay'] == old['object_sha256_after_replay'],
                        'exact object compiled or restored, then officially replayed')
                if row['post_audit_object_hash_recorded_in_original']:
                    require(old['object_sha256_after_audit'] == row['object_sha256'] and
                            old['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED',
                            'original fully completed Defs source/object audit')
                else:
                    require(module == 'DeltaOneTripleOverflowWeights' and
                            'object_sha256_after_audit' not in old and old['status'] == 'STARTING',
                            'do not invent a missing original post-audit hash or module status')
                selected = {}
                for phase, label in row['phase_labels'].items():
                    step = steps[label]
                    raw_log = pieces['logs/' + label + '.log']
                    require(step['status'] == 'PASSED' and step['exit'] == 0 and not step['wall_timeout'] and
                            step['limits'] == self.p['resource_limits'] and
                            digest(raw_log) == step['log_sha256'], 'genuine completed original ' + label)
                    command = step['command']
                    if phase == 'replay':
                        require(len(command) == 2 and Path(command[0]).name == 'lean4checker' and
                                command[1] == module, 'original nonempty exact checker target')
                    elif phase == 'compile':
                        require(Path(command[0]).name == 'lean' and '-o' in command and
                                Path(command[command.index('-o') + 1]).name == module + '.olean' and
                                Path(command[-1]).name == module + '.lean', 'original exact source compilation')
                    else:
                        require(phase == 'imported_audit' and Path(command[0]).name == 'lean' and
                                '-o' not in command and Path(command[-1]).name == module + 'ImportedAudit.lean',
                                'original separate import-only audit, with no target object output')
                    selected[phase] = step
                if module == 'DeltaOneTripleOverflowDefs':
                    require(old['compile_status'] == 'ORIGINAL_SUCCESSFUL_COMPILE_REUSED',
                            'Defs keeps its original compile attribution')
                    original_compile = pieces['frozen_packet/original_defs/DeltaOneTripleOverflowDefs_compile.json']
                    compile_log = pieces['frozen_packet/original_defs/DeltaOneTripleOverflowDefs.log']
                    compile_receipt = json.loads(original_compile)
                    require(digest(original_compile) == old['compile_receipt_sha256'] and
                            compile_receipt['source_sha256'] == target['source_sha256'] and
                            compile_receipt['exit_code'] == 0 and
                            compile_receipt['log_sha256'] == digest(compile_log), 'original Defs compilation evidence')
                else:
                    require(module == 'DeltaOneTripleOverflowWeights' and
                            old['compile_status'] == 'FRESH_COMPILE_PASSED', 'original successful Weights compile')
                audit_log = pieces['logs/' + row['phase_labels']['imported_audit'] + '.log'].decode()
                findings = self.parse_axioms_text(audit_log)
                require(set(findings) == set(target['audited_endpoints']) and
                        all(set(names) <= set(target['allowed_axioms']) for names in findings.values()),
                        'original actual stdout meets the reviewed standard-axiom policy')
                if module == 'DeltaOneTripleOverflowWeights':
                    choice = [name for name, axioms in findings.items() if 'Classical.choice' in axioms]
                    require(choice == ['Direct196Overflow.DeltaOneTripleOverflow.canClose_low'],
                            'precisely the observed legitimate Choice dependency')
                path = self.prior_objects / (module + '.olean')
                path.write_bytes(obj)
                record = {'module': module, 'status': 'ORIGINAL_NATIVE_STAGES_REUSED_UNDER_REVIEWED_AXIOM_POLICY',
                    'source_sha256': target['source_sha256'], 'object_sha256': row['object_sha256'],
                    'original_artifact_id': pin['artifact_id'], 'original_run_id': pin['run_id'],
                    'original_source_commit': pin['source_commit'], 'original_aggregate_status': 'FAILED',
                    'original_aggregate_failure_preserved': True, 'original_steps': selected, 'axioms': findings,
                    'same_object_before_after_original_replay': True,
                    'original_post_audit_hash_recorded': row['post_audit_object_hash_recorded_in_original'],
                    'new_native_processes': 0, 'proof_source_changed': False}
                self.completed_candidates[module] = record
                records.append(record)
            require(set(self.completed_candidates) == {'DeltaOneTripleOverflowDefs', 'DeltaOneTripleOverflowWeights'},
                    'only the two completed candidate modules are reused')
            saved = self.output / 'original_candidate_evidence'
            for name, data in pieces.items():
                destination = saved / name
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(data)
            self.report['reused_candidate_native_stages'] = records
            self.report['prior_defs_compile']['replay_and_imported_audit_still_required'] = False
            self.save()
