"""Identity-only reuse of the three completed interfaces in failed run51693959393."""
import json
from pathlib import Path
from runtime_reuse import digest, require

ACCEPTED_PREFIX_MODULES = ['P196Research13.BDeltaOneFourteenthProfiles',
    'P196Research13.BDeltaOneFourteenthClock', 'P196Research13.BFourteenthGrowthPrefixDefs']


class AcceptedFourteenthPrefixes:
    def check_prior_control_failure(self):
        reference = self.memory_original_pins
        prior, pin = reference['prior_control_failure'], reference['accepted_fourteenth_prefix_artifact']
        require(pin['run_id'] == 51693959393 and pin['artifact_id'] == 17811897390 and
                pin['source_commit'] == '719b265f3b41366ca11309c28ad88d79f6f8683b' and
                pin['run_attempt'] == 1 and pin['aggregate_status'] == 'FAILED' and
                pin['expected_conclusion'] == 'failure', 'exact original failed control run')
        raw = {}
        for name, identity in prior['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original control-failure input: ' + name)
            raw[name] = data
        require(digest(raw['receipt.json']) == pin['receipt_sha256'] and
                digest(raw['pins.json']) == pin['pins_sha256'] and
                digest(raw['frozen_packet/runner.py']) == pin['runner_sha256'],
                'actual original receipt, pins and runner')
        original, report = json.loads(raw['pins.json']), json.loads(raw['receipt.json'])
        self.control_original_pins, self.control_original_report = original, report
        self.control_failure_raw = raw
        require(report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                report['pins_sha256'] == pin['pins_sha256'] and
                report['runner_sha256'] == pin['runner_sha256'], 'actual run/source/attempt')
        failed = '03_P196Research13.BFourteenthNongrowthPrefixControl_compile'
        require(report['status'] == 'FAILED' and report['phase'] == failed and
                report['error'] == 'ValueError: ' + failed + ': actual native process did not pass' and
                report['all_requested_module_gates_passed'] is False and
                report['native_processes_started'] == 8 and
                report['proof_module_compilations'] == report['mathematical_module_replays'] == 2 and
                report['imported_audit_compilations'] == 3 and
                report['partial_compilations_reused'] == report['partial_replays_reused'] == 1,
                'preserve failed aggregate and genuine partial counts')
        require([r['module'] for r in report['modules']] == [r['module'] for r in original['modules'][:4]] and
                report['modules'][3]['status'] == 'STARTING', 'three completed interfaces then failed fourth')
        labels = ['00_' + ACCEPTED_PREFIX_MODULES[0] + '_imported_audit']
        labels += [str(i).zfill(2) + '_' + ACCEPTED_PREFIX_MODULES[i] + '_' + phase
                   for i in [1, 2] for phase in ['compile', 'replay', 'imported_audit']]
        require([s['label'] for s in report['steps']] == labels + [failed] and
                [s['exit'] for s in report['steps']] == [0] * 7 + [1], 'exact original eight processes')
        log = raw['logs/' + failed + '.log']
        require(digest(log) == report['steps'][-1]['log_sha256'] and b'failed to synthesize' in log and
                b'Decidable' in log and report['steps'][-1]['status'] == 'FAILED', 'actual diagnostic retained')
        for key in ['dependencies', 'dependency_count', 'accepted_research_modules',
            'accepted_research_artifacts', 'accepted_phase_modules', 'accepted_phase_artifact',
            'accepted_phase_temporal_carrier', 'accepted_sharp_guard_module', 'accepted_sharp_guard_artifact',
            'accepted_A6', 'accepted_Gate12', 'accepted_Gate5', 'runtime', 'toolchain',
            'resource_limits', 'allowed_axioms', 'claims', 'prior_restoration_failure',
            'object_helper_repair', 'prior_compile_replay',
            'original_job_provenance_only_dependencies', 'original_job_provenance_compatibility']:
            require(reference[key] == original[key], 'unchanged accepted prerequisites/safeguards: ' + key)
        require(len(reference['modules']) == reference['module_count'] == 18 and
                sum(len(r['audited_endpoints']) for r in reference['modules']) == 35,
                'exact eighteen remaining targets and35 full-type endpoints')
        repaired_files = set()
        for row, old in zip(reference['modules'], original['modules'][3:]):
            expected = dict(old)
            repair = prior['source_repairs'].get(old['module'])
            if repair:
                before = raw['frozen_packet/' + old['source_file']]
                require(digest(before) == old['source_sha256'] == repair['original_source_sha256'] and
                        len(before) == old['source_bytes'], 'exact original failed or unreached source')
                text = before.decode()
                require(text.count(repair['before']) == 1, 'one reviewed proof-local fragment')
                after = text.replace(repair['before'], repair['after'], 1).encode()
                require(after == self.control_reference_source(old['source_file']) and
                        digest(after) == repair['repaired_source_sha256'], 'exact proof-local normalization')
                expected.update(source_sha256=digest(after), source_bytes=len(after))
                repaired_files.add(old['source_file'])
            require(row == expected, 'all other target metadata, imports, types and audits unchanged')
        require(set(prior['source_repairs']) == {
            'P196Research13.BFourteenthNongrowthPrefixControl',
            'P196Research13.BFourteenthComplementaryGrowthPrefix'}, 'exact two reviewed proof-local repairs')
        for name, identity in original['prepared_files'].items():
            if name not in {'runner.py', *repaired_files}:
                require(reference['prepared_files'].get(name) == identity, 'unchanged original frozen input: ' + name)
        selected = reference['accepted_fourteenth_prefix_modules']
        require([r['module'] for r in selected] == ACCEPTED_PREFIX_MODULES, 'exact three completed interfaces')
        for i, row in enumerate(selected):
            target, state = original['modules'][i], report['modules'][i]
            require(row['module_status'] == state['status'] and row['object_sha256'] == state['object_sha256_after_audit'] and
                    state['same_object'] is True and row['source_sha256'] == state['source_sha256'] and
                    all(row[k] == target[k] for k in ['source_file', 'source_sha256', 'source_bytes',
                        'imports', 'audited_endpoints', 'audit_file', 'audit_sha256', 'audit_bytes']),
                    'genuine completed source/object/full-type-audit tuple')
        historical = original['prior_compile_replay']
        old_pins = self.source_file(historical['files']['pins.json']['path']).read_bytes()
        require(digest(old_pins) == historical['artifact_pin']['pins_sha256'], 'original two-stage carrier pins')
        self.prior_audit_pins = json.loads(old_pins)
        self.report['prior_control_failure'] = prior
        self.report['prior_control_failure_preserved'] = True
        self.save()

    def restore_accepted_fourteenth_prefixes(self):
        pin = self.p['accepted_fourteenth_prefix_artifact']
        original, report = self.control_original_pins, self.control_original_report
        self.report['phase'] = 'accepted_fourteenth_prefix_identity'
        self.save()
        steps = {step['label']: step for step in report['steps']}
        restored = []
        with self.open_zip(self.artifact_path('accepted_fourteenth_prefixes', pin)) as archive:
            saved = self.output / 'original_fourteenth_prefix_evidence'
            saved.mkdir(exist_ok=False)
            for name, data in self.control_failure_raw.items():
                require(archive.read(name) == data, 'failure input equals the original artifact')
                destination = saved / name
                destination.parent.mkdir(parents=True, exist_ok=True)
                destination.write_bytes(data)
            for key in ['compiler_sha256', 'checker_sha256', 'checker_source_commit']:
                require(report['runtime_reuse'][key] == self.p['runtime'][key], 'original official runtime identities')
            for index, row in enumerate(self.p['accepted_fourteenth_prefix_modules']):
                target, state = original['modules'][index], report['modules'][index]
                module, object_hash = row['module'], row['object_sha256']
                source = archive.read(row['source_file_in_artifact'])
                obj = archive.read(row['object_file_in_artifact'])
                audit = archive.read('frozen_packet/' + target['audit_file'])
                require(source == self.source_file(row['source_file']).read_bytes() and
                        len(source) == row['source_bytes'] and digest(source) == row['source_sha256'] and
                        len(obj) == row['object_bytes'] and digest(obj) == object_hash and
                        audit == self.source_file(row['audit_file']).read_bytes() and
                        len(audit) == row['audit_bytes'] and digest(audit) == row['audit_sha256'],
                        'exact accepted source, saved object and complete imported audit')
                if index == 0:
                    require(state['status'] == 'PRIOR_COMPILE_REPLAY_WITH_FRESH_IMPORTED_AUDIT_PASSED' and
                            state['restored_object_sha256'] == object_hash and
                            state['current_compile_processes'] == state['current_replay_processes'] == 0 and
                            state['current_native_stages'] == 1, 'honest historical compile/replay plus fresh audit')
                    historical = original['prior_compile_replay']
                    old_raw = {}
                    for name, identity in historical['files'].items():
                        data = archive.read('original_candidate_evidence/' + name)
                        require(data == archive.read('frozen_packet/' + identity['path']) and
                                data == self.source_file(identity['path']).read_bytes() and
                                len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                                'exact original historical-stage evidence including the failed audit')
                        old_raw[name] = data
                        dest = saved / 'original_candidate_evidence' / name
                        dest.parent.mkdir(parents=True, exist_ok=True)
                        dest.write_bytes(data)
                    old_report, old_pins = json.loads(old_raw['receipt.json']), json.loads(old_raw['pins.json'])
                    old_pin = historical['artifact_pin']
                    require(old_pin['run_id'] == 51691883935 and old_pin['artifact_id'] == 17811735655 and
                            digest(old_raw['receipt.json']) == old_pin['receipt_sha256'] and
                            digest(old_raw['pins.json']) == old_pin['pins_sha256'] and
                            digest(old_raw['frozen_packet/runner.py']) == old_pin['runner_sha256'] and
                            old_report['workflow_commit'] == old_pin['source_commit'] and
                            str(old_report['workflow_run']) == str(old_pin['run_id']) and
                            old_report['status'] == 'FAILED' and old_report['native_processes_started'] == 3 and
                            [s['exit'] for s in old_report['steps']] == [0, 0, 1], 'genuine failed historical carrier')
                    old_state = old_report['modules'][0]
                    evidence = state['prior_native_stage_evidence']
                    require(old_state['module'] == module and old_state['status'] == 'STARTING' and
                            old_state['object_sha256_before_replay'] == old_state['object_sha256_after_replay'] == object_hash and
                            'object_sha256_after_audit' not in old_state and
                            evidence['original_post_failed_audit_hash_recorded'] is False and
                            evidence['original_successful_native_steps'] == old_report['steps'][:2] and
                            evidence['original_failed_imported_audit_step'] == old_report['steps'][2] and
                            evidence['artifact_pin'] == old_pin and old_pins['runtime'] == self.p['runtime'] and
                            old_raw['frozen_packet/' + old_pins['modules'][0]['source_file']] == source,
                            'same historical source/object and retained missing post-failed-audit hash')
                    for phase, step in zip(['compile', 'replay'], old_report['steps'][:2]):
                        self.check_fourteenth_passed_stage(step, phase, module,
                            old_raw['logs/' + step['label'] + '.log'])
                    phases = ['imported_audit']
                else:
                    require(state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                            state['object_sha256_before_replay'] == state['object_sha256_after_replay'] == object_hash,
                            'same object through the original three fresh stages')
                    phases = ['compile', 'replay', 'imported_audit']
                for phase in phases:
                    label = str(index).zfill(2) + '_' + module + '_' + phase
                    step, log = steps[label], archive.read('logs/' + label + '.log')
                    self.check_fourteenth_passed_stage(step, phase, module, log)
                    if phase == 'imported_audit':
                        findings = self.parse_axioms_text(log.decode())
                        require(findings == state['axioms'] and set(findings) == set(row['audited_endpoints']) and
                                all(set(xs) <= set(self.p['allowed_axioms']) for xs in findings.values()),
                                'actual successful full-type audit and standard-axiom map')
                    dest = saved / 'logs' / (label + '.log')
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    dest.write_bytes(log)
                dest = self.object_root / Path(*module.split('.'))
                dest.parent.mkdir(parents=True, exist_ok=True)
                require(not dest.with_suffix('.lean').exists() and not dest.with_suffix('.olean').exists(),
                        'no shadow accepted interface')
                dest.with_suffix('.lean').write_bytes(source)
                dest.with_suffix('.olean').write_bytes(obj)
                restored.append(dict(module=module, source_sha256=digest(source), object_sha256=object_hash,
                    original_run_id=pin['run_id'], original_aggregate_status='FAILED',
                    original_module_status=state['status'], current_native_stages=0))
        require(len(restored) == 3, 'exact three completed interfaces reused without native repetition')
        self.report['accepted_fourteenth_prefix_objects'] = restored
        self.report['accepted_fourteenth_prefix_native_stages_repeated'] = 0
        self.report['prior_compilations_reused'] += 3
        self.save()

    def check_fourteenth_passed_stage(self, step, phase, module, log):
        require(step['status'] == 'PASSED' and step['exit'] == 0 and step['wall_timeout'] is False and
                step['limits'] == self.p['resource_limits'] and digest(log) == step['log_sha256'] and
                all(step.get(k) for k in ['pid', 'cwd', 'requested_at_utc', 'started_at_utc', 'finished_at_utc']),
                'genuine original successful process, resource limits and log identity')
        command, env = step['command'], step['environment']
        require(all(env[k] == '1' for k in ['LEAN_NUM_THREADS', 'KERNEL_REPLAY_JOBS', 'KERNEL_REPLAY_BATCH_SIZE']) and
                ':' not in env['LEAN_PATH'] and env['LEAN_SYSROOT'], 'original one-root native environment')
        if phase == 'replay':
            require(len(command) == 2 and Path(command[0]).name == 'lean4checker' and command[1] == module,
                    'original sole explicit official replay target')
        else:
            require(Path(command[0]).name == 'lean' and '-j1' in command and '-DwarningAsError=true' in command and
                    ('-o' in command) == (phase == 'compile'), 'original strict compilation or separate audit')
            if phase == 'compile':
                require(command[-1].endswith(module.replace('.', '/') + '.lean') and
                        command[command.index('-o') + 1].endswith(module.replace('.', '/') + '.olean'),
                        'original exact mathematical source and object')
