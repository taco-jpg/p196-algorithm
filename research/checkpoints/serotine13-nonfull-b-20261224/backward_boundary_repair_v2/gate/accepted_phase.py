"""Restore seven original R70-carried objects; start no native process."""
import hashlib
import io
import json
import re
from pathlib import Path
import zipfile
from runtime_reuse import digest, require

class AcceptedPhase:
    def restore_accepted_phase(self):
        self.report['phase'] = 'accepted_phase_original_identity'
        self.save()
        pin = self.p['accepted_phase_artifact']
        saved = self.output / 'original_phase_evidence'
        saved.mkdir(parents=True, exist_ok=True)
        restored = []
        with self.open_zip(self.artifact_path('accepted_phase70', pin)) as z:
            def original(name):
                data = z.read(name)
                target = saved / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                return data
            raw = original('gate/receipt.json')
            pins_raw = original('gate/pins.json')
            runner = original('gate/frozen_packet/consumer_runner.py')
            require(digest(raw) == pin['receipt_sha256'] and
                    digest(pins_raw) == pin['pins_sha256'] and
                    digest(runner) == pin['runner_sha256'], 'original R70 controller identities')
            report, prior = json.loads(raw), json.loads(pins_raw)
            require(report['status'] == pin['aggregate_status'] == 'R70_CLOCK_GATE_PASSED' and
                    report['workflow_commit'] == pin['source_commit'] and
                    str(report['workflow_run']) == str(pin['run_id']) and
                    str(report['workflow_attempt']) == str(pin['run_attempt']),
                    'original R70 actual successful execution')
            require(report['all_requested_module_gates_passed'] is True and
                    report['native_processes_started'] == 12 and
                    report['pins_sha256'] == digest(pins_raw) and
                    report['runner_sha256'] == digest(runner), 'genuine executed R70 inputs and scope')
            require(prior['runtime'] == self.p['runtime'] and prior['toolchain'] == self.p['toolchain'],
                    'same official compiler, checker, and toolchain')
            require(all(report['runtime_reuse'][k] == self.p['runtime'][k] for k in
                    ['compiler_sha256','checker_sha256','checker_source_commit']), 'actual R70 runtime binding')
            dependencies = {r['module']:r for r in self.p['dependencies']}
            require(all(dependencies.get(r['module']) == r for r in prior['dependencies']),
                    'original R70 dependencies are an exact current accepted subset')
            for row in self.p['accepted_phase_modules']:
                module = row['module']
                source, obj = original(row['source_file_in_artifact']), original(row['object_file_in_artifact'])
                require(source == self.source_file(row['source_file']).read_bytes() and
                        len(source) == row['source_bytes'] and digest(source) == row['source_sha256'] and
                        len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256'],
                        'exact original accepted phase source/object: ' + module)
                old_raw, old_pins_raw = original(row['original_receipt_file']), original(row['original_pins_file'])
                require(digest(old_raw) == row['original_receipt_sha256'] and
                        digest(old_pins_raw) == row['original_pins_sha256'], 'exact subordinate original evidence')
                old, old_pins = json.loads(old_raw), json.loads(old_pins_raw)
                require(old['status'] == row['original_aggregate_status'] and
                        old['workflow_commit'] == row['original_source_commit'] and
                        str(old['workflow_run']) == str(row['original_run_id']) and
                        str(old['workflow_attempt']) == '1' and old['pins_sha256'] == digest(old_pins_raw),
                        'retain original run identity and original failed aggregate')
                require(old_pins['runtime'] == self.p['runtime'] and
                        old_pins['toolchain'] == self.p['toolchain'], 'same subordinate runtime')
                require(all(dependencies.get(d['module']) == d for d in old_pins['dependencies']),
                        'subordinate P196 dependency tuple identity')
                states = {r['module']:r for r in old[row['original_module_list']]}
                require(len(states) == len(old[row['original_module_list']]), 'unique original selected states')
                state = states[module]
                require(state['source_sha256'] == row['source_sha256'] and
                        state['status'] == row['module_status'], 'exact original selected module acceptance')
                trace = None
                if row['kind'] == 'temporal':
                    require(module == 'P196.Agent119EightFamilies.TemporalResidues' and
                            state['status'] == 'ORIGINAL_ACCEPTED_CARRIER_REUSED',
                            'only exact original Temporal reuse case')
                    temporal = self.p['accepted_phase_temporal_carrier']
                    require(temporal == prior['accepted_temporal_carrier'], 'unchanged original Temporal pin')
                    carrier = original('gate/frozen_packet/' + temporal['file'])
                    require(len(carrier) == temporal['bytes'] and digest(carrier) == temporal['sha256'],
                            'exact original Temporal carrier archive')
                    with zipfile.ZipFile(io.BytesIO(carrier)) as tz:
                        pieces = {}
                        for kind, item in temporal['members'].items():
                            data = tz.read(item['path'])
                            require(len(data) == item['bytes'] and digest(data) == item['sha256'],
                                    'original Temporal carrier member identity: ' + kind)
                            pieces[kind] = data
                    require(pieces['source'] == source and pieces['object'] == obj,
                            'Temporal object in outer archive matches original accepted carrier')
                    original_report = json.loads(pieces['report'])
                    self.require_accepted_report(original_report, 'original Temporal')
                    full_raw = original('gate/original_metadata/accepted_full92af/verification.json')
                    require(digest(full_raw) == prior['accepted_full92af']['report_sha256'],
                            'unchanged original full92af report')
                    full_report = json.loads(full_raw)
                    self.require_accepted_report(full_report, 'original full92af')
                    binding, deps = json.loads(pieces['binding']), json.loads(pieces['dependencies'])
                    key, trace = state['accepted_kernel_key'], pieces['trace']
                    record = deps['records'][module]
                    require(binding['verification_report_sha256'] == digest(pieces['report']) and
                            binding['source_commit'] == original_report['source_commit'] and
                            binding['run_id'] == temporal['original_run_id'], 'original Temporal provenance')
                    require(deps['status'] == 'passed' and not deps['errors'] and
                            deps['native_invocations'] == 0 and not deps['ledger_modified'] and
                            record['matches_original_accepted_key'] and record['key'] == key and
                            record['source_sha256'] == digest(source) and
                            record['products']['.olean'] == digest(obj) and
                            record['products']['.trace'] == digest(trace), 'original Temporal dependency key')
                    require(original_report['source_modules_sha256'][module] ==
                            full_report['source_modules_sha256'][module] == digest(source) and
                            original_report['phases']['kernel_replay']['accepted_module_keys'][module] ==
                            full_report['phases']['kernel_replay']['accepted_module_keys'][module] == key and
                            hashlib.sha256(self.p['toolchain'].encode()+obj+trace).hexdigest() == key,
                            'original Temporal toolchain/object/trace acceptance unchanged')
                    require(state['recompiled'] is False and state['replayed'] is False and
                            state['imported_audit_compilations'] == 0 and
                            state['object_sha256'] == digest(obj) and state['trace_sha256'] == digest(trace),
                            'retain zero-stage original Temporal attribution')
                else:
                    require(state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                            state['same_object'] is True and all(state[k] == digest(obj) for k in
                            ['object_sha256_before_replay','object_sha256_after_replay','object_sha256_after_audit']),
                            'same originally accepted object through all three stages')
                    targets = old_pins['legacy_modules'] if row['kind'] == 'legacy' else old_pins['modules']
                    target = next(r for r in targets if r['module'] == module)
                    require(target['source_sha256'] == digest(source) and
                            target['source_bytes'] == len(source) and
                            target['audited_endpoints'] == row['audited_endpoints'],
                            'original source and endpoint specification')
                    if row['original_audit_file']:
                        audit = original(row['original_audit_file'])
                        expected = 'import '+module+'\n'+''.join('#print axioms '+n+'\n' for n in row['audited_endpoints'])
                        require(audit.decode() == expected, 'exact original imported audit source')
                    steps = {s['label']:s for s in old['steps']}
                    require(len(steps) == len(old['steps']), 'unique original native stages')
                    for phase in ['compile','replay','imported_audit']:
                        label = row['original_stage_prefix']+'_'+phase
                        stage = steps[label]
                        log = original(row['original_log_directory']+'/'+label+'.log')
                        require(stage['status'] == 'PASSED' and stage['exit'] == 0 and
                                not stage['wall_timeout'] and stage['limits'] == old_pins['resource_limits'] and
                                digest(log) == stage['log_sha256'], 'genuine original passed native stage')
                        command = stage['command']
                        if phase == 'replay':
                            require(len(command) == 2 and Path(command[0]).name == 'lean4checker' and
                                    command[1] == module, 'original sole explicit replay target')
                        else:
                            require(Path(command[0]).name == 'lean' and '-j1' in command and
                                    '-DwarningAsError=true' in command, 'original strict Lean invocation')
                            if phase == 'compile':
                                require('-o' in command and command[-1].endswith(module.replace('.','/')+'.lean'),
                                        'original exact mathematical compilation')
                            else:
                                require('-o' not in command and
                                        self.parse_axioms_text(log.decode()) == state['axioms'],
                                        'actual original separate imported audit stdout')
                        require(stage['cwd'] and stage['started_at_utc'] and stage['finished_at_utc'] and
                                ':' not in stage['environment']['LEAN_PATH'] and
                                stage['environment']['LEAN_SYSROOT'], 'original native provenance retained')
                    require(set(state['axioms']) == set(row['audited_endpoints']) and
                            all(set(xs) <= {'propext','Classical.choice','Quot.sound'}
                                for xs in state['axioms'].values()), 'original standard axiom scope')
                    if row['kind'] == 'component':
                        require(old['status'] == 'FAILED' and module in
                                ['P196Research13.BDeltaOneFullWord','P196Research13.BDeltaOneExactValue'],
                                'only the two original passed R13 subresults from failed aggregates')
                    if row['kind'] == 'legacy':
                        require(state['new_mathematical_credit'] is False and
                                state['compile_mode'] == 'unchanged_established_recovery',
                                'retain historical unchanged legacy recovery attribution')
                stem = self.object_root / Path(*module.split('.'))
                stem.parent.mkdir(parents=True, exist_ok=True)
                require(not stem.with_suffix('.lean').exists() and not stem.with_suffix('.olean').exists(),
                        'no overwrite or namespace shadow during original phase restoration')
                stem.with_suffix('.lean').write_bytes(source)
                stem.with_suffix('.olean').write_bytes(obj)
                if trace is not None: stem.with_suffix('.trace').write_bytes(trace)
                restored.append(dict(module=module, source_sha256=digest(source), object_sha256=digest(obj),
                    original_run_id=row['original_run_id'], original_aggregate_status=old['status'],
                    original_module_status=state['status'], current_native_stages=0))
        require(len(restored) == len({r['module'] for r in restored}) == 7,
                'exact seven original phase-carried objects')
        self.report['accepted_phase_objects'] = restored
        self.report['accepted_phase_native_stages_repeated'] = 0
        self.report['prior_compilations_reused'] += 7
        self.save()


    def check_original_sharp_guard(self, original):
        """Read-only validation of the one genuinely accepted original R70 guard."""
        pin = self.p['accepted_sharp_guard_artifact']
        row = self.p['accepted_sharp_guard_module']
        module = 'P196Research70.BSharpFrontierTime'
        endpoint = module + '.actual196_sharp_frontier_time'
        limits = dict(address_space_bytes=8589934592, cpu_seconds=600,
                      kernel_processes=1, stack_bytes=67108864, wall_seconds=600)
        require(row['module'] == module and row['audited_endpoints'] == [endpoint] and
                int(pin['run_id']) == 51680131831 and int(pin['artifact_id']) == 17806925843,
                'only the reviewed original R70 sharp-frontier guard')
        raw = original('gate/receipt.json')
        pins_raw = original('gate/pins.json')
        runner = original('gate/frozen_packet/runner.py')
        require(digest(raw) == pin['receipt_sha256'] and digest(pins_raw) == pin['pins_sha256'] and
                digest(runner) == pin['runner_sha256'], 'exact original R70 guard evidence')
        report, prior = json.loads(raw), json.loads(pins_raw)
        require(report['status'] == pin['aggregate_status'] == 'R70_SHARP_FRONTIER_TIME_GATE_PASSED' and
                report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                report['pins_sha256'] == digest(pins_raw) and report['runner_sha256'] == digest(runner),
                'genuine original R70 guard run, source, attempt and executed controller')
        require(prior['resource_limits'] == pin['original_resource_limits'] == limits,
                'retain exact original600-second and64MiB-stack limits')
        require(prior['runtime'] == self.p['runtime'] and prior['toolchain'] == self.p['toolchain'] and
                all(report['runtime_reuse'][k] == self.p['runtime'][k] for k in
                    ['compiler_sha256', 'checker_sha256', 'checker_source_commit']),
                'same original official compiler, checker and toolchain')
        require(report['all_requested_module_gates_passed'] is True and
                report['native_processes_started'] == 3 and
                report['candidate_module_count'] == report['audited_declaration_count'] == 1 and
                len(prior['modules']) == len(report['modules']) == 1 and len(report['steps']) == 3,
                'exact original one-module three-stage scope')
        require(all(report[k] == 0 for k in ['dependency_proof_compilations', 'dependency_replays',
                    'original_dependency_compilations', 'original_dependency_replays',
                    'accepted_research_dependency_compilations', 'accepted_research_dependency_replays']),
                'original guard reused its accepted prerequisites without new native proof work')
        dependencies = {r['module']: r for r in self.p['dependencies']}
        require(len(dependencies) == len(self.p['dependencies']) and
                all(dependencies.get(r['module']) == r for r in prior['dependencies']),
                'original78 P196 dependency tuples remain exact current accepted imports')
        expected_files = {}
        for dependency in self.p['dependencies']:
            for item in dependency['files']:
                require(item['path'].startswith('lean/'), 'original P196 tuple path format')
                expected_files[item['path'][5:]] = item['sha256']
        for dependency in self.p['accepted_phase_modules']:
            stem = dependency['module'].replace('.', '/')
            expected_files[stem + '.lean'] = dependency['source_sha256']
            expected_files[stem + '.olean'] = dependency['object_sha256']
        temporal = self.p['accepted_phase_temporal_carrier']['members']['trace']
        expected_files['P196/Agent119EightFamilies/TemporalResidues.trace'] = temporal['sha256']
        snapshot = report['dependency_snapshot_before_native']
        require(snapshot == report['dependency_snapshot_after_native'] and len(snapshot) == 249 and
                all(expected_files.get(name) == identity for name, identity in snapshot.items()),
                'unchanged original249 dependency source/object/trace identities match current accepted pins')
        target, state = prior['modules'][0], report['modules'][0]
        require(target['module'] == state['module'] == module and
                target['imports'] == row['imports'] == ['P196Research70.BDeltaOneClockResidue'] and
                target['audited_endpoints'] == row['audited_endpoints'],
                'exact original guard specification and sole direct import')
        source = original('gate/frozen_packet/' + target['source_file'])
        obj = original('gate/candidate_objects/P196Research70/BSharpFrontierTime.olean')
        require(source == self.source_file(row['source_file']).read_bytes() and
                len(source) == row['source_bytes'] == target['source_bytes'] and
                digest(source) == row['source_sha256'] == target['source_sha256'] == state['source_sha256'] and
                self.p['prepared_files'].get(row['source_file']) == digest(source) and
                len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256'],
                'exact originally accepted guard source/object and current frozen source')
        require(state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and state['same_object'] is True and
                all(state[k] == digest(obj) for k in ['object_sha256_before_replay',
                    'object_sha256_after_replay', 'object_sha256_after_audit']),
                'same original guard object across compilation, replay and audit')
        audit = original('gate/frozen_packet/' + target['audit_file'])
        require(state['imported_audit_artifact'] ==
                    'generated_imported_audits/P196Research70_BSharpFrontierTimeImportedAudit.lean',
                'exact original generated full-type audit path')
        generated = original('gate/' + state['imported_audit_artifact'])
        current = row['current_frozen_audit']
        require(set(current) == {'file', 'bytes', 'sha256'} and
                isinstance(current['file'], str) and current['file'] and not Path(current['file']).is_absolute() and
                '..' not in Path(current['file']).parts and
                Path(current['file']).parts[0] == 'accepted_sharp_guard_audits',
                'explicit current audit reference without fabricated original target fields')
        require(audit == generated == self.source_file(current['file']).read_bytes() and
                len(audit) == current['bytes'] and
                digest(audit) == current['sha256'] == target['audit_sha256'] ==
                    state['imported_audit_input_sha256'] and
                self.p['prepared_files'].get(current['file']) == digest(audit),
                'byte-identical frozen, actually executed and current full-type guard audit')
        text = audit.decode('utf-8')
        require(re.findall(r'^import[ \t]+([^\r\n]+)', text, flags=re.M) == [module] and
                len(re.findall(r'^example\b', text, flags=re.M)) == 1 and
                re.findall(r'^#print axioms ([A-Za-z0-9_.]+)[ \t]*$', text, flags=re.M) == [endpoint],
                'original full-type guard example and exact sole printed endpoint')
        stages = {s['label']: s for s in report['steps']}
        require(len(stages) == 3, 'unique original guard stages')
        for phase in ['compile', 'replay', 'imported_audit']:
            label = 'sharp_time_00_' + module + '_' + phase
            stage = stages[label]
            log = original('gate/logs/' + label + '.log')
            require(stage['status'] == 'PASSED' and stage['exit'] == 0 and
                    not stage['wall_timeout'] and stage['limits'] == limits and
                    digest(log) == stage['log_sha256'], 'genuine passed original guard stage and original limits')
            command = stage['command']
            if phase == 'replay':
                require(len(command) == 2 and Path(command[0]).name == 'lean4checker' and
                        command[1] == module, 'original sole explicit guard replay target')
            else:
                require(Path(command[0]).name == 'lean' and '-j1' in command and
                        '-DwarningAsError=true' in command, 'original strict Lean guard invocation')
                if phase == 'compile':
                    require('-o' in command and command[-1].endswith(module.replace('.', '/') + '.lean'),
                            'original exact guard mathematical source compilation')
                else:
                    require('-o' not in command and
                            command[-1].endswith('P196Research70_BSharpFrontierTimeImportedAudit.lean') and
                            self.parse_axioms_text(log.decode()) == state['axioms'],
                            'genuine original separate full-type imported audit stdout')
            require(stage['cwd'] and stage['started_at_utc'] and stage['finished_at_utc'] and
                    ':' not in stage['environment']['LEAN_PATH'] and stage['environment']['LEAN_SYSROOT'],
                    'retain original process location, time and complete-root environment')
        require(set(state['axioms']) == {endpoint} and
                all(set(xs) <= {'propext', 'Classical.choice', 'Quot.sound'} for xs in state['axioms'].values()),
                'original guard depends only on the accepted standard axioms')
        return dict(source=source, obj=obj, snapshot=snapshot,
                    original_status=report['status'], module_status=state['status'])

    def restore_accepted_sharp_guard(self):
        """Install only the unchanged original guard; no native process is started."""
        self.report['phase'] = 'accepted_sharp_guard_original_identity'
        self.save()
        pin, row = self.p['accepted_sharp_guard_artifact'], self.p['accepted_sharp_guard_module']
        evidence = {}
        with self.open_zip(self.artifact_path('accepted_sharp_guard70', pin)) as z:
            def original(name):
                data = z.read(name)
                evidence[name] = data
                return data
            checked = self.check_original_sharp_guard(original)
        for relative, identity in checked['snapshot'].items():
            path = Path(relative)
            require(not path.is_absolute() and '..' not in path.parts and
                    digest((self.object_root / path).read_bytes()) == identity,
                    'each installed original guard prerequisite remains byte-identical')
        stem = self.object_root / Path(*row['module'].split('.'))
        require(not stem.with_suffix('.lean').exists() and not stem.with_suffix('.olean').exists(),
                'no guard object overwrite or namespace shadow')
        saved = self.output / 'original_sharp_guard_evidence'
        for relative, data in evidence.items():
            target = saved / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        stem.parent.mkdir(parents=True, exist_ok=True)
        stem.with_suffix('.lean').write_bytes(checked['source'])
        stem.with_suffix('.olean').write_bytes(checked['obj'])
        self.report['accepted_sharp_guard_objects'] = [dict(module=row['module'],
            source_sha256=digest(checked['source']), object_sha256=digest(checked['obj']),
            original_run_id=pin['run_id'], original_aggregate_status=checked['original_status'],
            original_module_status=checked['module_status'], original_dependency_files_bound=249,
            current_native_stages=0)]
        self.report['accepted_sharp_guard_native_stages_repeated'] = 0
        self.report['prior_compilations_reused'] += 1
        self.save()
