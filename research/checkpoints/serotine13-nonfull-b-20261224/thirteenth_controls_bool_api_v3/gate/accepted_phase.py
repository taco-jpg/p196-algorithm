"""Restore seven original R70-carried objects; start no native process."""
import hashlib
import io
import json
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
