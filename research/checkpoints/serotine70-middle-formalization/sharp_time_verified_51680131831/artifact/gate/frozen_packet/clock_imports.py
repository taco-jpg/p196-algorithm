"""Reuse the accepted Clock and four legacy objects; this reader starts no Lean."""
from datetime import datetime
import hashlib
import io
import json
from pathlib import Path
from reviewed_runner import imports, parse_axioms
from runtime_reuse import digest, require

CLOCK = 'P196Research70.BDeltaOneClockResidue'
TEMPORAL = 'P196.Agent119EightFamilies.TemporalResidues'
RECOVERED = ['P196.ExactModulo99Periods.Arithmetic',
             'P196.Drafts.Agent1CeilhalfVerification.PairWeights',
             'P196.ExactModulo99Periods.Main']


class ClockImports:
    def original_clock_stages(self, z, report, state, row, product, dest):
        module = row['module']
        mode = 'fresh_compile' if module == CLOCK else 'unchanged_established_recovery'
        require(module == CLOCK or module in RECOVERED, 'fixed original native component')
        require(state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                state['compile_status'] == 'FRESH_COMPILE_PASSED' and
                state['compile_mode'] == product['accepted_compile_mode'] == mode and
                state['new_mathematical_credit'] == (module == CLOCK) and
                state['same_object'] is True, 'actual original acceptance and attribution')
        require(all(state[k] == product['object_sha256'] for k in
            ['object_sha256_before_replay', 'object_sha256_after_replay',
             'object_sha256_after_audit']), 'same accepted object through original stages')
        audit = z.read('gate/frozen_packet/' + row['audit_file']).decode()
        require(audit == 'import ' + module + '\n' + ''.join(
            '#print axioms ' + n + '\n' for n in row['audited_endpoints']),
            'complete exact original imported audit')
        stages = []
        for kind in ['compile', 'replay', 'imported_audit']:
            label = product['steps'][kind]
            found = [s for s in report['steps'] if s['label'] == label]
            require(len(found) == 1, 'one original stage')
            step = found[0]
            require(step['status'] == 'PASSED' and step['exit'] == 0 and
                    not step['wall_timeout'] and step['limits'] == self.p['resource_limits'],
                    'successful bounded original stage')
            raw = z.read('gate/logs/' + label + '.log')
            require(digest(raw) == step['log_sha256'], 'exact original native log')
            (dest / (label + '.log')).write_bytes(raw)
            stages.append((step, raw))
        positions = [report['steps'].index(s) for s, _ in stages]
        require(positions == sorted(positions) and len(set(positions)) == 3,
                'original compile then replay then imported audit')
        require(all(datetime.fromisoformat(stages[i][0]['finished_at_utc']) <=
                    datetime.fromisoformat(stages[i + 1][0]['started_at_utc'])
                    for i in [0, 1]), 'original stages did not overlap')
        compilation, replay, imported = [s for s, _ in stages]
        root, sysroot = compilation['cwd'], compilation['environment']['LEAN_SYSROOT']
        stem = root + '/' + module.replace('.', '/')
        for step, _ in stages:
            env = step['environment']
            require(env['LEAN_PATH'] == root and env['LEAN_SYSROOT'] == sysroot and
                    all(env[k] == '1' for k in
                     ['LEAN_NUM_THREADS', 'KERNEL_REPLAY_JOBS', 'KERNEL_REPLAY_BATCH_SIZE']),
                    'one unchanged original import namespace and process')
        require(compilation['command'] == [sysroot + '/bin/lean', '-j1',
            '-DwarningAsError=true', '--root=' + root, '-o', stem + '.olean', stem + '.lean'],
            'original strict compilation')
        require(replay['command'] == [str(Path(sysroot).parent / 'lean4checker'), module] and
                replay['cwd'] == root, 'official original same-module replay')
        require(imported['command'] == [sysroot + '/bin/lean', '-j1',
            '-DwarningAsError=true', '--root=' + imported['cwd'],
            str(Path(imported['cwd']) / (module.replace('.', '_') + 'ImportedAudit.lean'))],
            'strict original imported audit command')
        findings = parse_axioms(stages[2][1].decode())
        require(findings == state['axioms'] and set(findings) == set(row['audited_endpoints']) and
                all(set(xs) <= set(self.p['allowed_axioms']) for xs in findings.values()),
                'complete original standard-axiom audit')
        return findings

    def original_temporal(self, z, pins, row, old, dest):
        pin = pins['accepted_temporal_carrier']
        require(row['module'] == pin['module'] == TEMPORAL, 'fixed original Temporal component')
        packed = z.read('gate/frozen_packet/' + pin['file'])
        require(len(packed) == pin['bytes'] and digest(packed) == pin['sha256'],
                'unchanged original Temporal carrier')
        data = {}
        with self.open_zip(io.BytesIO(packed)) as carrier:
            for kind, record in pin['members'].items():
                raw = carrier.read(record['path'])
                require(len(raw) == record['bytes'] and digest(raw) == record['sha256'],
                        'exact original Temporal carrier member')
                data[kind] = raw
        original = json.loads(data['report'])
        self.require_accepted_report(original, 'accepted_temporal_carrier')
        dependencies, binding = json.loads(data['dependencies']), json.loads(data['binding'])
        require(binding['verification_report_sha256'] == pin['members']['report']['sha256'] and
                binding['source_commit'] == original['source_commit'] and
                binding['run_id'] == pin['original_run_id'], 'original Temporal provenance')
        key = row['accepted_kernel_key']
        record = dependencies['records'][TEMPORAL]
        require(dependencies['status'] == 'passed' and not dependencies['errors'] and
                dependencies['native_invocations'] == 0 and not dependencies['ledger_modified'] and
                record['matches_original_accepted_key'] and record['key'] == key and
                record['source_sha256'] == row['source_sha256'] == digest(data['source']) and
                record['products']['.olean'] == digest(data['object']) and
                record['products']['.trace'] == digest(data['trace']),
                'original Temporal source/object/trace ledger')
        require(original['source_modules_sha256'][TEMPORAL] ==
                old['source_modules_sha256'][TEMPORAL] == row['source_sha256'] and
                original['phases']['kernel_replay']['accepted_module_keys'][TEMPORAL] ==
                old['phases']['kernel_replay']['accepted_module_keys'][TEMPORAL] == key and
                hashlib.sha256(self.p['toolchain'].encode() + data['object'] +
                               data['trace']).hexdigest() == key,
                'original toolchain/object/trace key matches both accepted reports')
        target = dest / 'temporal_original'
        target.mkdir(exist_ok=True)
        for name in ['report', 'dependencies', 'binding']:
            (target / (name + '.json')).write_bytes(data[name])
        return data

    def stage_clock_product(self, module, product, source, obj, trace=None):
        require(digest(source) == product['source_sha256'] and len(source) == product['source_bytes']
                and digest(obj) == product['object_sha256'] and len(obj) == product['object_bytes'],
                'exact accepted source and object')
        if trace is not None:
            require(digest(trace) == product['trace_sha256'] and len(trace) == product['trace_bytes'],
                    'exact original accepted trace')
        stem = self.object_root / Path(*module.split('.'))
        stem.parent.mkdir(parents=True, exist_ok=True)
        exported = self.output / 'accepted_component_objects' / Path(*module.split('.'))
        exported.parent.mkdir(parents=True, exist_ok=True)
        for suffix, raw in [('.lean', source), ('.olean', obj), ('.trace', trace)]:
            if raw is None:
                continue
            require(not stem.with_suffix(suffix).exists(), 'never overwrite an accepted import')
            stem.with_suffix(suffix).write_bytes(raw)
            exported.with_suffix(suffix).write_bytes(raw)
        self.restored_sources[module] = source.decode()
        self.component_object_pins[module] = {
            'source_sha256': digest(source), 'object_sha256': digest(obj)}
        if trace is not None:
            self.component_object_pins[module]['trace_sha256'] = digest(trace)

    def restore_clock_imports(self):
        spec = self.p['accepted_clock']
        dest = self.output / 'component_provenance/accepted_clock'
        dest.mkdir(parents=True, exist_ok=True)
        with self.open_zip(self.artifact_path('accepted_clock', spec)) as z:
            raw, pins_raw = z.read(spec['receipt_file']), z.read(spec['pins_file'])
            require(digest(raw) == spec['receipt_sha256'] and
                    digest(pins_raw) == spec['pins_sha256'], 'exact original Clock receipt and pins')
            report, pins = json.loads(raw), json.loads(pins_raw)
            require(report['status'] == 'R70_CLOCK_GATE_PASSED' and
                    report['all_requested_module_gates_passed'] is True and
                    str(report['workflow_run']) == str(spec['run_id']) and
                    str(report['workflow_attempt']) == str(spec['run_attempt']) and
                    report['workflow_commit'] == spec['source_commit'], 'actual accepted Clock identity')
            require(not pins['preparation_hold'] and pins['toolchain'] == self.p['toolchain'] and
                    pins['allowed_axioms'] == self.p['allowed_axioms'] and
                    pins['resource_limits'] == self.p['resource_limits'], 'same original proof policy')
            for name in ['compiler_sha256', 'checker_sha256', 'checker_source_commit']:
                require(pins['runtime'][name] == self.p['runtime'][name] ==
                        report['runtime_reuse'][name], 'same official accepted runtime')
            require(not report['runtime_reuse']['runtime_rebuilt'] and
                    not report['runtime_reuse']['checker_rebuilt'], 'original official tools reused')
            for path, expected in pins['prepared_files'].items():
                require(digest(z.read('gate/frozen_packet/' + path)) == expected,
                        'complete original frozen Clock packet')
            require(report['runner_sha256'] == pins['prepared_files']['consumer_runner.py'] ==
                    'b38621fe57ca5dcdf4ef5453fe5696b5178f7cdada0e0ed3d6317f0379a2ae9b',
                    'exact accepted Clock controller')
            require(pins['shared_helpers'] == self.p['shared_helpers'], 'same shared verification helpers')
            for name, expected in pins['shared_helpers'].items():
                require(digest(z.read('gate/frozen_packet/shared_helpers/' + name)) == expected,
                        'exact original shared helper bytes')
            require(pins['dependencies'] == self.p['dependencies'] and
                    {x['module']: x for x in report['accepted_dependencies']} ==
                    {x['module']: x for x in self.p['dependencies']}, 'same original78 tuples')
            require(pins['upstream_modules'] == self.p['upstream_modules'] and
                    pins['legacy_modules'] == self.p['accepted_legacy_modules'] and
                    pins['modules'] == [self.p['accepted_clock_module']], 'unchanged original interfaces')
            require(report['native_processes_started'] == len(report['steps']) == 12 and
                    report['proof_module_compilations'] == report['mathematical_module_replays'] ==
                    report['imported_audit_compilations'] == 1 and
                    report['legacy_recovery_compilations'] == report['legacy_recovery_replays'] ==
                    report['legacy_imported_audit_compilations'] == 3,
                    'original Clock3 plus three established recovery triples')
            require(all(report[k] == 0 for k in ['original_dependency_compilations',
                'original_dependency_replays', 'accepted_research_dependency_compilations',
                'accepted_research_dependency_replays']), 'original78 and accepted R13 proofs were not repeated')
            require(report['dependency_proof_compilations'] == report['dependency_replays'] == 3,
                    'original aggregate dependency counters record exactly three legacy recoveries')
            links = {x['module']: x for x in report['accepted_components']}
            require(len(links) == len(report['accepted_components']) == 2 and
                    set(links) == set(self.component_object_pins), 'same two accepted R13 objects')
            for module, pin in self.component_object_pins.items():
                require(all(links[module][k] == pin[k] for k in ['source_sha256', 'object_sha256']),
                        'same original R13 source and object')
            old_raw = z.read('gate/original_metadata/accepted_full92af/verification.json')
            require(digest(old_raw) == pins['accepted_full92af']['report_sha256'],
                    'original established-source acceptance report')
            old = json.loads(old_raw)
            self.require_accepted_report(old, 'accepted_full92af')
            require(old['source_commit'] == pins['accepted_full92af']['source_commit'],
                    'original established source provenance')
            job = json.loads(z.read('gate/original_metadata/accepted_full92af/proof_job.json'))
            require(job['id'] == pins['legacy_cache']['proof_job_id'] and
                    job['run_id'] == pins['accepted_full92af']['run_id'] and
                    job['status'] == 'completed' and job['conclusion'] == 'success',
                    'original established proof job')
            (dest / 'original_full92af_report.json').write_bytes(old_raw)
            (dest / 'receipt.json').write_bytes(raw)
            (dest / 'pins.json').write_bytes(pins_raw)
            (dest / 'original_clock_runner.py').write_bytes(
                z.read('gate/frozen_packet/consumer_runner.py'))
            states = {x['module']: x for x in report['legacy_modules'] + report['modules']}
            require(len(report['legacy_modules']) == 4 and len(report['modules']) == 1 and
                    set(states) == set(spec['products']), 'exact five accepted Clock products')
            for row in pins['legacy_modules'] + pins['modules']:
                module = row['module']
                product, state = spec['products'][module], states[module]
                source, obj = z.read(product['source_member']), z.read(product['object_member'])
                require(imports(source.decode()) == row['imports'] and
                        digest(source) == row['source_sha256'] == state['source_sha256'],
                        'unchanged accepted source and imports')
                trace = None
                if module != CLOCK:
                    require(old['source_modules_sha256'][module] == row['source_sha256'] and
                            old['phases']['kernel_replay']['accepted_module_keys'][module] ==
                            row['accepted_kernel_key'], 'unchanged established theorem source attribution')
                if module == TEMPORAL:
                    require(state['status'] == 'ORIGINAL_ACCEPTED_CARRIER_REUSED' and
                            state['recompiled'] is False and state['replayed'] is False and
                            state['imported_audit_compilations'] == 0, 'Temporal kept without repetition')
                    temporal = self.original_temporal(z, pins, row, old, dest)
                    trace = z.read(product['trace_member'])
                    require(source == temporal['source'] and obj == temporal['object'] and
                            trace == temporal['trace'], 'same original Temporal carrier bytes')
                    findings = None
                else:
                    findings = self.original_clock_stages(z, report, state, row, product, dest)
                self.stage_clock_product(module, product, source, obj, trace)
                self.report['accepted_components'].append({
                    'module': module, 'group': 'accepted_clock', 'source_sha256': digest(source),
                    'object_sha256': digest(obj), 'original_run_id': spec['run_id'],
                    'original_component_status': state['status'],
                    'original_compile_mode': state.get('compile_mode', 'original_carrier_reuse'),
                    'new_native_stages': 0, 'new_mathematical_credit': False,
                    'original_axioms': findings})
            expected = {}
            for row in self.p['dependencies']:
                for f in row['files']:
                    expected[row['module'].replace('.', '/') + Path(f['path']).suffix] = f['sha256']
            for module, pin in self.component_object_pins.items():
                if module == CLOCK:
                    continue
                for suffix, key in [('.lean', 'source_sha256'), ('.olean', 'object_sha256'),
                                    ('.trace', 'trace_sha256')]:
                    if key in pin:
                        expected[module.replace('.', '/') + suffix] = pin[key]
            before = dict(expected)
            for module in RECOVERED:
                for suffix in ['.lean', '.olean']:
                    del before[module.replace('.', '/') + suffix]
            require(len(before) == 241 and len(expected) == 247 and
                    report['dependency_snapshot_before_native'] == before and
                    report['dependency_snapshot_after_native'] == expected,
                    'original241 files unchanged; exactly six verified recovery files added')
            self.report['accepted_clock_origin'] = {
                'run_id': spec['run_id'], 'artifact_id': spec['artifact_id'],
                'receipt_sha256': spec['receipt_sha256'], 'zip_sha256': spec['zip_sha256'],
                'original_native_stages': 12, 'new_native_stages': 0,
                'original_dependency_bindings_before': 241,
                'original_dependency_bindings_after': 247,
                'original_recovered_source_object_files_added': 6}
            self.save()
