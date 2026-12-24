"""Read actual component-level compile/replay/imported-audit evidence; run no Lean."""
import json
from datetime import datetime
from pathlib import Path
import re

from reviewed_runner import imports, parse_axioms
from runtime_reuse import digest, require


class ComponentImports:
    def component_archive(self, group_name, label, spec):
        key = group_name + '_' + label
        if key in self.component_archives:
            return self.component_archives[key]
        z = self.open_zip(self.artifact_path(key, spec))
        raw = z.read(spec['receipt_file'])
        pins_raw = z.read(spec['pins_file'])
        require(digest(raw) == spec['receipt_sha256'] and
                digest(pins_raw) == spec['pins_sha256'], 'exact component receipt and pins: ' + key)
        report, pins = json.loads(raw), json.loads(pins_raw)
        require(str(report['workflow_run']) == str(spec['run_id']) and
                str(report['workflow_attempt']) == str(spec['run_attempt']) and
                report['workflow_commit'] == spec['source_commit'], 'component actual workflow identity')
        require(pins['toolchain'] == self.p['toolchain'] and
                pins['allowed_axioms'] == self.p['allowed_axioms'], 'component toolchain and axiom policy')
        for field in ['compiler_sha256', 'checker_sha256', 'checker_source_commit']:
            require(pins['runtime'][field] == self.p['runtime'][field] ==
                    report['runtime_reuse'][field], 'same accepted native runtime: ' + field)
        require(report['runtime_reuse']['runtime_rebuilt'] is False and
                report['runtime_reuse']['checker_rebuilt'] is False, 'original pinned runtime reused')
        runner = z.read('frozen_packet/runner.py')
        require(digest(runner) == report['runner_sha256'] == pins['prepared_files']['runner.py'],
                'actual component controller identity')
        for path, expected in pins['prepared_files'].items():
            require(digest(z.read('frozen_packet/' + path)) == expected,
                    'complete original frozen component packet: ' + path)
        destination = self.output / 'component_provenance' / key
        destination.mkdir(parents=True, exist_ok=True)
        (destination / 'receipt.json').write_bytes(raw)
        (destination / 'pins.json').write_bytes(pins_raw)
        result = z, report, pins, destination
        self.component_archives[key] = result
        return result

    @staticmethod
    def component_state(report, module):
        rows = [r for r in report['modules'] if r['module'] == module]
        if not rows and report.get('accepted_fullword', {}).get('module') == module:
            reused = report['accepted_fullword']
            require(reused['status'] == 'PRIOR_COMPILE_REPLAY_IMPORTED_AUDIT_REUSED' and
                    reused['new_native_stages'] == 0, 'explicit accepted FullWord reuse')
            rows = [reused['original_module_state']]
        if not rows:
            reused = [r for r in report.get('accepted_research_objects', []) if r['module'] == module]
            if reused:
                require(len(reused) == 1, 'one original research-import link')
                link = reused[0]
                origins = {'P196Research13.BDeltaOneFullWord': 51658255092,
                           'P196Research13.BMiddleProjection': 51662260380}
                require(module in origins and link['original_run_id'] == origins[module] and
                        link['current_native_stages'] == 0 and
                        link['original_module_status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                        link['original_aggregate_status'] == 'FAILED',
                        'exact previously accepted direct import of the final Actual component')
                rows = [link]
        require(len(rows) == 1, 'one recorded component state: ' + module)
        return rows[0]

    @staticmethod
    def recorded_object_matches(state, expected):
        keys = ['object_sha256_before_replay', 'object_sha256_after_replay',
                'object_sha256_after_audit', 'object_sha256']
        observed = [state[k] for k in keys if k in state]
        require(observed and all(x == expected for x in observed), 'exact recorded dependency object')

    def validate_component_steps(self, z, report, state, component, expected, destination, prefix=''):
        module = component['module']
        require(state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                state['compile_status'] == 'FRESH_COMPILE_PASSED' and
                state['compile_mode'] == 'fresh_compile' and state['same_object'] is True,
                'origin contains actual fresh compile, replay and imported audit: ' + module)
        for key in ['object_sha256_before_replay', 'object_sha256_after_replay',
                    'object_sha256_after_audit']:
            require(state[key] == component['object_sha256'], 'same origin object through all stages')
        steps = []
        for kind in ['compile', 'replay', 'imported_audit']:
            label = component['steps'][kind]
            found = [x for x in report['steps'] if x['label'] == label]
            require(len(found) == 1, 'one actual component stage: ' + label)
            step = found[0]
            require(step['status'] == 'PASSED' and step['exit'] == 0 and
                    step['wall_timeout'] is False, 'actual successful native stage: ' + label)
            log = z.read(prefix + 'logs/' + label + '.log')
            require(digest(log) == step['log_sha256'], 'actual native log bytes: ' + label)
            (destination / (label + '.log')).write_bytes(log)
            environment = step['environment']
            require(all(environment[k] == '1' for k in
                        ['LEAN_NUM_THREADS', 'KERNEL_REPLAY_JOBS', 'KERNEL_REPLAY_BATCH_SIZE']),
                    'single-process original native stages')
            steps.append((step, log))
        compile_step, replay_step, audit_step = [x[0] for x in steps]
        positions = [report['steps'].index(x) for x, _ in steps]
        require(positions == sorted(positions) and len(set(positions)) == 3,
                'actual compile then replay then imported audit')
        require(all(datetime.fromisoformat(steps[i][0]['finished_at_utc']) <=
                    datetime.fromisoformat(steps[i + 1][0]['started_at_utc']) for i in [0, 1]),
                'actual component native stages do not overlap')
        root = compile_step['cwd']
        sysroot = compile_step['environment']['LEAN_SYSROOT']
        stem = root + '/' + module.replace('.', '/')
        require(compile_step['command'] == [sysroot + '/bin/lean', '-j1',
            '-DwarningAsError=true', '--root=' + root, '-o', stem + '.olean', stem + '.lean'],
            'exact strict original compilation command')
        require(replay_step['command'] == [str(Path(sysroot).parent / 'lean4checker'), module] and
                replay_step['cwd'] == root, 'official checker has one explicit module target')
        audit_command = audit_step['command']
        require(len(audit_command) == 5 and audit_command[:4] == [sysroot + '/bin/lean',
            '-j1', '-DwarningAsError=true', '--root=' + audit_step['cwd']],
            'separate strict import-only audit command')
        require(all(x['environment']['LEAN_PATH'] == root and
                    x['environment']['LEAN_SYSROOT'] == sysroot for x, _ in steps),
                'one complete unchanged original import namespace')
        findings = parse_axioms(steps[2][1].decode())
        require(set(findings) == set(expected['audited_endpoints']) and
                findings == state['axioms'], 'complete exact actual imported audit')
        require(all(set(v) <= set(self.p['allowed_axioms']) for v in findings.values()),
                'component uses only allowed standard axioms')
        return findings

    def original_evidence(self, z, report, pins, component, destination):
        prefix = component.get('evidence_prefix', '')
        if not prefix:
            return report, pins, destination, ''
        require(prefix == 'original_candidate_evidence/' and
                component['module'] == 'P196Research13.BDeltaOneFullWord',
                'only the preserved actual FullWord origin may use nested evidence')
        prior = pins['prior_failed_gate']
        binding = report['prior_failure_binding']
        require(binding['artifact_download_verified'] is True and
                binding['successful_native_stages_repeated'] == 0 and
                binding['original_failure_preserved'] is True, 'original failure and successful stages retained')
        for key in ['artifact_id', 'run_id', 'source_commit', 'zip_sha256']:
            require(binding[key] == prior[key] == component['original_identity'][key],
                    'exact preserved original run identity')
        for row in prior['files'].values():
            raw = z.read(prefix + row['artifact_path'])
            require(len(raw) == row['bytes'] and digest(raw) == row['sha256'],
                    'every preserved original evidence file retains its original bytes')
        receipt_raw = z.read(prefix + 'receipt.json')
        pins_raw = z.read(prefix + 'pins.json')
        require(digest(receipt_raw) == binding['receipt_sha256'] ==
                component['evidence_receipt_sha256'] and
                digest(pins_raw) == component['evidence_pins_sha256'], 'exact original receipt and source pins')
        old, old_pins = json.loads(receipt_raw), json.loads(pins_raw)
        require(old['status'] == 'FAILED' and str(old['workflow_run']) == str(prior['run_id']) and
                str(old['workflow_attempt']) == str(prior['run_attempt']) and
                old['workflow_commit'] == prior['source_commit'], 'original failed aggregate is not relabeled')
        require(old_pins['toolchain'] == self.p['toolchain'] and
                old_pins['allowed_axioms'] == self.p['allowed_axioms'], 'original component proof policy')
        for field in ['compiler_sha256', 'checker_sha256', 'checker_source_commit']:
            require(old_pins['runtime'][field] == old['runtime_reuse'][field] == self.p['runtime'][field],
                    'original component used the same official native tools')
        require(digest(z.read(prefix + 'frozen_packet/runner.py')) == old['runner_sha256'] ==
                prior['files']['runner']['sha256'], 'exact original native controller')
        state = self.component_state(old, component['module'])
        reused = report['accepted_fullword']
        require(reused['original_module_state'] == state and
                reused['original_steps'] == [x for x in old['steps'] if x['label'] in component['steps'].values()] and
                reused['source_sha256'] == component['source_sha256'] and
                reused['object_sha256'] == component['object_sha256'], 'container links to actual original component')
        dest = destination / 'original_candidate_evidence'
        dest.mkdir(exist_ok=True)
        (dest / 'receipt.json').write_bytes(receipt_raw)
        (dest / 'pins.json').write_bytes(pins_raw)
        return old, old_pins, dest, prefix

    def restore_component_group(self, group_name, expected_rows, final_status):
        group = self.p[group_name]
        require(group is not None, 'actual accepted component group is mandatory: ' + group_name)
        expected = {r['module']: r for r in expected_rows}
        components = {r['module']: r for r in group['components']}
        require(len(components) == len(group['components']) and set(components) == set(expected),
                'exact accepted component module set')
        require(final_status is None and group['final'] is None,
                'scope requires actual completed components with their original aggregate status preserved')
        originals = {r['module']: r for r in self.p['dependencies']}
        for module, component in components.items():
            row = expected[module]
            z, report, pins, destination = self.component_archive(
                group_name, component['origin'], group['artifacts'][component['origin']])
            report, pins, destination, prefix = self.original_evidence(z, report, pins, component, destination)
            origin_rows = [r for r in pins['modules'] if r['module'] == module]
            require(len(origin_rows) == 1, 'one pinned origin source: ' + module)
            origin = origin_rows[0]
            raw = z.read(component['source_file'])
            obj = z.read(component['object_file'])
            require(component['source_file'] == prefix + 'frozen_packet/' + origin['source_file'] and
                    component['object_file'] == 'candidate_objects/' + module.replace('.', '/') + '.olean',
                    'exact original artifact source and compiler object members')
            require(len(raw) == component['source_bytes'] == origin['source_bytes'] and
                    digest(raw) == component['source_sha256'] == origin['source_sha256'] and
                    len(obj) == component['object_bytes'] and digest(obj) == component['object_sha256'],
                    'exact actual component source/object bytes')
            require(imports(raw.decode()) == origin['imports'] == row['imports'] and
                    origin['audited_endpoints'] == row['audited_endpoints'], 'frozen component interface')
            if 'source_sha256' in row:
                require(component['source_sha256'] == row['source_sha256'], 'fixed accepted generic source')
            audit = z.read(prefix + 'frozen_packet/' + origin['audit_file']).decode()
            require(audit == 'import ' + module + '\n' + ''.join(
                '#print axioms ' + n + '\n' for n in row['audited_endpoints']), 'exact origin import audit source')
            state = self.component_state(report, module)
            require(state['source_sha256'] == component['source_sha256'], 'same source in actual component state')
            findings = self.validate_component_steps(z, report, state, component, row, destination, prefix)
            accepted = {r['module']: r for r in report['accepted_dependencies']}
            require(len(accepted) == len(report['accepted_dependencies']), 'unique actual dependency evidence')
            require({r['module']: r for r in pins['dependencies']} == accepted,
                    'actual restored dependency set equals frozen original pins')
            for name, pin in accepted.items():
                require(name in originals and pin == originals[name], 'original dependency bytes unchanged')
            pending, required_originals, seen = list(row['imports']), set(), set()
            while pending:
                name = pending.pop()
                if name in seen:
                    continue
                seen.add(name)
                if name in originals:
                    required_originals.add(name)
                    pending.extend(originals[name]['imports'])
                elif name in expected:
                    pending.extend(expected[name]['imports'])
                else:
                    require(name in ['Std', 'Lean', 'Init'] or
                            name.startswith(('Std.', 'Lean.', 'Init.')), 'complete component import closure')
            require(required_originals <= set(accepted), 'all original transitive dependencies accepted')
            for imported in row['imports']:
                if imported in originals:
                    require(imported in accepted, 'actual accepted direct original import')
                elif imported in components:
                    dependency = self.component_state(report, imported)
                    require(dependency['source_sha256'] == components[imported]['source_sha256'],
                            'actual origin source links to accepted research import')
                    self.recorded_object_matches(dependency, components[imported]['object_sha256'])
                else:
                    require(imported in ['Std', 'Lean', 'Init'] or
                            imported.startswith(('Std.', 'Lean.', 'Init.')), 'no unverified component import')
            stem = self.object_root / Path(*module.split('.'))
            stem.parent.mkdir(parents=True, exist_ok=True)
            require(not stem.with_suffix('.lean').exists() and not stem.with_suffix('.olean').exists(),
                    'accepted component never overwrites another namespace object')
            stem.with_suffix('.lean').write_bytes(raw)
            stem.with_suffix('.olean').write_bytes(obj)
            exported = self.output / 'accepted_component_objects' / Path(*module.split('.'))
            exported.parent.mkdir(parents=True, exist_ok=True)
            exported.with_suffix('.lean').write_bytes(raw)
            exported.with_suffix('.olean').write_bytes(obj)
            self.restored_sources[module] = raw.decode()
            self.component_object_pins[module] = {'source_sha256': digest(raw), 'object_sha256': digest(obj)}
            self.report['accepted_components'].append(dict(component, group=group_name, axioms=findings))
            self.save()
