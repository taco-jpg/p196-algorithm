"""Reuse the actual accepted padded object and its complete imported namespace."""
import json
from pathlib import Path
from runtime_reuse import digest, require
from reviewed_runner import imports


class PaddedImport:
    def restore_padded(self):
        spec = self.p['accepted_padded']
        row = self.p['padded_module']
        module = 'P196Research70.BMiddlePaddedValue'
        require(row['module'] == module, 'fixed accepted padded dependency')
        dest = self.output / 'component_provenance/accepted_padded'
        dest.mkdir(parents=True, exist_ok=True)
        with self.open_zip(self.artifact_path('accepted_padded', spec)) as z:
            raw = z.read(spec['receipt_file'])
            pins_raw = z.read(spec['pins_file'])
            require(digest(raw) == spec['receipt_sha256'] and
                    digest(pins_raw) == spec['pins_sha256'], 'exact accepted padded receipt and pins')
            report, pins = json.loads(raw), json.loads(pins_raw)
            require(report['status'] == 'R70_PADDED_GATE_PASSED' and
                    report['all_requested_module_gates_passed'] is True and
                    str(report['workflow_run']) == str(spec['run_id']) and
                    str(report['workflow_attempt']) == str(spec['run_attempt']) and
                    report['workflow_commit'] == spec['source_commit'], 'actual successful padded gate')
            require(pins['schema'] == 'p196-r70-padded-v1' and not pins['preparation_hold'] and
                    pins['toolchain'] == self.p['toolchain'] and
                    pins['allowed_axioms'] == self.p['allowed_axioms'], 'original padded proof policy')
            for field in ['compiler_sha256', 'checker_sha256', 'checker_source_commit']:
                require(pins['runtime'][field] == self.p['runtime'][field] ==
                        report['runtime_reuse'][field], 'same official accepted runtime')
            require(report['runtime_reuse']['runtime_rebuilt'] is False and
                    report['runtime_reuse']['checker_rebuilt'] is False, 'accepted official tools reused')
            for path, expected in pins['prepared_files'].items():
                require(digest(z.read('gate/frozen_packet/' + path)) == expected,
                        'complete original padded packet: ' + path)
            require(report['runner_sha256'] == pins['prepared_files']['padded_runner.py'] ==
                    '9c50316678d1e33af65ff7eacb82095769e7defa148820a9f8014f101cb9094a',
                    'exact independently reviewed accepted padded controller')
            require(pins['shared_helpers'] == self.p['shared_helpers'], 'same shared helper identities')
            for name, expected in pins['shared_helpers'].items():
                require(digest(z.read('gate/frozen_packet/shared_helpers/' + name)) == expected,
                        'unchanged original shared helper')
            originals = {r['module']: r for r in self.p['dependencies']}
            require({r['module']: r for r in pins['dependencies']} == originals and
                    {r['module']: r for r in report['accepted_dependencies']} == originals and
                    len(pins['dependencies']) == len(report['accepted_dependencies']) == 78,
                    'same original78 accepted dependency tuples')
            require(report['native_processes_started'] == 3 and len(report['steps']) == 3 and
                    report['proof_module_compilations'] == report['mathematical_module_replays'] ==
                    report['imported_audit_compilations'] == 1, 'exact actual three-stage padded proof')
            require(all(report[name] == 0 for name in [
                'original_dependency_compilations', 'original_dependency_replays',
                'accepted_research_dependency_compilations', 'accepted_research_dependency_replays',
                'legacy_recovery_compilations', 'legacy_recovery_replays',
                'legacy_imported_audit_compilations']), 'accepted dependencies were reused without native work')
            require(len(pins['modules']) == len(report['modules']) == 1, 'one original padded target')
            origin = pins['modules'][0]
            require(origin['module'] == module and origin['imports'] == row['imports'] and
                    origin['audited_endpoints'] == row['audited_endpoints'], 'exact accepted padded interface')
            source = z.read(spec['source_file'])
            obj = z.read(spec['object_file'])
            require(spec['source_file'] == 'gate/frozen_packet/' + origin['source_file'] and
                    spec['object_file'] == 'gate/candidate_objects/' + module.replace('.', '/') + '.olean',
                    'original source and object members')
            require(digest(source) == origin['source_sha256'] == spec['source_sha256'] ==
                    row['source_sha256'] and len(source) == origin['source_bytes'] == spec['source_bytes'] and
                    digest(obj) == spec['object_sha256'] and len(obj) == spec['object_bytes'],
                    'exact accepted padded source and compiler object')
            require(imports(source.decode()) == row['imports'], 'unchanged padded imports')
            audit = z.read('gate/frozen_packet/' + origin['audit_file']).decode()
            require(audit == 'import ' + module + '\n' + ''.join(
                '#print axioms ' + name + '\n' for name in row['audited_endpoints']),
                'original complete three-endpoint imported audit')
            state = self.component_state(report, module)
            require(state['source_sha256'] == spec['source_sha256'], 'same source in accepted proof state')
            findings = self.validate_component_steps(
                z, report, state, dict(spec, module=module), row, dest, 'gate/')

            accepted = {r['module']: r for r in report['accepted_components']}
            require(len(accepted) == len(report['accepted_components']) == 4 and
                    set(accepted) == set(self.component_object_pins),
                    'all four preceding accepted research imports are present')
            expected_snapshot = {}
            for name, pin in originals.items():
                for f in pin['files']:
                    expected_snapshot[name.replace('.', '/') + Path(f['path']).suffix] = f['sha256']
            for name, pin in self.component_object_pins.items():
                require(accepted[name]['source_sha256'] == pin['source_sha256'] and
                        accepted[name]['object_sha256'] == pin['object_sha256'],
                        'actual padded proof used the separately accepted research objects')
                expected_snapshot[name.replace('.', '/') + '.lean'] = pin['source_sha256']
                expected_snapshot[name.replace('.', '/') + '.olean'] = pin['object_sha256']
            require(len(expected_snapshot) == 242 and
                    report['dependency_snapshot_before_native'] == expected_snapshot ==
                    report['dependency_snapshot_after_native'], 'complete unchanged original padded import namespace')
            (dest / 'receipt.json').write_bytes(raw)
            (dest / 'pins.json').write_bytes(pins_raw)
            stem = self.object_root / Path(*module.split('.'))
            stem.parent.mkdir(parents=True, exist_ok=True)
            require(not stem.with_suffix('.lean').exists() and not stem.with_suffix('.olean').exists(),
                    'accepted padded object does not overwrite another import')
            stem.with_suffix('.lean').write_bytes(source)
            stem.with_suffix('.olean').write_bytes(obj)
            exported = self.output / 'accepted_component_objects' / Path(*module.split('.'))
            exported.parent.mkdir(parents=True, exist_ok=True)
            exported.with_suffix('.lean').write_bytes(source)
            exported.with_suffix('.olean').write_bytes(obj)
            self.restored_sources[module] = source.decode()
            self.component_object_pins[module] = {
                'source_sha256': digest(source), 'object_sha256': digest(obj)}
            self.report['accepted_components'].append(dict(spec, module=module,
                group='accepted_padded', axioms=findings, original_gate_status=report['status'],
                new_native_stages=0, accepted_original_namespace_files=242))
            self.save()
