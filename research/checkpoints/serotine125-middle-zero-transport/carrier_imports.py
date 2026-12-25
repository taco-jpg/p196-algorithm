"""Exact accepted component intake. This module starts no native process."""
import hashlib
import io
import json
from pathlib import Path

from runtime_reuse import digest, file_sha, require
from reviewed_runner import parse_axioms
from lean_source import imports as source_imports


def git_blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()


def checked_bytes(raw, pin, label):
    require(len(raw) == pin['bytes'] and digest(raw) == pin['sha256'] and
            git_blob(raw) == pin['git_blob'], 'exact byte identity: ' + label)
    return raw


def project(name):
    return name.startswith(('P196.', 'P196Research13.', 'P196Research70.'))


def runtime_import(name):
    return name in ('Std', 'Lean', 'Init') or name.startswith(('Std.', 'Lean.', 'Init.'))


class CarrierImports:
    def closure_metadata(self):
        self.carrier_manifest = json.loads(self.source_file('inputs/SOURCE_OBJECT_MANIFEST.json').read_text())
        self.closure = json.loads(self.source_file('accepted-middle-closure.json').read_text())
        m, c = self.carrier_manifest, self.closure
        require(m['accepted_module_count'] == 86 and m['file_binding_count'] == 251 and
                m['toolchain'] == self.p['toolchain'] and m['runtime_identity'] == self.p['runtime'],
                'original accepted carrier and exact official runtime')
        require(not m['new_mathematical_credit'] and not m['new_native_processes'] and
                not m['synthetic_traces_or_keys_created'] and not m['pending_C4_source_included'],
                'accepted component carrier has no new proof claim')
        todo, seen = ['P196Research13.BMiddleActual'], set()
        while todo:
            n = todo.pop()
            if n in seen:
                continue
            require(n in m['nodes'] or runtime_import(n), 'accepted closure has no unknown leaf')
            if n not in m['nodes']:
                continue
            seen.add(n)
            todo.extend(m['nodes'][n]['imports'])
        require(len(seen) == 81 and c['roots'] == ['P196Research13.BMiddleActual'] and
                c['nodes'] == {n: m['nodes'][n] for n in sorted(seen)},
                'exact MiddleActual closure, distinct from the C4-value subset')
        bindings = {f['path'].removeprefix('lean/'): f['sha256']
                    for n in sorted(seen) for f in m['nodes'][n]['files']}
        require(len(bindings) == 240 and bindings == c['exact_dependency_bindings'] and
                all(m['exact_dependency_bindings'][k] == v for k, v in bindings.items()),
                '240 unchanged original source/object/trace bindings')
        require(sum(n['cohort'] == 'original_core' for n in c['nodes'].values()) == 78 and
                {n for n, row in c['nodes'].items() if row['cohort'] != 'original_core'} ==
                {'P196Research13.BDeltaOneFullWord', 'P196Research13.BMiddleProjection',
                 'P196Research13.BMiddleActual'}, 'only the three required R13 components')
        self.report.update(exact_transitive_dependency_count=81,
                           accepted_dependency_binding_count=240)

    def restore_carrier(self):
        require(self.carrier_root is not None, 'explicit checked-out accepted carrier directory')
        root = self.carrier_root.resolve()
        require(root.is_dir(), 'accepted carrier parts directory exists')
        index = json.loads(self.source_file('inputs/TRANSPORT_INDEX.json').read_text())
        spec = self.p['accepted_carrier']
        require(index['archive'] == spec['archive'] and
                index['source_object_manifest']['sha256'] == spec['manifest_sha256'] and
                index['transport']['part_count'] == len(index['parts']) == 22,
                'original 22-part transport identity')
        destination = self.output / 'accepted_carrier'
        destination.mkdir()
        archive = destination / index['archive']['file_name']
        cursor = 0
        with archive.open('xb') as out:
            for number, pin in enumerate(index['parts']):
                require(pin['index'] == number and pin['offset'] == cursor and
                        pin['path'] == f'parts/part-{number:03d}.bin' and
                        0 < pin['bytes'] <= 2097152, 'consecutive bounded original parts')
                path = root / pin['path']
                require(path.is_file() and not path.is_symlink(), 'regular original raw part')
                raw = checked_bytes(path.read_bytes(), pin, pin['path'])
                out.write(raw)
                cursor += len(raw)
        require(cursor == index['archive']['bytes'] and file_sha(archive) ==
                index['archive']['sha256'], 'exact reassembled original carrier ZIP')
        inventory = json.loads(self.source_file('inputs/CARRIER_MEMBER_INVENTORY.json').read_text())
        self.object_root = self.work / 'objects'
        self.object_root.mkdir()
        self.restored_sources = {}
        self.original_archives = {}
        with self.open_zip(archive) as z:
            require(len(z.namelist()) == inventory['member_count'] == 266 and
                    set(z.namelist()) == {r['path'] for r in inventory['files']},
                    'complete exact original carrier member inventory')
            for pin in inventory['files']:
                checked_bytes(z.read(pin['path']), pin, pin['path'])
            require(z.read('SOURCE_OBJECT_MANIFEST.json') ==
                    self.source_file('inputs/SOURCE_OBJECT_MANIFEST.json').read_bytes(),
                    'embedded original manifest equals pinned original')
            for label, pin in self.carrier_manifest['original_archives'].items():
                raw = checked_bytes(z.read(pin['carrier_path']), pin, 'original ZIP ' + label)
                self.original_archives[label] = self.open_zip(io.BytesIO(raw))
            for n, row in self.closure['nodes'].items():
                require(row['module'] == n and row['new_native_stages'] == 0 and
                        row['new_mathematical_credit'] is False, 'unchanged accepted node')
                for pin in row['files']:
                    raw = checked_bytes(z.read(pin['path']), pin, pin['path'])
                    original = pin['original_payload']
                    require(raw == self.original_archives[original['archive']].read(original['member']),
                            'same accepted original payload bytes')
                    target = self.object_root / pin['path'].removeprefix('lean/')
                    target.parent.mkdir(parents=True, exist_ok=True)
                    require(not target.exists(), 'fresh isolated accepted object namespace')
                    target.write_bytes(raw)
                    if target.suffix == '.lean':
                        self.restored_sources[n] = raw.decode()
            self.validate_original_acceptance()
        self.check_restored_closure()
        self.report.update(accepted_carrier={
            'origin_commit': spec['source_commit'], 'archive_sha256': file_sha(archive),
            'archive_bytes': archive.stat().st_size,
            'manifest_sha256': spec['manifest_sha256'],
            'selected_modules': 81, 'selected_bindings': 240,
            'full_original_carrier_artifact': str(archive.relative_to(self.output)),
            'new_native_stages': 0},
            dependency_proof_compilations=0, dependency_replays=0,
            ledger_created_or_modified=False)
        self.save()

    def validate_original_acceptance(self):
        def raw(archive, path):
            return self.original_archives[archive].read(path)
        def document(archive, path):
            return json.loads(raw(archive, path))
        time_pins = document('time', 'gate/pins.json')
        gate5_manifest = document('gate5', 'manifest.json')
        gate5_rows = {r['module']: r for r in gate5_manifest['modules']}
        require(len(gate5_rows) == len(gate5_manifest['modules']), 'unique original Gate5 rows')
        a6 = 'gate/original_metadata/accepted_A6/'
        for label, archive, prefix in [('accepted_Gate5', 'gate5', ''),
                                       ('accepted_A6', 'time', a6)]:
            pin = time_pins[label]
            for filename, key in [('manifest.json', 'manifest_sha256'),
                                  ('verification.json', 'report_sha256'),
                                  ('kernel-replay-ok.json', 'ledger_sha256'),
                                  ('native_replay_ledger_binding.json', 'binding_sha256')]:
                require(digest(raw(archive, prefix + filename)) == pin[key],
                        'original accepted metadata: ' + label + '/' + filename)
            report = document(archive, prefix + 'verification.json')
            ledger = document(archive, prefix + 'kernel-replay-ok.json')
            binding = document(archive, prefix + 'native_replay_ledger_binding.json')
            self.require_accepted_report(report, label)
            require(report['source_commit'] == pin['source_commit'] and
                    binding['status'] == 'EXACT_OFFICIAL_LEDGER_COPY' and
                    binding['entries_created_or_modified'] is False and
                    binding['ledger_sha256'] == pin['ledger_sha256'] and
                    binding['report_sha256'] == pin['report_sha256'] and
                    all(ledger.get(n) == k for n, k in
                        report['phases']['kernel_replay']['accepted_module_keys'].items()),
                    'original ledger and report linkage: ' + label)
        old12_raw = raw('time', 'gate/original_metadata/accepted_Gate12/direct196-e764-verification.json')
        require(digest(old12_raw) == time_pins['accepted_Gate12']['report_sha256'],
                'exact original Gate12 report')
        old12 = json.loads(old12_raw)
        self.require_accepted_report(old12, 'accepted_Gate12')
        ar = document('time', a6 + 'verification.json')
        al = document('time', a6 + 'kernel-replay-ok.json')
        am = document('time', a6 + 'manifest.json')
        arows = {r['module']: r for r in am['modules']}
        originals = {r['module']: r for r in time_pins['dependencies']}
        for n, node in self.closure['nodes'].items():
            a = node['acceptance']
            stem = self.object_root / Path(*n.split('.'))
            if node['cohort'] == 'original_core':
                row = node['original_record']
                require(row == originals[n], 'unchanged original78 acceptance tuple')
                source_hash, object_hash = file_sha(stem.with_suffix('.lean')), file_sha(stem.with_suffix('.olean'))
                key = digest(self.p['toolchain'].encode() + stem.with_suffix('.olean').read_bytes() +
                             stem.with_suffix('.trace').read_bytes())
                require(key == row['accepted_kernel_key'] == a['accepted_kernel_key'] and
                        gate5_rows[n]['source_sha256'] == source_hash and
                        gate5_rows[n]['olean_sha256'] == object_hash and
                        gate5_rows[n]['imports'] == row['imports'],
                        'same core source/object/trace key and original manifest')
                if row['evidence'] == 'A6 original ledger':
                    require(al[n] == key and arows[n]['source_sha256'] == source_hash and
                            arows[n]['olean_sha256'] == object_hash, 'original A6 accepted source/object')
                    report = ar
                else:
                    require(row['evidence'] ==
                            'Gate12 original accepted report; exact source/object key reused' and
                            old12['phases']['kernel_replay']['accepted_module_keys'][n] == key,
                            'original Gate12 accepted key')
                    report = old12
                require(report['source_modules_sha256'][n] == source_hash and
                        report['source_commit'] == a['original_report_source_commit'],
                        'original core acceptance source')
                continue
            receipt_pin, pins_pin = a['receipt'], a['pins']
            receipt = json.loads(checked_bytes(raw(receipt_pin['archive'], receipt_pin['member']),
                                              receipt_pin, n + ' original receipt'))
            origin_pins = json.loads(checked_bytes(raw(pins_pin['archive'], pins_pin['member']),
                                                  pins_pin, n + ' original pins'))
            require(str(receipt['workflow_run']) == str(a['original_run_id']) and
                    receipt['workflow_commit'] == a['original_source_commit'] and
                    str(receipt['workflow_attempt']) == str(a['original_run_attempt']) and
                    receipt['status'] == a['original_aggregate_status'] and
                    receipt['pins_sha256'] == pins_pin['sha256'] and
                    origin_pins['toolchain'] == self.p['toolchain'],
                    'truthful original component run; failed aggregate remains failed')
            states = [r for r in receipt['modules'] if r['module'] == n]
            require(len(states) == 1, 'one original component state')
            state = states[0]
            require(state['status'] == a['original_component_status'] ==
                    'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and state['same_object'] and
                    state['source_sha256'] == file_sha(stem.with_suffix('.lean')) and
                    all(state[k] == file_sha(stem.with_suffix('.olean')) for k in
                        ['object_sha256_before_replay', 'object_sha256_after_replay',
                         'object_sha256_after_audit']), 'actual accepted same-object component')
            for stage, label in node['original_record']['steps'].items():
                steps = [s for s in receipt['steps'] if s['label'] == label]
                require(len(steps) == 1 and steps[0]['exit'] == 0 and
                        steps[0]['status'] == 'PASSED' and not steps[0]['wall_timeout'],
                        'original component stage actually passed')
                log_pin = a['native_stage_logs'][stage]
                log = checked_bytes(raw(log_pin['archive'], log_pin['member']), log_pin, label)
                require(steps[0]['log_sha256'] == digest(log), 'original stage log binding')
                if stage == 'imported_audit':
                    findings = parse_axioms(log.decode())
                    require(findings == a['axioms'] == state['axioms'] and
                            all(set(xs) <= set(self.p['allowed_axioms']) for xs in findings.values()),
                            'complete original component axiom results')
        self.report['accepted_components'] = [
            {'module': n, 'original_acceptance': row['acceptance'], 'new_native_stages': 0}
            for n, row in self.closure['nodes'].items() if row['cohort'] != 'original_core']

    def check_restored_closure(self):
        external = []
        for n, row in self.closure['nodes'].items():
            actual = source_imports(self.restored_sources[n])
            require([x for x in actual if project(x)] == [x for x in row['imports'] if project(x)],
                    'actual accepted project imports match unchanged original metadata')
            for name in actual:
                require(name in self.closure['nodes'] or runtime_import(name),
                        'every actual import is in exact namespace or pinned official runtime')
                if runtime_import(name):
                    external.append({'module': n, 'import': name})
        self.report['actual_official_runtime_imports'] = external
        self.report['original_metadata_runtime_imports_not_rewritten'] = True

    def dependency_snapshot(self):
        checked = {}
        for n, row in self.closure['nodes'].items():
            for pin in row['files']:
                relative = pin['path'].removeprefix('lean/')
                path = self.object_root / relative
                require(path.is_file() and not path.is_symlink() and
                        path.stat().st_size == pin['bytes'] and file_sha(path) == pin['sha256'],
                        'accepted dependency stays byte-identical: ' + relative)
                checked[relative] = pin['sha256']
        require(checked == self.closure['exact_dependency_bindings'], 'all240 accepted bindings')
        return checked


