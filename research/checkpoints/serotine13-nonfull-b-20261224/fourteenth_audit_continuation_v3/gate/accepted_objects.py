"""Restore exact accepted P196 objects; execute no mathematical checker."""
import hashlib
import json
from pathlib import Path

from runtime_reuse import digest, require


class AcceptedObjects:
    def accepted_archive(self, label):
        pin = self.p[label]
        archive = self.open_zip(self.artifact_path(label, pin))
        data = {name: archive.read(name) for name in
                ['manifest.json', 'verification.json', 'kernel-replay-ok.json',
                 'native_replay_ledger_binding.json']}
        for name, key in [('manifest.json', 'manifest_sha256'),
                          ('verification.json', 'report_sha256'),
                          ('kernel-replay-ok.json', 'ledger_sha256'),
                          ('native_replay_ledger_binding.json', 'binding_sha256')]:
            require(digest(data[name]) == pin[key], label + ': exact original ' + name)
        manifest, report, ledger, binding = [json.loads(data[name]) for name in
            ['manifest.json', 'verification.json', 'kernel-replay-ok.json',
             'native_replay_ledger_binding.json']]
        require(manifest['source_commit'] == report['source_commit'] == pin['source_commit'],
                label + ': original source commit')
        require(str(manifest['run_id']) == str(pin['run_id']) and
                str(manifest['run_attempt']) == str(pin['run_attempt']),
                label + ': original workflow identity')
        self.require_accepted_report(report, label)
        require(binding['status'] == 'EXACT_OFFICIAL_LEDGER_COPY' and
                binding['entries_created_or_modified'] is False,
                label + ': unchanged original official ledger')
        require(binding['ledger_sha256'] == digest(data['kernel-replay-ok.json']) and
                binding['report_sha256'] == digest(data['verification.json']) and
                binding['source_commit'] == pin['source_commit'] and
                str(binding['run_id']) == str(pin['run_id']), label + ': ledger binding')
        require(all(ledger.get(m) == k for m, k in
                    report['phases']['kernel_replay']['accepted_module_keys'].items()),
                label + ': exact accepted selected keys')
        destination = self.output / 'original_metadata' / label
        destination.mkdir(parents=True, exist_ok=True)
        for name, raw in data.items():
            (destination / name).write_bytes(raw)
        return archive, manifest, report, ledger

    def require_accepted_report(self, report, label):
        require(report['status'] == 'passed' and not report['errors'],
                label + ': original successful report')
        require(report['toolchain'] == self.p['toolchain'], label + ': exact toolchain')
        require(all(report['phases'][phase]['status'] == 'passed' for phase in
                    ['rules', 'build', 'kernel_replay', 'axioms']),
                label + ': all four original gate phases')
        replay = report['phases']['kernel_replay']
        require(replay['incomplete_count'] == 0 and not replay['errors'],
                label + ': completed original kernel scope')

    def restore_p196(self):
        self.report['phase'] = 'accepted_dependency_identity'
        self.save()
        g, gm, gr, gl = self.accepted_archive('accepted_Gate5')
        a, am, ar, al = self.accepted_archive('accepted_A6')
        z = self.open_zip(self.artifact_path('accepted_Gate12', self.p['accepted_Gate12']))
        try:
            require(z.namelist() == ['direct196-e764-verification.json'],
                    'Gate12 is an original report-only artifact')
            raw = z.read('direct196-e764-verification.json')
            require(digest(raw) == self.p['accepted_Gate12']['report_sha256'],
                    'exact original Gate12 report')
            old = json.loads(raw)
            self.require_accepted_report(old, 'accepted_Gate12')
            require(old['source_commit'] == self.p['accepted_Gate12']['source_commit'],
                    'Gate12 original source commit')
            destination = self.output / 'original_metadata/accepted_Gate12'
            destination.mkdir(parents=True, exist_ok=True)
            (destination / 'direct196-e764-verification.json').write_bytes(raw)
            rows = {row['module']: row for row in gm['modules']}
            arows = {row['module']: row for row in am['modules']}
            require(len(rows) == len(gm['modules']), 'unique Gate5 container modules')
            require(gr['phases']['kernel_replay']['requested_replay_count'] == 9,
                    'original nonempty Gate5 replay scope')
            checked = []
            self.object_root = self.work / 'objects'
            self.object_root.mkdir()
            self.restored_sources = {}
            provenance = self.p['original_job_provenance_only_dependencies']
            if provenance:
                require([pin['module'] for pin in provenance] == [
                    'P196.Direct196Overflow.ZeroGapBValue', 'P196.Foundations.IncomingCarry'],
                    'only the two observed unused original-job provenance records')
            else:
                # Original successful run51678333356 supplies this exact93-row closure.
                relative = 'provenance/required_original93_pins.json'
                identity = 'a1365cd38568b152b702b79d8b1a4a3280837c0c006d04e1e1cedca3e6fd6f59'
                original_raw = self.source_file(relative).read_bytes()
                carrier = self.p['accepted_research_artifacts']['accepted_twelfth_control']
                require(digest(original_raw) == identity == self.p['prepared_files'].get(relative) and
                        carrier['pins_sha256'] == identity and carrier['artifact_id'] == 17806057316 and
                        carrier['run_id'] == 51678333356,
                        'exact originally accepted93-input carrier, with current frozen original pins')
                original93 = json.loads(original_raw)['dependencies']
                current93 = self.p['dependencies']
                names93 = {pin['module'] for pin in current93}
                require(current93 == original93 and len(current93) == len(names93) == 93 and
                        self.p['dependency_count'] == 93 and
                        {'P196.Direct196Overflow.ZeroGapBValue', 'P196.Foundations.IncomingCarry'} <= names93 and
                        self.p['original_job_provenance_compatibility'] == {},
                        'empty provenance only for the exact required original93 complete accepted tuples')
                self.report['required_original93_pins_sha256'] = identity
                self.report['required_original93_closure_bound'] = True
            provenance_names = {pin['module'] for pin in provenance}
            require(not provenance_names.intersection(pin['module'] for pin in self.p['dependencies']),
                    'provenance-only records are outside the current mathematical closure')
            self.validated_provenance_only_dependencies = {}
            for pin in self.p['dependencies'] + provenance:
                module, key = pin['module'], pin['accepted_kernel_key']
                row = rows[module]
                require(row['imports'] == pin['imports'], 'exact declared imports: ' + module)
                stem = 'lean/' + module.replace('.', '/')
                wanted = {stem + ext for ext in ['.lean', '.olean', '.trace']}
                require({f['path'] for f in pin['files']} == wanted, 'complete dependency triple')
                pieces = {}
                for f in pin['files']:
                    data = g.read(f['path'])
                    require(len(data) == f['bytes'] and digest(data) == f['sha256'],
                            'pinned original dependency bytes: ' + f['path'])
                    pieces[Path(f['path']).suffix] = data
                source_hash, object_hash = digest(pieces['.lean']), digest(pieces['.olean'])
                require(row['source_sha256'] == source_hash and
                        row['olean_sha256'] == object_hash, 'Gate5 manifest bytes: ' + module)
                computed = hashlib.sha256(self.p['toolchain'].encode() +
                    pieces['.olean'] + pieces['.trace']).hexdigest()
                require(computed == key, 'original official replay-key algorithm: ' + module)
                evidence = pin['evidence']
                if evidence == 'Gate5 original fresh replay report and exact official ledger':
                    require(gr['phases']['kernel_replay']['accepted_module_keys'].get(module)
                            == gl.get(module) == key, 'original fresh Gate5 acceptance: ' + module)
                    source_report = gr
                elif evidence == 'A6 original ledger':
                    require(al.get(module) == key, 'original A6 accepted ledger key: ' + module)
                    accepted = arows[module]
                    require(accepted['source_sha256'] == source_hash and
                            accepted['olean_sha256'] == object_hash,
                            'exact original A6 source/object: ' + module)
                    source_report = ar
                else:
                    require(evidence == 'Gate12 original accepted report; exact source/object key reused',
                            'known original acceptance evidence')
                    require(old['phases']['kernel_replay']['accepted_module_keys'].get(module) == key,
                            'original Gate12 accepted key: ' + module)
                    source_report = old
                require(source_report['source_modules_sha256'].get(module) == source_hash,
                        'accepted source hash from original report: ' + module)
                if module in provenance_names:
                    # Same original byte/key checks, with no current source/object/trace copy.
                    self.validated_provenance_only_dependencies[module] = pin
                    continue
                local = self.object_root / Path(*module.split('.'))
                local.parent.mkdir(parents=True, exist_ok=True)
                for ext, data in pieces.items():
                    local.with_suffix(ext).write_bytes(data)
                self.restored_sources[module] = pieces['.lean'].decode()
                checked.append(pin)
            require(set(self.validated_provenance_only_dependencies) == provenance_names,
                    'both provenance-only records passed their original acceptance checks')
            self.report['original_job_provenance_only_dependencies'] = provenance
            self.report['provenance_only_objects_materialized'] = 0
            self.report['provenance_only_native_stages'] = 0
            self.report['accepted_dependencies'] = checked
            self.report['dependency_count'] = len(checked)
            self.report['dependency_proof_compilations'] = 0
            self.report['dependency_replays'] = 0
            self.report['ledger_created_or_modified'] = False
            self.save()
        finally:
            g.close()
            a.close()
            z.close()
