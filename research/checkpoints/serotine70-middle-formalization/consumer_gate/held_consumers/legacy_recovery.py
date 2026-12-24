"""Exact cache reuse; preserve Temporal; recover only three missing unchanged sources."""
import hashlib
import json
import os
from pathlib import Path

from runtime_reuse import digest, file_sha, require


class LegacyRecovery:
    def temporal_carrier_pieces(self, row, old):
        pin = self.p['accepted_temporal_carrier']
        require(row['module'] == pin['module'] == 'P196.Agent119EightFamilies.TemporalResidues',
                'only the known accepted Temporal carrier')
        archive = self.source_file(pin['file'])
        require(archive.stat().st_size == pin['bytes'] and file_sha(archive) == pin['sha256'],
                'frozen original Temporal carrier ZIP')
        with self.open_zip(archive) as z:
            data = {}
            for kind, record in pin['members'].items():
                raw = z.read(record['path'])
                require(len(raw) == record['bytes'] and digest(raw) == record['sha256'],
                        'exact original Temporal carrier member: ' + kind)
                data[kind] = raw
        original = json.loads(data['report'])
        self.require_accepted_report(original, 'accepted_temporal_carrier')
        dependencies = json.loads(data['dependencies'])
        binding = json.loads(data['binding'])
        require(binding['verification_report_sha256'] == pin['members']['report']['sha256'] and
                binding['source_commit'] == original['source_commit'] and
                binding['run_id'] == pin['original_run_id'], 'Temporal original verification provenance')
        module, key = row['module'], row['accepted_kernel_key']
        record = dependencies['records'][module]
        require(dependencies['status'] == 'passed' and not dependencies['errors'] and
                dependencies['native_invocations'] == 0 and not dependencies['ledger_modified'] and
                record['matches_original_accepted_key'] and record['key'] == key and
                record['source_sha256'] == row['source_sha256'] == digest(data['source']) and
                record['products']['.olean'] == digest(data['object']) and
                record['products']['.trace'] == digest(data['trace']),
                'original dependency ledger binds the exact Temporal bytes')
        require(original['source_modules_sha256'][module] == old['source_modules_sha256'][module] ==
                row['source_sha256'] and original['phases']['kernel_replay']['accepted_module_keys'][module] ==
                old['phases']['kernel_replay']['accepted_module_keys'][module] == key and
                hashlib.sha256(self.p['toolchain'].encode() + data['object'] + data['trace']).hexdigest() == key,
                'Temporal original toolchain/object/trace key matches both accepted reports')
        require(data['source'] == self.source_file(row['source_file']).read_bytes(),
                'unchanged Temporal source')
        dest = self.output / 'original_metadata/accepted_temporal_carrier'
        dest.mkdir(parents=True, exist_ok=True)
        for kind in ['report', 'dependencies', 'binding']:
            (dest / (kind + '.json')).write_bytes(data[kind])
        self.report['accepted_temporal_carrier'] = {k: pin[k] for k in
            ['source_commit', 'repository_path', 'git_blob', 'sha256', 'bytes', 'original_run_id']}
        self.report['accepted_temporal_carrier'].update(
            accepted_kernel_key=key, new_native_stages=0, same_original_bytes=True)
        return {'.olean': data['object'], '.trace': data['trace']}

    def prepare_legacy(self):
        spec = self.p['accepted_full92af']
        with self.open_zip(self.artifact_path('accepted_full92af', spec)) as z:
            require(z.namelist() == [spec['report_member']], 'original report-only full92af artifact')
            raw = z.read(spec['report_member'])
        require(digest(raw) == spec['report_sha256'], 'exact original full92af receipt')
        old = json.loads(raw)
        self.require_accepted_report(old, 'accepted_full92af')
        require(old['source_commit'] == spec['source_commit'], 'original full92af source commit')
        originals = {r['module']: r for r in self.p['dependencies']}
        self.legacy_missing_modules = []
        for row in self.p['legacy_modules']:
            for imported in row['imports']:
                if imported in originals:
                    pin = originals[imported]
                    source_pin = next(f for f in pin['files'] if f['path'].endswith('.lean'))
                    require(old['phases']['kernel_replay']['accepted_module_keys'].get(imported) ==
                            pin['accepted_kernel_key'] and old['source_modules_sha256'].get(imported) ==
                            source_pin['sha256'], 'legacy imports use the same already-accepted original objects')
        job = self.api('/actions/jobs/' + str(self.p['legacy_cache']['proof_job_id']))
        require(job['run_id'] == spec['run_id'] and job['conclusion'] == 'success' and
                job['status'] == 'completed', 'the original proof job succeeded')
        meta = self.output / 'original_metadata/accepted_full92af'
        meta.mkdir(parents=True, exist_ok=True)
        (meta / 'verification.json').write_bytes(raw)
        (meta / 'proof_job.json').write_text(json.dumps(job, indent=2, sort_keys=True) + '\n')
        cache = self.p['legacy_cache']
        require(os.environ.get('LEGACY_CACHE_ACTION_OUTCOME') == 'success' and
                os.environ.get('LEGACY_CACHE_REQUESTED_KEY') == cache['key'] and
                os.environ.get('LEGACY_CACHE_PRIMARY_KEY') == cache['key'],
                'the standard exact-key cache restore action completed')
        hit = os.environ.get('LEGACY_CACHE_HIT', '')
        matched = os.environ.get('LEGACY_CACHE_MATCHED_KEY', '')
        require(hit in ['true', 'false', ''], 'recognized standard cache-hit output')
        root = Path(os.environ['GITHUB_WORKSPACE']) / cache['path']
        if hit == 'true':
            require(matched == cache['key'], 'exact cache identity; no prefix restore')
            ledger_path = root / 'kernel-replay-ok.json'
            require(ledger_path.is_file() and not ledger_path.is_symlink(), 'original cached replay ledger')
            ledger_raw = ledger_path.read_bytes()
            ledger = json.loads(ledger_raw)
            (meta / 'kernel-replay-ok.json').write_bytes(ledger_raw)
            self.legacy_recovery_needed = False
        else:
            require(hit == '', 'false means disabled caching or a nonexact hit, not a cache miss')
            require(matched == '', 'a nonexact restored cache must fail closed, not regenerate')
            require(not root.exists() or not any(root.iterdir()),
                    'recorded cache miss leaves no restored or preexisting cache contents')
            self.legacy_recovery_needed = True
            ledger = {}
        self.report['legacy_cache_restore'] = {
            'action': 'actions/cache/restore@v4', 'requested_key': cache['key'],
            'primary_key_output': os.environ['LEGACY_CACHE_PRIMARY_KEY'],
            'action_outcome': 'success', 'cache_hit_output': hit, 'matched_key_output': matched,
            'status': 'STANDARD_CACHE_ACTION_NO_MATCH' if self.legacy_recovery_needed else 'EXACT_CACHE_HIT',
            'connector_cache_api_used': False, 'recovery_authorized_by_actual_no_match': self.legacy_recovery_needed}
        for row in self.p['legacy_modules']:
            module = row['module']
            source = self.source_file(row['source_file']).read_bytes()
            key = row['accepted_kernel_key']
            require(old['source_modules_sha256'].get(module) == digest(source) == row['source_sha256'] and
                    old['phases']['kernel_replay']['accepted_module_keys'].get(module) == key,
                    'exact established original source and acceptance key')
            stem = self.object_root / Path(*module.split('.'))
            stem.parent.mkdir(parents=True, exist_ok=True)
            require(not stem.with_suffix('.lean').exists() and not stem.with_suffix('.olean').exists(),
                    'no namespace overwrite during legacy staging')
            stem.with_suffix('.lean').write_bytes(source)
            self.restored_sources[module] = source.decode()
            if self.legacy_recovery_needed:
                if module == self.p['accepted_temporal_carrier']['module']:
                    pieces = self.temporal_carrier_pieces(row, old)
                    status = 'ORIGINAL_ACCEPTED_CARRIER_REUSED'
                else:
                    self.legacy_missing_modules.append(module)
                    continue
            else:
                cached = root / 'build/lib/lean' / Path(*module.split('.'))
                pieces = {}
                for ext in ['.olean', '.trace']:
                    path = cached.with_suffix(ext)
                    require(path.is_file() and not path.is_symlink(), 'complete exact cached object/trace pair')
                    pieces[ext] = path.read_bytes()
                status = 'ORIGINAL_ACCEPTED_CACHE_REUSED'
            combined = hashlib.sha256(self.p['toolchain'].encode() +
                                      pieces['.olean'] + pieces['.trace']).hexdigest()
            require(combined == key and (self.legacy_recovery_needed or key == ledger.get(module)),
                    'same original accepted object/trace/toolchain key')
            for ext, data in pieces.items():
                stem.with_suffix(ext).write_bytes(data)
                out = self.output / 'legacy_objects' / Path(*module.split('.'))
                out.parent.mkdir(parents=True, exist_ok=True)
                out.with_suffix(ext).write_bytes(data)
            self.component_object_pins[module] = {'source_sha256': digest(source),
                'object_sha256': digest(pieces['.olean']), 'trace_sha256': digest(pieces['.trace'])}
            self.report['legacy_modules'].append({'module': module, 'status': status,
                'source_sha256': digest(source), 'object_sha256': digest(pieces['.olean']),
                'trace_sha256': digest(pieces['.trace']), 'accepted_kernel_key': key,
                'recompiled': False, 'replayed': False, 'imported_audit_compilations': 0})
            self.save()
        expected = [r['module'] for r in self.p['legacy_modules']
                    if r['module'] != 'P196.Agent119EightFamilies.TemporalResidues']
        require(self.legacy_missing_modules == (expected if self.legacy_recovery_needed else []),
                'only three unavailable legacy modules can require recovery')
        self.report['legacy_missing_modules'] = self.legacy_missing_modules
        self.save()

    def recover_legacy(self):
        if not self.legacy_recovery_needed:
            return
        for index, row in enumerate(self.p['legacy_modules']):
            if row['module'] not in self.legacy_missing_modules:
                continue
            self.verify_module(row, 'legacy_' + str(index).zfill(2), legacy=True)
            stem = self.object_root / Path(*row['module'].split('.'))
            require(not stem.with_suffix('.trace').exists(), 'never fabricate an original Lake trace')
            self.component_object_pins[row['module']] = {
                'source_sha256': row['source_sha256'], 'object_sha256': file_sha(stem.with_suffix('.olean'))}
        require(self.report['legacy_recovery_compilations'] == 3 and
                self.report['legacy_recovery_replays'] == 3 and
                self.report['legacy_imported_audit_compilations'] == 3,
                'only three unchanged established modules recovered; Temporal reused')
