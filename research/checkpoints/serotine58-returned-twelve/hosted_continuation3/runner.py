#!/usr/bin/env python3
"""One continuation for the two missing fifth targets.

Preparation validates actual evidence and dependency bytes without starting Lean.
Execution reuses two objects accepted in the first run and the Fourth object
accepted in the third run. Only the two remaining fifth targets are compiled,
replayed and audited. Exactly three reviewed failed prior runs are allowed.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import subprocess
import sys
import tarfile
import time
import urllib.request

from runtime_reuse import ArtifactRuntime, SafeRedirect, digest, file_sha, require, save_json
from lean_source import strip as strip_lean, imports as lean_imports, banned_matches, meta_matches


ALL_TARGETS = [
    ('PeriodicSegment', ['repeat_periodic', 'repeat_offset', 'repeat_next', 'phase_preserved',
        'even_two_offset_bound', 'repeat_next_two', 'repeat_states', 'repeat_edges',
        'repeat_odd_guards', 'periodic_extension']),
    ('SourceReplacementPeriodization', ['block_of_absolute', 'source_replacement_periodization']),
    ('ReturnedTwelveCoherentFourth', ['literal_twelve', 'rowCertificate_all', 'closing_edge',
        'closing_odd_guard', 'same_port_period_twelve', 'coherent_every_horizon',
        'bulk_eq_sixValue', 'coherent_every_horizon_sixValue']),
    ('CoherentFifthStream', ['coherent_fifth_implies_fourth', 'fields_fifth_update',
        'fields_coherent_fifth_up_to']),
    ('ReturnedTwelveCoherentFifth', ['literal_twelve', 'rowCertificate_all',
        'same_fifth_port_period_twelve', 'coherent_every_horizon', 'coherent_every_horizon_sixValue'])]
REUSED_TARGETS, TARGETS = ALL_TARGETS[:2], ALL_TARGETS[3:]
FOURTH_MODULE = 'P196.UniformSixRelaxationProbe.ReturnedTwelveCoherentFourth'
FOURTH_ENDPOINTS = ['UniformSixRelaxationProbe.ReturnedTwelveCoherentFourth.' + endpoint
                    for endpoint in ALL_TARGETS[2][1]]
REUSED_MODULES = ['P196.UniformSixRelaxationProbe.' + name for name, _ in REUSED_TARGETS]
MODULES = ['P196.UniformSixRelaxationProbe.' + name for name, _ in TARGETS]
ENDPOINTS = {module: ['UniformSixRelaxationProbe.' + name + '.' + endpoint
                     for endpoint in endpoints]
             for module, (name, endpoints) in zip(MODULES, TARGETS)}
REUSED_ENDPOINTS = {module: ['UniformSixRelaxationProbe.' + name + '.' + endpoint
                            for endpoint in endpoints]
                    for module, (name, endpoints) in zip(REUSED_MODULES, REUSED_TARGETS)}
PRIOR_RUN = 51655714232
PRIOR_ARTIFACT = 17797025919
PRIOR_COMMIT = '6cf653fc84ba45974a216a78021575f2ab700848'
PRIOR_ZIP_SHA256 = 'bf6cb0862c38738796fd09a8afa6da4a864f3f997dc32b352f4897a7891d6bcb'
FAILED_CONTINUATION_RUN = 51658421123
FAILED_CONTINUATION_ARTIFACT = 17797956114
FAILED_CONTINUATION_COMMIT = '416b6cc9040f2eb68c18fd8afb6a3095325df3b6'
FAILED_CONTINUATION_ZIP_SHA256 = '0d5ed764768484122423991550fd3f14c7a32e5922c4b94ceca1ee968c0a6f47'
FOURTH_ACCEPTANCE_RUN = 51661153538
FOURTH_ACCEPTANCE_ARTIFACT = 17799381316
FOURTH_ACCEPTANCE_COMMIT = '6782cdb57b3e0ae5cf99d4d6b34492fcb8dbb43a'
FOURTH_ACCEPTANCE_ZIP_SHA256 = '2e1cf8111be19690d640b270ad162da3984aa27728b3aeee6d7972514bc71983'
DEPENDENCY_ROOT = 'P196.UniformSixRelaxationProbe.CoherentFourthStream'
GATE_WALL_BUDGET_SECONDS = 20400

LIMITS = {'address_space_bytes': 8589934592, 'cpu_seconds': 1200,
          'wall_seconds': 1200, 'kernel_processes': 1}
ALLOWED_AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
NATIVE_STOP_SIGNALS = {signal.SIGTERM, signal.SIGINT}


class NativeInterrupted(RuntimeError):
    pass


def native_signal_handler(signum, _frame):
    raise NativeInterrupted('Received ' + signal.Signals(signum).name)


def utc_now():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds')


def imports(source):
    return lean_imports(source)


def project_imports(source):
    names = imports(source)
    require(all(name.startswith(('P196.', 'Std.', 'Lean.', 'Init.')) or
                name in ['Std', 'Lean', 'Init'] for name in names),
            'only original project and standard-library imports')
    return [name for name in names if name.startswith('P196.')]


def parse_axioms(text):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|"
                         r"does not depend on any axioms)")
    require(not pattern.sub('', text).strip(), 'unrecognized axiom-audit output')
    findings = {}
    for match in pattern.finditer(text):
        require(match[1] not in findings, 'exactly one audit result per endpoint')
        findings[match[1]] = [x.strip() for x in (match[2] or '').split(',') if x.strip()]
    return findings


class Hold(RuntimeError):
    pass


class Gate(ArtifactRuntime):
    def __init__(self, args):
        self.started_monotonic = time.monotonic()
        self.pins_path = Path(args.pins).resolve()
        self.packet = self.pins_path.parent
        self.p = json.loads(self.pins_path.read_text())
        self.work, self.output = Path(args.work).resolve(), Path(args.output).resolve()
        require(len({self.packet, self.work, self.output}) == 3,
                'packet, work, and evidence directories must be distinct')
        require(not self.work.exists() or not any(self.work.iterdir()),
                'fresh work directory; never overwrite another run')
        require(not self.output.exists() or not any(self.output.iterdir()),
                'fresh evidence directory; never overwrite another run')
        self.work.mkdir(parents=True, exist_ok=True)
        self.output.mkdir(parents=True, exist_ok=True)
        self.opener = urllib.request.build_opener(SafeRedirect())
        self.base = 'https://api.github.com/repos/' + self.p['repository']
        self.report = {
            'schema': self.p['schema'], 'status': 'PREPARING', 'phase': 'source_preflight',
            'started_at_utc': utc_now(), 'workflow_commit': os.environ.get('GITHUB_SHA'),
            'workflow_run': os.environ.get('GITHUB_RUN_ID'),
            'workflow_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
            'runner_sha256': file_sha(__file__), 'pins_sha256': file_sha(self.pins_path),
            'target_modules': MODULES,
            'target_source_sha256': {r['module']: r['source_sha256'] for r in self.p['modules']},
            'modules': [], 'completed_modules': [], 'reused_modules': [],
            'reused_endpoint_count': 0, 'all_two_continuation_targets_verified': False,
            'artifacts': {}, 'steps': [], 'native_processes_started': 0,
            'target_compilations': 0, 'target_replays': 0, 'imported_audits': 0,
            'dependency_compilations': 0, 'dependency_replays': 0,
            'all_five_targets_verified': False,
            'canonical_whole_project_pass': False, 'p196_proved_or_disproved': False,
            'physical_cap_claimed': False, 'ordinary_reverse_add_return_claimed': False,
            'scope': self.p['scope']}
        self.save()

    def save(self):
        save_json(self.output / 'receipt.json', self.report)

    def packet_file(self, relative):
        rel = PurePosixPath(relative)
        require(not rel.is_absolute() and '..' not in rel.parts and '\\' not in relative,
                'regular packet-relative path')
        path = self.packet / Path(*rel.parts)
        require(path.is_file() and not path.is_symlink(), 'regular frozen file: ' + relative)
        require(path.resolve().is_relative_to(self.packet), 'file stays inside packet')
        require(not any(parent.is_symlink() for parent in path.parents if parent != self.packet),
                'packet file has no directory symlink')
        return path

    def reconstruct_archive(self):
        transport = self.p['archive_transport']
        manifest_path = self.packet_file(transport['manifest_file'])
        require(file_sha(manifest_path) == transport['manifest_sha256'], 'frozen chunk manifest')
        manifest = json.loads(manifest_path.read_text())
        archive = self.p['accepted_archive']
        require(manifest['archive_file'] == archive['file'] == 'accepted_dependencies.tar.gz' and
                manifest['archive_bytes'] == archive['bytes'] == 18120827 and
                manifest['archive_sha256'] == archive['sha256'] ==
                'f1b06444b8f1a60c3d468d35141d27003ee3f75297d635d69bbbbde4f12942b8',
                'unchanged whole accepted archive identity')
        parts = manifest['parts']
        require(parts == transport['parts'] and len(parts) == transport['part_count'] == 35,
                'exact ordered chunk manifest')
        expected = ['accepted_dependency_parts/part-' + str(i).zfill(3) for i in range(35)]
        require([row['path'] for row in parts] == expected, 'no duplicate or reordered chunks')
        part_root = self.packet / 'accepted_dependency_parts'
        require(part_root.is_dir() and not part_root.is_symlink(), 'real packet chunk directory')
        require({p.relative_to(self.packet).as_posix() for p in part_root.iterdir()} == set(expected),
                'no missing or extra dependency chunks')
        target = self.packet / archive['file']
        existed = target.exists() or target.is_symlink()
        if existed:
            require(target.is_file() and not target.is_symlink() and
                    target.stat().st_size == archive['bytes'] and file_sha(target) == archive['sha256'],
                    'existing archive must already match; never replace wrong bytes')
        temporary = self.packet / (archive['file'] + '.assembling')
        require(not temporary.exists() and not temporary.is_symlink(), 'fresh archive assembly path')
        combined, total = hashlib.sha256(), 0
        try:
            with temporary.open('xb') as output:
                for index, row in enumerate(parts):
                    data = self.packet_file(row['path']).read_bytes()
                    require(len(data) == row['bytes'] == (524288 if index < 34 else 295035)
                            and digest(data) == row['sha256'], 'exact dependency chunk: ' + row['path'])
                    require(hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
                            == row['git_blob_sha'], 'exact immutable Git chunk object')
                    output.write(data)
                    combined.update(data)
                    total += len(data)
                output.flush()
                os.fsync(output.fileno())
            require(total == archive['bytes'] and combined.hexdigest() == archive['sha256'],
                    'reassembled archive exact whole bytes and SHA256')
            if existed:
                temporary.unlink()
            else:
                os.link(temporary, target)
                temporary.unlink()
        finally:
            if temporary.exists():
                temporary.unlink()
        self.report['archive_transport'] = {
            'manifest_sha256': transport['manifest_sha256'], 'part_count': len(parts),
            'archive_sha256': combined.hexdigest(), 'archive_bytes': total,
            'existing_correct_archive_reused': existed, 'status': 'EXACT_BYTES_REASSEMBLED'}
        self.save()

    def preflight(self):
        require(self.p['schema'] == 'p196-r58-returned-twelve-two-target-continuation-v3', 'fixed schema')
        require([r['module'] for r in self.p['modules']] == MODULES and
                self.p['module_count'] == 2, 'two missing targets in fixed dependency order')
        require(self.p['allowed_axioms'] == ALLOWED_AXIOMS, 'fixed standard axiom policy')
        require(self.p['resource_limits'] == LIMITS, 'single-process 8GiB/1200s limits')
        require(self.p['whole_gate_wall_budget_seconds'] == GATE_WALL_BUDGET_SECONDS and
                self.p['workflow_timeout_minutes'] == 360,
                '340-minute graceful budget inside the 360-minute hosted job')
        require(self.p['prior_run_policy'] == 'ALLOW_ONLY_EXACT_REVIEWED_FAILED_RUNS_51655714232_51658421123_51661153538',
                'no automatic repetition of partially completed gates')
        require(self.p['toolchain'] == self.p['runtime']['toolchain'] ==
                'leanprover/lean4:v4.19.0', 'pinned Lean 4.19.0')
        require(self.p['claims'] == {
            'p196_proved_or_disproved': False, 'physical_cap': False,
            'ordinary_reverse_add_return': False, 'conditional_generic_periodization': True,
            'physical_fields_extractor': True, 'abstract_fourth_and_fifth_literals': True},
            'exact continuation scope without a P196 or physical-cap claim')
        for relative, expected in self.p['prepared_files'].items():
            require(file_sha(self.packet_file(relative)) == expected,
                    'unchanged prepared file: ' + relative)
        self.sources, earlier, endpoint_count = {}, set(), 0
        for row in self.p['modules']:
            module = row['module']
            data = self.packet_file(row['source_file']).read_bytes()
            require(len(data) == row['source_bytes'] and digest(data) == row['source_sha256'],
                    'frozen target source: ' + module)
            source = data.decode()
            clean = strip_lean(source)
            require(not list(banned_matches(clean)) and not list(meta_matches(clean)) and
                    not re.search(r'\bsorryAx\b', clean), 'no unchecked executable proof code')
            require(imports(source) == row['imports'], 'exact target imports')
            require(all(name in earlier for name in imports(source) if name in MODULES),
                    'new-module dependencies precede their consumers')
            require(row['namespace'] == module.removeprefix('P196.') and
                    row['endpoints'] == ENDPOINTS[module], 'exact namespaces and endpoint lists')
            require(re.findall(r'^#print axioms (\S+)$', clean, re.M) ==
                    [name.removeprefix(row['namespace'] + '.') for name in ENDPOINTS[module]],
                    'source prints every exact frozen endpoint')
            audit = 'import ' + module + '\n' + ''.join('#print axioms ' + name + '\n'
                                                        for name in ENDPOINTS[module])
            require(self.packet_file(row['audit_file']).read_text() == audit,
                    'independent import-only endpoint audit')
            self.sources[module] = source
            earlier.add(module)
            endpoint_count += len(ENDPOINTS[module])
        require(endpoint_count == self.p['endpoint_count'] == 8, 'exactly eight new endpoint audits')
        dependencies = self.p['dependencies']
        require(len(dependencies) == self.p['dependency_count'] == 128 and
                len({row['module'] for row in dependencies}) == 128,
                '128 unique previously accepted project dependencies')
        self.dependencies = {row['module']: row for row in dependencies}
        expected = {}
        for row in dependencies:
            for ext in ['lean', 'olean']:
                entry = row[ext]
                prefix = 'sources/' if ext == 'lean' else 'objects/'
                require(entry['member'] == prefix + row['module'].replace('.', '/') + '.' + ext,
                        'exact module-relative dependency file')
                require(entry['member'] not in expected, 'unique dependency archive member')
                expected[entry['member']] = entry
        archive = self.p['accepted_archive']
        ap = self.packet_file(archive['file'])
        require(ap.stat().st_size == archive['bytes'] and file_sha(ap) == archive['sha256'],
                'exact accepted-dependency archive')
        require(archive['bytes'] <= 20000000 and archive['member_count'] == 256,
                'bounded packet archive with exactly 256 regular files')
        seen, source_map, total = set(), {}, 0
        with tarfile.open(ap, 'r:gz') as tf:
            for member in tf:
                require(member.isfile() and not member.issym() and not member.islnk(),
                        'only regular files in dependency archive')
                require(member.name in expected and member.name not in seen,
                        'no extra, missing, or duplicate archive members')
                entry = expected[member.name]
                require(member.size == entry['bytes'], 'exact archived byte size')
                data = tf.extractfile(member).read()
                require(digest(data) == entry['sha256'], 'exact archived byte hash')
                if member.name.startswith('sources/'):
                    module = member.name[len('sources/'):].removesuffix('.lean').replace('/', '.')
                    source_map[module] = data.decode()
                seen.add(member.name)
                total += len(data)
        require(seen == set(expected) and total == archive['uncompressed_file_bytes'],
                'complete exact dependency payload')
        self.archive_members = expected
        for module, text in source_map.items():
            require(project_imports(text) == [x for x in self.dependencies[module]['imports']
                                             if x.startswith('P196.')],
                    'unchanged project import graph: ' + module)
        self.validate_original_provenance()
        self.validate_prior_target_prefix()
        self.validate_failed_continuation()
        self.validate_fourth_acceptance()
        reached, reached_new, reached_reused, remaining = set(), set(), set(), list(MODULES)
        while remaining:
            module = remaining.pop()
            if module in self.sources:
                if module in reached_new:
                    continue
                reached_new.add(module)
                remaining.extend(project_imports(self.sources[module]))
                continue
            if module in self.reused_sources:
                if module in reached_reused:
                    continue
                reached_reused.add(module)
                remaining.extend(project_imports(self.reused_sources[module]))
                continue
            if module in reached:
                continue
            require(module in self.dependencies, 'closed exact project dependency graph')
            reached.add(module)
            remaining.extend(project_imports(source_map[module]))
        require(reached == set(self.dependencies) and reached_new == set(MODULES) and
                reached_reused == {FOURTH_MODULE},
                'exactly two new targets, the accepted Fourth, and 128 original dependencies')
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        frozen = self.output / 'frozen_packet'
        for relative in self.p['prepared_files']:
            if relative == archive['file'] or relative.startswith('accepted_dependency_parts/'):
                continue
            out = frozen / relative
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.packet_file(relative), out)
        self.report.update(preparation_hold=self.p['preparation_hold'],
                           verified_dependency_pairs=128, dependency_payload_bytes=total,
                           source_preflight_passed=True, requested_endpoint_count=8,
                           accepted_context_pairs=131, reused_target_pairs=3)
        self.save()

    def validate_original_provenance(self):
        original = json.loads(self.packet_file('evidence/original_source_pins.json').read_text())
        receipt = json.loads(self.packet_file('evidence/coherent_target_receipt.json').read_text())
        require(receipt['module'] == DEPENDENCY_ROOT and receipt['status'] == 'passed' and
                receipt['stage'] == 'complete' and receipt['strict_object_and_replayed_object_identical'],
                'original CoherentFourthStream accepted same-object receipt')
        require(all(receipt[stage]['exit_code'] == 0 and receipt[stage]['status'] == 'passed'
                    for stage in ['build', 'replay', 'endpoint_audit']),
                'all original target verification stages passed')
        require(all(set(xs) <= set(ALLOWED_AXIOMS) for xs in receipt['axioms'].values()),
                'original target allowed axioms')
        for module, row in self.dependencies.items():
            pin = original['targets'][module] if module == DEPENDENCY_ROOT else original['modules'][module]
            expected_object = receipt['object_sha256'] if module == DEPENDENCY_ROOT else pin['object_sha256']
            require(row['lean']['sha256'] == pin['source_sha256'] and
                    row['olean']['sha256'] == expected_object,
                    'exact original accepted source/object identity: ' + module)
        require(self.dependencies[DEPENDENCY_ROOT]['lean']['sha256'] == receipt['source_sha256'],
                'accepted target source and dependency root coincide')
        lineage = json.loads(self.packet_file('evidence/original_author_pair_recovery.json').read_text())
        self.report['dependency_reuse'] = {
            'basis': 'Original accepted CoherentFourthStream context, exact source/object pins',
            'dependency_pairs': 128, 'original_target_receipt_sha256': digest(
                self.packet_file('evidence/coherent_target_receipt.json').read_bytes()),
            'original_source_pins_sha256': digest(
                self.packet_file('evidence/original_source_pins.json').read_bytes()),
            'historical_raw_receipt_archival_gaps_preserved': lineage.get('raw_receipt_archival_gaps'),
            'original_receipts_rewritten': False, 'new_dependency_acceptance_claimed': False,
            'compilations': 0, 'official_replays': 0}

    def validate_prior_target_prefix(self):
        spec = self.p['prior_attempt']
        require(spec['run_id'] == PRIOR_RUN and spec['artifact_id'] == PRIOR_ARTIFACT and
                spec['source_commit'] == PRIOR_COMMIT and spec['run_attempt'] == 1 and
                spec['zip_sha256'] == PRIOR_ZIP_SHA256 and spec['zip_bytes'] == 669447,
                'only the exact actually observed failed first attempt may be reused')
        archive = self.packet_file(spec['zip_file'])
        require(archive.stat().st_size == spec['zip_bytes'] and file_sha(archive) == PRIOR_ZIP_SHA256,
                'exact complete first-run evidence ZIP')
        self.prior_prefix_payload = {}
        reused = []
        with self.open_zip(archive) as z:
            require(len(z.namelist()) == 44, 'complete original 44-member evidence artifact')
            receipt_bytes, pins_bytes = z.read('receipt.json'), z.read('pins.json')
            require(digest(receipt_bytes) == spec['receipt_sha256'] and
                    digest(pins_bytes) == spec['pins_sha256'], 'original receipt and attempted pins')
            prior, prior_pins = json.loads(receipt_bytes), json.loads(pins_bytes)
            require(prior['status'] == 'FAILED' and int(prior['workflow_run']) == PRIOR_RUN and
                    int(prior['workflow_attempt']) == 1 and prior['workflow_commit'] == PRIOR_COMMIT,
                    'original overall failure is preserved as a failure')
            require(prior['pins_sha256'] == spec['pins_sha256'] and
                    prior['runner_sha256'] == spec['runner_sha256'] and
                    digest(z.read('frozen_packet/runner.py')) == spec['runner_sha256'],
                    'actual attempted runner and source pins')
            require(prior_pins['dependencies'] == self.p['dependencies'] and
                    prior_pins['runtime'] == self.p['runtime'] and
                    prior_pins['resource_limits'] == LIMITS,
                    'same 128 original inputs, official runtime, and limits')
            require(prior['runtime_reuse']['checker_sha256'] == self.p['runtime']['checker_sha256'] and
                    prior['runtime_reuse']['compiler_sha256'] == self.p['runtime']['compiler_sha256'],
                    'original accepted targets used the exact official compiler and checker')
            require(prior['completed_modules'] == REUSED_MODULES and
                    [r['module'] for r in prior['modules']] == REUSED_MODULES + [FOURTH_MODULE] and
                    prior['target_compilations'] == 3 and prior['target_replays'] == 2 and
                    prior['imported_audits'] == 2 and prior['native_processes_started'] == 8,
                    'exact accepted prefix and first failure; later targets never started')
            failed = prior['modules'][2]
            require(failed['verified'] is False and failed['status'] == 'FAILED' and
                    failed['stage'] == 'strict_compile' and
                    failed['stages']['strict_compile']['exit_code'] == 1 and
                    failed['stages']['official_same_object_replay']['process_started'] is False and
                    failed['stages']['imported_endpoint_audit']['process_started'] is False,
                    'failed fourth literal receives no acceptance credit')
            require(self.p['accepted_fourth_attempt']['historical_modules'][0]['source_sha256'] !=
                    failed['source_sha256'], 'accepted fourth source differs from the first failed source')
            prior_rows = {r['module']: r for r in prior_pins['modules']}
            steps = {r['label']: r for r in prior['steps']}
            require(len(steps) == len(prior['steps']), 'unique actual prior native stages')
            earlier = set()
            for module, record in zip(REUSED_MODULES, prior['modules'][:2]):
                short, row = module.split('.')[-1], prior_rows[module]
                require(json.loads(z.read('module_receipts/' + short + '.json')) == record,
                        'separate and master acceptance receipts agree')
                require(record['verified'] and record['same_object'] and record['source_unchanged'] and
                        record['dependency_bytes_unchanged'] and record['stage'] == 'complete' and
                        record['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED',
                        'only actual fully completed targets may be reused')
                require(record['expected_endpoints'] == row['endpoints'] == REUSED_ENDPOINTS[module] and
                        set(record['imported_axioms']) == set(REUSED_ENDPOINTS[module]) and
                        all(set(a) <= set(ALLOWED_AXIOMS) for a in record['imported_axioms'].values()),
                        'all exact original 12 endpoints have acceptable imported audits')
                expected_audit = 'import ' + module + '\n' + ''.join(
                    '#print axioms ' + name + '\n' for name in REUSED_ENDPOINTS[module])
                require(z.read('frozen_packet/' + row['audit_file']).decode() == expected_audit,
                        'original separate audit imported and printed the exact accepted endpoints')
                source_member = 'target_sources/' + module.replace('.', '/') + '.lean'
                object_member = 'target_objects/' + module.replace('.', '/') + '.olean'
                source, obj = z.read(source_member), z.read(object_member)
                source_hash, object_hash = digest(source), digest(obj)
                require(source_hash == row['source_sha256'] == record['source_sha256'] and
                        source == z.read('frozen_packet/' + row['source_file']) and
                        len(source) == row['source_bytes'] == record['source_at_exit']['bytes'] and
                        record['source_at_exit']['artifact'] == source_member and
                        record['source_at_exit']['sha256'] == source_hash,
                        'actual reused source bytes and original source pins agree')
                require(object_hash == record['object_sha256_before_replay'] ==
                        record['object_sha256_after_replay'] == record['object_sha256_after_audit'] ==
                        record['object_at_exit']['sha256'] and
                        len(obj) == record['object_bytes'] == record['object_at_exit']['bytes'] and
                        record['object_at_exit']['artifact'] == object_member,
                        'actual reused object is the identical compiled/replayed/audited object')
                require(imports(source.decode()) == row['imports'] and
                        set(project_imports(source.decode())) <= earlier,
                        'accepted generic prefix has its own closed original import graph')
                earlier.add(module)
                self.validate_prior_stages(z, record, steps)
                for kind, data in [('sources', source), ('objects', obj)]:
                    extension = '.lean' if kind == 'sources' else '.olean'
                    member = kind + '/' + module.replace('.', '/') + extension
                    require(member not in self.archive_members, 'accepted prefix never shadows old inputs')
                    self.archive_members[member] = {'member': member, 'bytes': len(data), 'sha256': digest(data)}
                    self.prior_prefix_payload[member] = data
                reused.append({'module': module, 'source_sha256': source_hash,
                               'object_sha256': object_hash, 'object_bytes': len(obj),
                               'endpoint_count': len(REUSED_ENDPOINTS[module]),
                               'original_module_receipt_sha256': digest(z.read('module_receipts/' + short + '.json'))})
        self.report.update(reused_modules=REUSED_MODULES, reused_endpoint_count=12,
                           reused_target_prefix={'run_id': PRIOR_RUN, 'artifact_id': PRIOR_ARTIFACT,
                               'zip_sha256': PRIOR_ZIP_SHA256, 'overall_prior_status': 'FAILED',
                               'accepted_pairs': reused, 'compilations': 0, 'replays': 0, 'new_audits': 0})

    def validate_prior_stages(self, z, record, steps):
        for stage_name in ['strict_compile', 'official_same_object_replay', 'imported_endpoint_audit']:
            stage = record['stages'][stage_name]
            step = steps[stage['native_label']]
            require(stage['status'] == stage['native_status'] == step['status'] == 'PASSED' and
                    stage['process_started'] and stage['exit_code'] == step['exit_code'] == 0 and
                    not stage['wall_timeout'] and not step['wall_timeout'] and step['child_reaped'] and
                    not step['control_errors'] and not step['cleanup_errors'],
                    'original native stage actually completed successfully')
            log = z.read('logs/' + stage['native_label'] + '.log')
            require(digest(log) == stage['log_sha256'] == step['log_sha256'], 'actual prior native log identity')
            if stage_name != 'official_same_object_replay':
                require(parse_axioms(log.decode()) == record['imported_axioms'],
                        'original compile and imported audits independently agree')
            else:
                require(step['command'][-1] == record['module'], 'official replay named the exact accepted module')

    def validate_failed_continuation(self):
        spec = self.p['failed_continuation']
        require(spec['run_id'] == FAILED_CONTINUATION_RUN and
                spec['artifact_id'] == FAILED_CONTINUATION_ARTIFACT and
                spec['source_commit'] == FAILED_CONTINUATION_COMMIT and spec['run_attempt'] == 1 and
                spec['zip_sha256'] == FAILED_CONTINUATION_ZIP_SHA256 and spec['zip_bytes'] == 1168242,
                'only the exact second observed failure may authorize this retry')
        archive = self.packet_file(spec['zip_file'])
        require(archive.stat().st_size == spec['zip_bytes'] and
                file_sha(archive) == FAILED_CONTINUATION_ZIP_SHA256,
                'exact complete failed-continuation evidence ZIP')
        with self.open_zip(archive) as z:
            require(len(z.namelist()) == 31 and not any(
                name.startswith(('target_objects/', 'unaccepted_final_objects/')) for name in z.namelist()),
                'original second attempt preserved no emitted target object')
            receipt_bytes, pins_bytes = z.read('receipt.json'), z.read('pins.json')
            require(digest(receipt_bytes) == spec['receipt_sha256'] and
                    digest(pins_bytes) == spec['pins_sha256'], 'exact second failure receipt and pins')
            receipt, previous = json.loads(receipt_bytes), json.loads(pins_bytes)
            require(receipt['status'] == 'FAILED' and
                    int(receipt['workflow_run']) == FAILED_CONTINUATION_RUN and
                    int(receipt['workflow_attempt']) == 1 and
                    receipt['workflow_commit'] == FAILED_CONTINUATION_COMMIT and
                    receipt['pins_sha256'] == spec['pins_sha256'] and
                    receipt['runner_sha256'] == spec['runner_sha256'] ==
                    digest(z.read('frozen_packet/runner.py')),
                    'actual second attempted runner, revision, and failure status')
            require(receipt['completed_modules'] == [] and receipt['target_modules'] == [FOURTH_MODULE] + MODULES and
                    len(receipt['modules']) == 1 and receipt['target_compilations'] == 1 and
                    receipt['target_replays'] == receipt['imported_audits'] == 0 and
                    receipt['native_processes_started'] == 2,
                    'second attempt accepted zero new targets; both fifth modules remained unstarted')
            require(receipt['reused_modules'] == REUSED_MODULES and
                    receipt['reused_target_prefix'] == self.report['reused_target_prefix'] and
                    previous['prior_attempt'] == self.p['prior_attempt'],
                    'original first-run ZIP remains the only accepted-prefix source')
            require(previous['dependencies'] == self.p['dependencies'] and
                    previous['runtime'] == self.p['runtime'] and previous['resource_limits'] == LIMITS and
                    previous['modules'][1:] == self.p['accepted_fourth_attempt']['historical_modules'][1:],
                    'second and third attempts used the same old inputs and then-unstarted fifth sources')
            failed = receipt['modules'][0]
            require(failed['module'] == FOURTH_MODULE and failed['status'] == 'FAILED' and
                    failed['verified'] is False and failed['stage'] == 'strict_compile' and
                    failed['object_present_at_exit'] is False and
                    json.loads(z.read('module_receipts/ReturnedTwelveCoherentFourth.json')) == failed,
                    'master and module receipts agree that the repaired fourth was not accepted')
            require(all(failed['stages'][stage]['process_started'] is False
                        for stage in ['official_same_object_replay', 'imported_endpoint_audit']),
                    'no successful new replay or imported audit is repeated')
            source_member = 'target_sources/' + FOURTH_MODULE.replace('.', '/') + '.lean'
            source = z.read(source_member)
            require(digest(source) == failed['source_sha256'] == previous['modules'][0]['source_sha256'] and
                    source == z.read('frozen_packet/' + previous['modules'][0]['source_file']) and
                    digest(source) != self.p['accepted_fourth_attempt']['historical_modules'][0]['source_sha256'],
                    'accepted fourth source differs from the exact second failed source')
            require(len(receipt['steps']) == 2, 'one runtime identity and one actual compile only')
            stage = failed['stages']['strict_compile']
            step = receipt['steps'][1]
            log = z.read('logs/' + stage['native_label'] + '.log')
            require(step['label'] == stage['native_label'] and
                    step['status'] == stage['native_status'] == 'FAILED' and
                    step['exit_code'] == stage['exit_code'] == 1 and stage['process_started'] and
                    step['child_reaped'] and not step['wall_timeout'] and
                    not step['control_errors'] and not step['cleanup_errors'] and
                    digest(log) == stage['log_sha256'] == step['log_sha256'] == spec['compile_log_sha256'],
                    'actual Lean error log and failed native exit are preserved exactly')
        self.report['additional_failed_attempt'] = {
            'run_id': FAILED_CONTINUATION_RUN, 'artifact_id': FAILED_CONTINUATION_ARTIFACT,
            'source_commit': FAILED_CONTINUATION_COMMIT, 'zip_sha256': FAILED_CONTINUATION_ZIP_SHA256,
            'status': 'FAILED', 'new_accepted_targets': 0, 'target_compilations': 1,
            'target_replays': 0, 'imported_audits': 0, 'accepted_prefix_source_run': PRIOR_RUN}

    def validate_fourth_acceptance(self):
        spec = self.p['accepted_fourth_attempt']
        require(spec['run_id'] == FOURTH_ACCEPTANCE_RUN and
                spec['artifact_id'] == FOURTH_ACCEPTANCE_ARTIFACT and
                spec['source_commit'] == FOURTH_ACCEPTANCE_COMMIT and spec['run_attempt'] == 1 and
                spec['zip_sha256'] == FOURTH_ACCEPTANCE_ZIP_SHA256 and spec['zip_bytes'] == 2572920,
                'only the exact third observed run supplies the accepted Fourth object')
        archive = self.packet_file(spec['zip_file'])
        require(archive.stat().st_size == spec['zip_bytes'] and
                file_sha(archive) == FOURTH_ACCEPTANCE_ZIP_SHA256,
                'exact complete third-run evidence ZIP')
        with self.open_zip(archive) as z:
            require(len(z.namelist()) == 39, 'complete original 39-member third artifact')
            receipt_bytes, pins_bytes = z.read('receipt.json'), z.read('pins.json')
            require(digest(receipt_bytes) == spec['receipt_sha256'] and
                    digest(pins_bytes) == spec['pins_sha256'], 'exact third receipt and attempted pins')
            receipt, previous = json.loads(receipt_bytes), json.loads(pins_bytes)
            require(receipt['status'] == 'FAILED' and
                    int(receipt['workflow_run']) == FOURTH_ACCEPTANCE_RUN and
                    int(receipt['workflow_attempt']) == 1 and
                    receipt['workflow_commit'] == FOURTH_ACCEPTANCE_COMMIT and
                    receipt['pins_sha256'] == spec['pins_sha256'] and
                    receipt['runner_sha256'] == spec['runner_sha256'] ==
                    digest(z.read('frozen_packet/runner.py')),
                    'actual third attempted runner, revision, and overall failure')
            require(receipt['target_modules'] == [FOURTH_MODULE] + MODULES and
                    receipt['completed_modules'] == [FOURTH_MODULE] and
                    [r['module'] for r in receipt['modules']] == [FOURTH_MODULE, MODULES[0]] and
                    receipt['target_compilations'] == 2 and receipt['target_replays'] == 1 and
                    receipt['imported_audits'] == 1 and receipt['native_processes_started'] == 5,
                    'only Fourth completed; FifthStream failed; ReturnedFifth remained unstarted')
            require(receipt['reused_modules'] == REUSED_MODULES and
                    receipt['reused_target_prefix'] == self.report['reused_target_prefix'] and
                    receipt['additional_failed_attempt'] == self.report['additional_failed_attempt'] and
                    previous['prior_attempt'] == self.p['prior_attempt'] and
                    previous['failed_continuation'] == self.p['failed_continuation'],
                    'third run retained exactly the original two accepted pairs and zero-acceptance failure')
            require(previous['dependencies'] == self.p['dependencies'] and
                    previous['runtime'] == self.p['runtime'] and previous['resource_limits'] == LIMITS and
                    previous['modules'] == spec['historical_modules'] and
                    previous['modules'][2] == self.p['modules'][1],
                    'same old inputs and limits; unstarted ReturnedFifth source remains identical')
            require(receipt['runtime_reuse']['checker_sha256'] == self.p['runtime']['checker_sha256'] and
                    receipt['runtime_reuse']['compiler_sha256'] == self.p['runtime']['compiler_sha256'],
                    'accepted Fourth used the exact official compiler and checker')
            require(digest(z.read('frozen_packet/' + self.p['prior_attempt']['zip_file'])) == PRIOR_ZIP_SHA256 and
                    digest(z.read('frozen_packet/' + self.p['failed_continuation']['zip_file'])) ==
                    FAILED_CONTINUATION_ZIP_SHA256, 'historical bundled evidence is unchanged')
            record, failed = receipt['modules']
            row = previous['modules'][0]
            module_receipt = z.read('module_receipts/ReturnedTwelveCoherentFourth.json')
            require(row['module'] == FOURTH_MODULE and json.loads(module_receipt) == record and
                    digest(module_receipt) == spec['module_receipt_sha256'] and
                    record['verified'] and record['same_object'] and record['source_unchanged'] and
                    record['dependency_bytes_unchanged'] and record['stage'] == 'complete' and
                    record['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED',
                    'master and separate receipts prove actual full Fourth completion')
            require(record['expected_endpoints'] == row['endpoints'] == FOURTH_ENDPOINTS and
                    set(record['imported_axioms']) == set(FOURTH_ENDPOINTS) and
                    all(set(a) <= set(ALLOWED_AXIOMS) for a in record['imported_axioms'].values()),
                    'all eight exact Fourth endpoints have approved imported axioms')
            audit = 'import ' + FOURTH_MODULE + '\n' + ''.join(
                '#print axioms ' + name + '\n' for name in FOURTH_ENDPOINTS)
            require(z.read('frozen_packet/' + row['audit_file']).decode() == audit,
                    'actual separate Fourth audit printed all eight imported endpoints')
            source_member = 'target_sources/' + FOURTH_MODULE.replace('.', '/') + '.lean'
            object_member = 'target_objects/' + FOURTH_MODULE.replace('.', '/') + '.olean'
            source, obj = z.read(source_member), z.read(object_member)
            source_hash, object_hash = digest(source), digest(obj)
            require(source_hash == spec['source_sha256'] == row['source_sha256'] ==
                    record['source_sha256'] == record['source_at_exit']['sha256'] and
                    source == z.read('frozen_packet/' + row['source_file']) and
                    len(source) == spec['source_bytes'] == row['source_bytes'] ==
                    record['source_at_exit']['bytes'] and record['source_at_exit']['artifact'] == source_member,
                    'actual accepted Fourth source bytes match every original pin and receipt')
            require(object_hash == spec['object_sha256'] == record['object_sha256_before_replay'] ==
                    record['object_sha256_after_replay'] == record['object_sha256_after_audit'] ==
                    record['object_at_exit']['sha256'] and
                    len(obj) == spec['object_bytes'] == record['object_bytes'] == record['object_at_exit']['bytes'] and
                    record['object_at_exit']['artifact'] == object_member and
                    [name for name in z.namelist() if name.startswith('target_objects/')] == [object_member],
                    'the sole emitted target is the identical compiled, replayed and audited Fourth object')
            require(imports(source.decode()) == row['imports'] == [DEPENDENCY_ROOT],
                    'accepted Fourth imports the unchanged original CoherentFourthStream closure')
            steps = {step['label']: step for step in receipt['steps']}
            require(len(steps) == len(receipt['steps']) == 5, 'five unique actual native stages')
            self.validate_prior_stages(z, record, steps)
            require(failed['module'] == MODULES[0] and failed['status'] == 'FAILED' and
                    failed['verified'] is False and failed['stage'] == 'strict_compile' and
                    failed['object_present_at_exit'] is False and
                    json.loads(z.read('module_receipts/CoherentFifthStream.json')) == failed and
                    all(failed['stages'][stage]['process_started'] is False
                        for stage in ['official_same_object_replay', 'imported_endpoint_audit']),
                    'failed FifthStream received no object, replay, audit or acceptance')
            failed_source = z.read('target_sources/' + MODULES[0].replace('.', '/') + '.lean')
            require(digest(failed_source) == failed['source_sha256'] ==
                    previous['modules'][1]['source_sha256'] and
                    failed_source == z.read('frozen_packet/' + previous['modules'][1]['source_file']),
                    'exact actually failed FifthStream source retained')
            old_text = failed_source.decode()
            require(old_text.count('(by simpa only [idx])') == 2 and
                    old_text.replace('(by simpa only [idx])', '(by simp only [idx])') ==
                    self.sources[MODULES[0]], 'only the two diagnosed lint tactics were repaired')
            stage = failed['stages']['strict_compile']
            step = steps[stage['native_label']]
            log = z.read('logs/' + stage['native_label'] + '.log')
            require(step['status'] == stage['native_status'] == 'FAILED' and
                    step['exit_code'] == stage['exit_code'] == 1 and stage['process_started'] and
                    step['child_reaped'] and not step['wall_timeout'] and
                    not step['control_errors'] and not step['cleanup_errors'] and
                    digest(log) == stage['log_sha256'] == step['log_sha256'] == spec['compile_log_sha256'],
                    'actual fifth lint failure and unsuccessful exit remain preserved')
            for kind, data in [('sources', source), ('objects', obj)]:
                extension = '.lean' if kind == 'sources' else '.olean'
                member = kind + '/' + FOURTH_MODULE.replace('.', '/') + extension
                require(member not in self.archive_members, 'accepted Fourth never shadows earlier inputs')
                self.archive_members[member] = {'member': member, 'bytes': len(data), 'sha256': digest(data)}
                self.prior_prefix_payload[member] = data
            self.reused_sources = {FOURTH_MODULE: source.decode()}
        self.report.update(reused_modules=REUSED_MODULES + [FOURTH_MODULE], reused_endpoint_count=20,
                           reused_fourth_target={
                               'run_id': FOURTH_ACCEPTANCE_RUN, 'artifact_id': FOURTH_ACCEPTANCE_ARTIFACT,
                               'source_commit': FOURTH_ACCEPTANCE_COMMIT,
                               'zip_sha256': FOURTH_ACCEPTANCE_ZIP_SHA256, 'overall_prior_status': 'FAILED',
                               'module': FOURTH_MODULE, 'source_sha256': source_hash,
                               'object_sha256': object_hash, 'object_bytes': len(obj), 'endpoint_count': 8,
                               'original_module_receipt_sha256': digest(module_receipt),
                               'compilations': 0, 'replays': 0, 'new_audits': 0})

    def release_and_dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Await the recorded exact two-target continuation release and publication')
        require(self.p['release_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'),
                'concrete recorded coordination release reference')
        require(os.environ.get('GITHUB_ACTIONS') == 'true', 'native work only in the isolated hosted job')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'no automatic repeated run attempts')
        spec = self.p['prior_attempt']
        require(spec['review_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'),
                'actual partial-result review must be recorded before continuation')
        failed_spec = self.p['failed_continuation']
        require(failed_spec['review_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'),
                'actual zero-acceptance second failure review must be recorded')
        fourth_spec = self.p['accepted_fourth_attempt']
        require(fourth_spec['review_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'),
                'actual Fourth acceptance and third failure review must be recorded')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        prior = [run for run in runs['workflow_runs'] if run['id'] != current]
        if len(prior) != 3 or {run['id'] for run in prior} != {
                PRIOR_RUN, FAILED_CONTINUATION_RUN, FOURTH_ACCEPTANCE_RUN} or runs.get('total_count', 0) > 100:
            self.report['prior_workflow_runs'] = [
                {'id': run['id'], 'status': run['status'], 'conclusion': run['conclusion']}
                for run in prior]
            self.save()
            raise Hold('Only reviewed runs 51655714232, 51658421123 and 51661153538 are allowed; any other or missing attempt needs review')
        run = self.api('/actions/runs/' + str(PRIOR_RUN))
        require(run['id'] == PRIOR_RUN and run['status'] == 'completed' and run['conclusion'] == 'failure' and
                run['run_attempt'] == 1 and run['head_sha'] == PRIOR_COMMIT,
                'the original accepted-prefix attempt is the exact terminal failed run')
        artifact = self.api('/actions/artifacts/' + str(PRIOR_ARTIFACT))
        require(artifact['id'] == PRIOR_ARTIFACT and artifact['size_in_bytes'] == spec['zip_bytes'] and
                artifact['digest'] == 'sha256:' + PRIOR_ZIP_SHA256 and
                artifact['workflow_run']['id'] == PRIOR_RUN and
                artifact['workflow_run']['head_sha'] == PRIOR_COMMIT,
                'GitHub binds bundled acceptance evidence to the exact reviewed failed run')
        failed_run = self.api('/actions/runs/' + str(FAILED_CONTINUATION_RUN))
        require(failed_run['id'] == FAILED_CONTINUATION_RUN and failed_run['status'] == 'completed' and
                failed_run['conclusion'] == 'failure' and failed_run['run_attempt'] == 1 and
                failed_run['head_sha'] == FAILED_CONTINUATION_COMMIT,
                'second allowed attempt is the exact terminal zero-acceptance failure')
        failed_artifact = self.api('/actions/artifacts/' + str(FAILED_CONTINUATION_ARTIFACT))
        require(failed_artifact['id'] == FAILED_CONTINUATION_ARTIFACT and
                failed_artifact['size_in_bytes'] == failed_spec['zip_bytes'] and
                failed_artifact['digest'] == 'sha256:' + FAILED_CONTINUATION_ZIP_SHA256 and
                failed_artifact['workflow_run']['id'] == FAILED_CONTINUATION_RUN and
                failed_artifact['workflow_run']['head_sha'] == FAILED_CONTINUATION_COMMIT,
                'GitHub binds the additional failure evidence to its exact reviewed attempt')
        fourth_run = self.api('/actions/runs/' + str(FOURTH_ACCEPTANCE_RUN))
        require(fourth_run['id'] == FOURTH_ACCEPTANCE_RUN and fourth_run['status'] == 'completed' and
                fourth_run['conclusion'] == 'failure' and fourth_run['run_attempt'] == 1 and
                fourth_run['head_sha'] == FOURTH_ACCEPTANCE_COMMIT,
                'third allowed run is the exact failure after Fourth acceptance')
        fourth_artifact = self.api('/actions/artifacts/' + str(FOURTH_ACCEPTANCE_ARTIFACT))
        require(fourth_artifact['id'] == FOURTH_ACCEPTANCE_ARTIFACT and
                fourth_artifact['size_in_bytes'] == fourth_spec['zip_bytes'] and
                fourth_artifact['digest'] == 'sha256:' + FOURTH_ACCEPTANCE_ZIP_SHA256 and
                fourth_artifact['workflow_run']['id'] == FOURTH_ACCEPTANCE_RUN and
                fourth_artifact['workflow_run']['head_sha'] == FOURTH_ACCEPTANCE_COMMIT,
                'GitHub binds the newly reused Fourth evidence to its exact third attempt')
        self.report['prior_run_allowance'] = {
            'reviewed_failed_runs': [
                {'run_id': PRIOR_RUN, 'artifact_id': PRIOR_ARTIFACT, 'source_commit': PRIOR_COMMIT,
                 'zip_sha256': PRIOR_ZIP_SHA256, 'review_reference': spec['review_reference']},
                {'run_id': FAILED_CONTINUATION_RUN, 'artifact_id': FAILED_CONTINUATION_ARTIFACT,
                 'source_commit': FAILED_CONTINUATION_COMMIT, 'zip_sha256': FAILED_CONTINUATION_ZIP_SHA256,
                 'review_reference': failed_spec['review_reference'], 'new_accepted_targets': 0},
                {'run_id': FOURTH_ACCEPTANCE_RUN, 'artifact_id': FOURTH_ACCEPTANCE_ARTIFACT,
                 'source_commit': FOURTH_ACCEPTANCE_COMMIT, 'zip_sha256': FOURTH_ACCEPTANCE_ZIP_SHA256,
                 'review_reference': fourth_spec['review_reference'], 'new_accepted_targets': 1}],
            'accepted_prefix_source_runs': [PRIOR_RUN, FOURTH_ACCEPTANCE_RUN],
            'other_prior_runs_allowed': False}
        self.save()

    def restore_dependencies(self):
        self.dependency_root = self.work / 'accepted_dependencies'
        self.dependency_root.mkdir()
        with tarfile.open(self.packet_file(self.p['accepted_archive']['file']), 'r:gz') as tf:
            for member in tf:
                require(member.name in self.archive_members and member.isfile(), 'pinned regular member')
                target = self.dependency_root / member.name
                target.parent.mkdir(parents=True, exist_ok=True)
                require(not target.exists(), 'never overwrite accepted dependency material')
                target.write_bytes(tf.extractfile(member).read())
        for member, data in self.prior_prefix_payload.items():
            target = self.dependency_root / member
            target.parent.mkdir(parents=True, exist_ok=True)
            require(not target.exists(), 'accepted prefix never overwrites old dependencies')
            target.write_bytes(data)
        self.object_root = self.dependency_root / 'objects'
        self.check_dependency_bytes()

    def check_dependency_bytes(self):
        for name, row in self.archive_members.items():
            path = self.dependency_root / name
            require(path.is_file() and not path.is_symlink() and path.stat().st_size == row['bytes']
                    and file_sha(path) == row['sha256'], 'unchanged dependency bytes: ' + name)

    def run_native(self, label, command, cwd, env, counter=None):
        require(os.environ.get('GITHUB_ACTIONS') == 'true' and not self.p['preparation_hold'],
                'native command requires released hosted gate')
        require(time.monotonic() - self.started_monotonic + LIMITS['wall_seconds'] + 120
                <= GATE_WALL_BUDGET_SECONDS,
                'graceful total gate budget exhausted before next native stage')
        inherited_signal_mask = None
        def limits():
            os.setsid()
            resource.setrlimit(resource.RLIMIT_AS, (LIMITS['address_space_bytes'],) * 2)
            resource.setrlimit(resource.RLIMIT_CPU, (LIMITS['cpu_seconds'],) * 2)
            if hasattr(os, 'sched_setaffinity'):
                os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
            # The parent masks termination only while constructing/registering
            # Popen. The child must not carry that temporary mask into Lean.
            for signum in NATIVE_STOP_SIGNALS:
                signal.signal(signum, signal.SIG_DFL)
            signal.pthread_sigmask(signal.SIG_SETMASK, inherited_signal_mask)
        log = self.output / 'logs' / (label + '.log')
        log.parent.mkdir(exist_ok=True)
        require(not log.exists(), 'never overwrite verification logs')
        step = {'label': label, 'command': command, 'cwd': str(cwd), 'limits': LIMITS,
                'status': 'STARTING', 'requested_at_utc': utc_now(),
                'environment': {k: env[k] for k in ['LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_NUM_THREADS',
                                                   'KERNEL_REPLAY_JOBS', 'KERNEL_REPLAY_BATCH_SIZE']}}
        self.report['steps'].append(step)
        self.report.update(status='RUNNING', phase=label)
        self.save()
        started = saved_at = time.monotonic()
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        timeout, peak = False, 0
        proc, code = None, None
        control_errors, cleanup_errors = [], []
        cleanup = {'process_group_cleanup_attempted': False, 'process_group_sigkill_sent': False,
                   'child_wait_attempted': False, 'child_reaped': False}

        def describe(exc):
            return type(exc).__name__ + ': ' + str(exc)

        try:
            with log.open('w') as output:
                try:
                    # Block both signals until the returned Popen object and PID
                    # are registered, so an assignment interruption cannot orphan
                    # a child. A pending signal then enters the existing cleanup.
                    inherited_signal_mask = signal.pthread_sigmask(signal.SIG_BLOCK, NATIVE_STOP_SIGNALS)
                    try:
                        proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                                                stderr=subprocess.STDOUT, preexec_fn=limits)
                        step.update(status='RUNNING', pid=proc.pid, started_at_utc=utc_now(),
                                    parent_signal_mask_before_popen=sorted(int(s) for s in inherited_signal_mask))
                        self.report['native_processes_started'] += 1
                        if counter:
                            self.report[counter] += 1
                    finally:
                        signal.pthread_sigmask(signal.SIG_SETMASK, inherited_signal_mask)
                    self.save()
                    while proc.poll() is None:
                        try:
                            state = Path('/proc/' + str(proc.pid) + '/status').read_text()
                            match = re.search(r'^VmRSS:\s+(\d+)\s+kB$', state, re.M)
                            if match:
                                peak = max(peak, int(match[1]))
                        except FileNotFoundError:
                            pass
                        now = time.monotonic()
                        if now - started > LIMITS['wall_seconds']:
                            timeout = True
                            break
                        if now - saved_at >= 5:
                            step.update(elapsed_seconds=now-started, sampled_peak_rss_kib=peak)
                            self.save()
                            saved_at = now
                        time.sleep(0.25)
                except BaseException as exc:
                    control_errors.append(describe(exc))
                finally:
                    # No heartbeat, RSS read, or receipt exception may leave the
                    # setsid process group running. Also remove residual children
                    # if the leader already exited; wait is unconditional.
                    if proc is not None:
                        cleanup['process_group_cleanup_attempted'] = True
                        try:
                            os.killpg(proc.pid, signal.SIGKILL)
                            cleanup['process_group_sigkill_sent'] = True
                            if proc.returncode is not None and not timeout and not control_errors:
                                cleanup_errors.append('Residual process group after native leader exited')
                        except ProcessLookupError:
                            pass
                        except BaseException as exc:
                            cleanup_errors.append('process-group cleanup: ' + describe(exc))
                            try:
                                proc.kill()
                            except ProcessLookupError:
                                pass
                            except BaseException as kill_exc:
                                cleanup_errors.append('leader cleanup: ' + describe(kill_exc))
                        finally:
                            cleanup['child_wait_attempted'] = True
                            try:
                                code = proc.wait()
                                cleanup['child_reaped'] = True
                            except BaseException as exc:
                                cleanup_errors.append('child wait: ' + describe(exc))
                                # A control interruption of wait must not skip a
                                # final kill/reap attempt. It still fails the gate.
                                try:
                                    proc.kill()
                                except ProcessLookupError:
                                    pass
                                except BaseException as kill_exc:
                                    cleanup_errors.append('final leader cleanup: ' + describe(kill_exc))
                                try:
                                    code = proc.wait()
                                    cleanup['child_reaped'] = True
                                except BaseException as wait_exc:
                                    cleanup_errors.append('final child wait: ' + describe(wait_exc))
        except BaseException as exc:
            # Includes log-open/close errors; any created child has already gone
            # through the inner unconditional process-group cleanup and wait.
            control_errors.append(describe(exc))
        step.update(status='FAILED', exit_code=code, wall_timeout=timeout,
                    seconds=time.monotonic()-started, sampled_peak_rss_kib=peak,
                    finished_at_utc=utc_now(), log_file=str(log),
                    control_errors=control_errors, cleanup_errors=cleanup_errors, **cleanup)
        try:
            after = resource.getrusage(resource.RUSAGE_CHILDREN)
            step.update(log_sha256=file_sha(log),
                        cpu_user_seconds=after.ru_utime-before.ru_utime,
                        cpu_system_seconds=after.ru_stime-before.ru_stime)
        except BaseException as exc:
            control_errors.append('final evidence: ' + describe(exc))
        passed = (code == 0 and not timeout and cleanup['child_reaped'] and
                  not control_errors and not cleanup_errors)
        if passed:
            step['status'] = 'PASSED'
        try:
            self.save()
        except BaseException as exc:
            control_errors.append('final receipt save: ' + describe(exc))
            step['status'] = 'FAILED'
            passed = False
            try:
                self.save()
            except BaseException as retry_exc:
                control_errors.append('failure receipt save: ' + describe(retry_exc))
                print(json.dumps(step, sort_keys=True), file=sys.stderr, flush=True)
        if not passed:
            try:
                print(log.read_text(), file=sys.stderr, flush=True)
            except BaseException as exc:
                print('Cannot display native log: ' + describe(exc), file=sys.stderr, flush=True)
        require(passed, label + ': actual native stage or its control/cleanup failed')
        return log

    def save_module(self, record):
        directory = self.output / 'module_receipts'
        directory.mkdir(exist_ok=True)
        save_json(directory / (record['module'].split('.')[-1] + '.json'), record)
        self.save()

    def preserve_target_bytes(self, record, source, obj):
        """Keep actual emitted bytes even when the first compiler stage fails."""
        for kind, path in [('source', source), ('object', obj)]:
            record[kind + '_present_at_exit'] = path.is_file() and not path.is_symlink()
            if not record[kind + '_present_at_exit']:
                continue
            actual_hash = file_sha(path)
            destination = self.output / ('target_' + kind + 's') / path.relative_to(self.object_root)
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists() and file_sha(destination) != actual_hash:
                destination = self.output / ('unaccepted_final_' + kind + 's') / path.relative_to(self.object_root)
                destination.parent.mkdir(parents=True, exist_ok=True)
            if not destination.exists():
                shutil.copyfile(path, destination)
            require(file_sha(destination) == actual_hash, 'preserved actual ' + kind + ' bytes')
            record[kind + '_at_exit'] = {
                'sha256': actual_hash, 'bytes': path.stat().st_size,
                'artifact': destination.relative_to(self.output).as_posix()}
        record['partial_object_preserved'] = bool(record.get('object_present_at_exit') and
                                                  not record.get('verified'))

    def verify_targets(self):
        # Lean and the official checker need one real namespace tree. New
        # sources and objects share this root with 128 old and three reused objects.
        candidate = self.object_root
        accepted_objects = {candidate / member.removeprefix('objects/')
                            for member in self.archive_members if member.startswith('objects/')}
        require(len(accepted_objects) == 131 and set(candidate.rglob('*.olean')) == accepted_objects,
                'exactly 128 old and three reused objects before any new compilation')
        require(all(not path.is_symlink() for path in candidate.rglob('*')),
                'one real directory tree without object or directory symlinks')
        require(all(a != b and not a.startswith(b) and not b.startswith(a)
                    for i, a in enumerate(MODULES) for b in MODULES[i + 1:]),
                'official checker prefixes identify one explicit new target each')
        env = os.environ.copy()
        env.pop('GITHUB_TOKEN', None)
        env.update(LEAN_PATH=str(candidate), LEAN_SYSROOT=str(self.sysroot), LEAN_NUM_THREADS='1',
                   KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1')
        env['PATH'] = str(self.sysroot / 'bin') + ':' + env['PATH']
        lean = str(self.sysroot / 'bin/lean')
        version = self.run_native('runtime_identity', [lean, '--version'], candidate, env)
        require(version.read_text().strip() == self.p['compiler_version'], 'actual pinned compiler version')
        completed_objects = {}
        for index, row in enumerate(self.p['modules']):
            module, short = row['module'], row['module'].split('.')[-1]
            source = candidate / (module.replace('.', '/') + '.lean')
            obj = source.with_suffix('.olean')
            record = {
                'module': module, 'source_sha256': row['source_sha256'],
                'expected_endpoints': ENDPOINTS[module], 'status': 'SOURCE_ONLY', 'verified': False,
                'stages': {name: {'status': 'NOT_REQUESTED', 'process_started': False}
                           for name in ['strict_compile', 'official_same_object_replay', 'imported_endpoint_audit']},
                'prior_completed_modules': list(self.report['completed_modules'])}
            self.report['modules'].append(record)
            current_stage = None
            self.save_module(record)
            try:
                expected_before = accepted_objects | set(completed_objects)
                require(set(candidate.rglob('*.olean')) == expected_before,
                        'only accepted dependencies and earlier verified targets before compilation')
                self.check_dependency_bytes()
                require(all(file_sha(path) == h for path, h in completed_objects.items()),
                        'earlier verified target objects unchanged')
                source.parent.mkdir(parents=True, exist_ok=True)
                require(not source.exists() and not obj.exists(), 'one new source and output; no replacement')
                source.write_bytes(self.packet_file(row['source_file']).read_bytes())
                audit_root = self.work / 'imported_audits' / short
                audit_root.mkdir(parents=True)
                audit = audit_root / 'ImportedAudit.lean'
                audit.write_bytes(self.packet_file(row['audit_file']).read_bytes())
                self.preserve_target_bytes(record, source, obj)
                current_stage = 'strict_compile'
                label = str(index + 1).zfill(2) + '_' + short + '_' + current_stage
                record['stages'][current_stage].update(status='REQUESTED', native_label=label)
                record.update(status='IN_PROGRESS', stage=current_stage)
                self.save_module(record)
                compile_log = self.run_native(label,
                    [lean, '-j1', '-DwarningAsError=true', '--root=' + str(candidate),
                     '-o', str(obj), str(source)], candidate, env, counter='target_compilations')
                require(obj.is_file() and not obj.is_symlink(), 'actual regular compiler output')
                object_hash = file_sha(obj)
                record.update(object_sha256_before_replay=object_hash, object_bytes=obj.stat().st_size)
                self.preserve_target_bytes(record, source, obj)
                require(set(candidate.rglob('*.olean')) == expected_before | {obj},
                        'exactly one new object for this stage')
                require(file_sha(source) == row['source_sha256'], 'unchanged source after compile')
                self.check_dependency_bytes()
                record['stages'][current_stage]['status'] = 'PASSED'
                self.save_module(record)

                current_stage = 'official_same_object_replay'
                label = str(index + 1).zfill(2) + '_' + short + '_' + current_stage
                record['stages'][current_stage].update(status='REQUESTED', native_label=label)
                record['stage'] = current_stage
                self.save_module(record)
                self.run_native(label, [str(self.checker), module], candidate, env, counter='target_replays')
                require(file_sha(obj) == object_hash, 'official replay used unchanged compiled object')
                record['object_sha256_after_replay'] = object_hash
                record['stages'][current_stage]['status'] = 'PASSED'
                self.save_module(record)

                current_stage = 'imported_endpoint_audit'
                label = str(index + 1).zfill(2) + '_' + short + '_' + current_stage
                record['stages'][current_stage].update(status='REQUESTED', native_label=label)
                record['stage'] = current_stage
                self.save_module(record)
                audit_log = self.run_native(label,
                    [lean, '-j1', '-DwarningAsError=true', '--root=' + str(audit_root), str(audit)],
                    audit_root, env, counter='imported_audits')
                findings = parse_axioms(audit_log.read_text())
                require(set(findings) == set(ENDPOINTS[module]), 'all exact imported endpoints audited')
                require(all(set(xs) <= set(ALLOWED_AXIOMS) for xs in findings.values()),
                        'only original standard axioms in imported endpoints')
                require(parse_axioms(compile_log.read_text()) == findings,
                        'compile and independent imported endpoint audits agree exactly')
                require(file_sha(source) == row['source_sha256'] and file_sha(obj) == object_hash,
                        'same source and object after every gate')
                require(file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                        file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                        'unchanged official compiler and checker')
                require(set(candidate.rglob('*.olean')) == expected_before | {obj} and
                        not list(audit_root.rglob('*.olean')), 'no extra compiler outputs')
                self.check_dependency_bytes()
                require(all(file_sha(path) == h for path, h in completed_objects.items()),
                        'earlier accepted target objects unchanged')
                record['stages'][current_stage]['status'] = 'PASSED'
                record.update(status='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED',
                              stage='complete', verified=True, same_object=True,
                              object_sha256_after_audit=object_hash, source_unchanged=True,
                              imported_axioms=findings, dependency_bytes_unchanged=True)
                completed_objects[obj] = object_hash
                self.report['completed_modules'].append(module)
                self.report['status'] = 'PARTIAL_TARGET_PROGRESS_SAVED'
            except Exception as exc:
                record.update(status='FAILED', error=type(exc).__name__ + ': ' + str(exc))
                if current_stage and record['stages'][current_stage]['status'] == 'REQUESTED':
                    record['stages'][current_stage]['status'] = 'FAILED_OR_NOT_STARTED'
                raise
            finally:
                for stage in record['stages'].values():
                    step = next((item for item in self.report['steps']
                                 if item['label'] == stage.get('native_label')), None)
                    if step is not None:
                        stage.update(process_started='pid' in step, native_status=step['status'])
                        for key in ['exit_code', 'log_sha256', 'wall_timeout']:
                            if key in step:
                                stage[key] = step[key]
                try:
                    self.preserve_target_bytes(record, source, obj)
                finally:
                    record['saved_at_utc'] = utc_now()
                    self.save_module(record)
        require(self.report['completed_modules'] == MODULES, 'both continuation targets independently completed')
        self.report.update(status='ALL_TWO_CONTINUATION_TARGETS_PASSED_WITH_THREE_REUSED_TARGETS',
                           phase='complete', all_five_targets_verified=True,
                           all_two_continuation_targets_verified=True,
                           accepted_endpoint_count=8, cumulative_accepted_endpoint_count=28, dependency_bytes_unchanged=True)
        self.save()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    gate = Gate(args)
    try:
        if not args.validate_only:
            for signum in NATIVE_STOP_SIGNALS:
                signal.signal(signum, native_signal_handler)
        gate.reconstruct_archive()
        gate.preflight()
        if args.validate_only:
            gate.report.update(status='SOURCE_AND_DEPENDENCY_IDENTITY_ONLY_NO_NATIVE', phase='complete')
        else:
            gate.release_and_dedup()
            gate.restore_dependencies()
            gate.restore_runtime()
            gate.verify_targets()
        gate.report['finished_at_utc'] = utc_now()
        gate.save()
        print(gate.report['status'])
        return 0
    except Hold as exc:
        gate.report.update(status='HELD_NO_NATIVE', error=str(exc), finished_at_utc=utc_now())
        gate.save()
        print(str(exc), file=sys.stderr)
        return 2
    except Exception as exc:
        gate.report.update(status='FAILED', error=type(exc).__name__ + ': ' + str(exc),
                           finished_at_utc=utc_now())
        gate.save()
        print(gate.report['error'], file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
