#!/usr/bin/env python3
"""Held one-target consumer of exact previously accepted dependency objects.

The native process controller is inherited unchanged from researcher58's
fd70 continuation. Missing accepted fifth-object bindings stop this adapter
before any network retrieval, runtime restore, or native process.
"""
import argparse
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import signal
import sys
import tarfile
import time
import urllib.request

import reviewed_runner as reviewed
from runtime_reuse import SafeRedirect, digest, file_sha, require, save_json
from lean_source import strip as strip_lean, imports, banned_matches, meta_matches

Hold = reviewed.Hold
utc_now = reviewed.utc_now
project_imports = reviewed.project_imports
parse_axioms = reviewed.parse_axioms
LIMITS = reviewed.LIMITS
ALLOWED_AXIOMS = reviewed.ALLOWED_AXIOMS
GATE_WALL_BUDGET_SECONDS = reviewed.GATE_WALL_BUDGET_SECONDS
MODULE = 'P196.UniformSixRelaxationProbe.ReturnedFifthPhysicalSeparation'
MODULES = [MODULE]
ENDPOINTS = {MODULE: [
    'UniformSixRelaxationProbe.ReturnedFifthPhysicalSeparation.observed_wb_not_physical',
    'UniformSixRelaxationProbe.ReturnedFifthPhysicalSeparation.coherent_fifth_without_physical_match']}
TARGET_SOURCE_SHA256 = '52ad0c8503a712008c25624b67c184fc3410f2dfa2bae0ef1c5c81cdd399a106'
FIFTH_MODULES = ['P196.UniformSixRelaxationProbe.' + name for name in [
    'ReturnedTwelveCoherentFourth', 'CoherentFifthStream', 'ReturnedTwelveCoherentFifth']]
COHERENT_COMMIT = 'ca0afa15290ad0c3edae058a381a1f0a67b5006d'
REVIEWED_RUNNER_SHA256 = 'd97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
FAILED_FOURTH_SOURCES = {
    '9232f0b5eb0ba796b788562e8db62751d44b2c9a10badbe5f0bda0cf6592348b',
    '1beb657ddda8deb67d983f9e21aaef09e5623a598886272deee632587db92d0d'}


def is_hash(value, length=64):
    return isinstance(value, str) and re.fullmatch('[0-9a-f]{' + str(length) + '}', value) is not None


class SeparationGate(reviewed.Gate):
    def __init__(self, args):
        self.started_monotonic = time.monotonic()
        self.pins_path = Path(args.pins).resolve()
        self.packet = self.pins_path.parent
        self.p = json.loads(self.pins_path.read_text())
        self.work, self.output = Path(args.work).resolve(), Path(args.output).resolve()
        require(len({self.packet, self.work, self.output}) == 3,
                'packet, work, and evidence directories are distinct')
        require(not self.work.exists() or not any(self.work.iterdir()), 'fresh work directory')
        require(not self.output.exists() or not any(self.output.iterdir()), 'fresh evidence directory')
        self.work.mkdir(parents=True, exist_ok=True)
        self.output.mkdir(parents=True, exist_ok=True)
        self.opener = urllib.request.build_opener(SafeRedirect())
        self.base = 'https://api.github.com/repos/' + self.p['repository']
        self.report = {
            'schema': self.p['schema'], 'status': 'PREPARING', 'phase': 'local_source_preflight',
            'started_at_utc': utc_now(), 'workflow_commit': os.environ.get('GITHUB_SHA'),
            'workflow_run': os.environ.get('GITHUB_RUN_ID'),
            'workflow_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
            'runner_sha256': file_sha(__file__), 'pins_sha256': file_sha(self.pins_path),
            'reviewed_native_controller_sha256': file_sha(self.packet / 'reviewed_runner.py'),
            'target_modules': MODULES, 'target_source_sha256': {MODULE: TARGET_SOURCE_SHA256},
            'modules': [], 'completed_modules': [], 'artifacts': {}, 'steps': [],
            'native_processes_started': 0, 'target_compilations': 0, 'target_replays': 0,
            'imported_audits': 0, 'dependency_compilations': 0, 'dependency_replays': 0,
            'all_target_endpoints_verified': False, 'accepted_endpoint_count': 0,
            'canonical_whole_project_pass': False, 'p196_proved_or_disproved': False,
            'physical_cap_claimed': False, 'ordinary_reverse_add_return_claimed': False,
            'scope': self.p['scope']}
        self.extra_payload = {}
        self.source_map = {}
        self.save()

    def frozen_json(self, relative):
        return json.loads(self.packet_file(relative).read_text())

    def preflight(self):
        require(self.p['schema'] == 'p196-r62-returned-fifth-physical-separation-one-target-v1',
                'fixed one-target schema')
        require(self.p['repository'] == 'taco-jpg/p196-algorithm', 'fixed repository')
        require(self.p['module_count'] == 1 and self.p['endpoint_count'] == 2 and
                [r['module'] for r in self.p['modules']] == MODULES, 'one exact target, two endpoints')
        require(self.p['allowed_axioms'] == ALLOWED_AXIOMS and self.p['resource_limits'] == LIMITS,
                'original standard axioms and native resource limits')
        require(self.p['whole_gate_wall_budget_seconds'] == GATE_WALL_BUDGET_SECONDS and
                self.p['workflow_timeout_minutes'] == 360, 'unchanged hosted total budgets')
        require(file_sha(self.packet_file('reviewed_runner.py')) == REVIEWED_RUNNER_SHA256,
                'unchanged reviewed native process controller')
        original_path = self.packet_file('reference/original/pins.json')
        require(file_sha(original_path) == '2374d5e07d4810bdbe75946c98dbfa1956803cfad7aa039098632fe1a592e8c7',
                'immutable original controls')
        original = json.loads(original_path.read_text())
        require(self.p['runtime'] == original['runtime'] and
                self.p['toolchain'] == original['toolchain'] == 'leanprover/lean4:v4.19.0' and
                self.p['compiler_version'] == original['compiler_version'], 'unchanged official runtime')
        require(self.p['coherent_dependencies'] == original['dependencies'] and
                len(original['dependencies']) == self.p['coherent_dependency_count'] == 128,
                'exact original 128 accepted source/object identities')
        require(self.p['accepted_archive'] == original['accepted_archive'], 'unchanged accepted archive')
        require(self.p['dependency_compilations'] == self.p['dependency_replays'] == 0,
                'no repeated native dependency verification')
        require(self.p['expected_dependency_pair_count_after_acceptance'] == 135, 'exact future import count')
        require(self.p['prepared_files'] and 'controller.py' in self.p['prepared_files'], 'frozen packet files')
        for relative, expected in self.p['prepared_files'].items():
            require(file_sha(self.packet_file(relative)) == expected, 'unchanged prepared file: ' + relative)
        row = self.p['modules'][0]
        data = self.packet_file(row['source_file']).read_bytes()
        require(len(data) == row['source_bytes'] == 4573 and digest(data) == row['source_sha256'] ==
                TARGET_SOURCE_SHA256, 'only exact proof-qualified 52ad0c85 target source')
        source = data.decode()
        clean = strip_lean(source)
        require(not list(banned_matches(clean)) and not list(meta_matches(clean)) and
                not re.search(r'\bsorryAx\b', clean), 'no unchecked target proof code')
        require(row['namespace'] == MODULE.removeprefix('P196.') and
                row['endpoints'] == ENDPOINTS[MODULE], 'exact target endpoints')
        require(imports(source) == row['imports'] == [FIFTH_MODULES[2],
                'P196.UniformSixRelaxationProbe.EvenEightSixteenLowOne'], 'exact target imports')
        require(re.findall(r'^#print axioms (\S+)$', clean, re.M) ==
                [n.removeprefix(row['namespace'] + '.') for n in ENDPOINTS[MODULE]], 'exact source audit list')
        audit = 'import ' + MODULE + '\n\n' + ''.join('#print axioms ' + n + '\n' for n in ENDPOINTS[MODULE])
        audit_bytes = self.packet_file(row['audit_file']).read_bytes()
        require(audit_bytes.decode() == audit and digest(audit_bytes) == row['audit_sha256'],
                'exact separate imported two-endpoint audit')
        self.sources = {MODULE: source}
        self.dependencies = {r['module']: r for r in self.p['coherent_dependencies']}
        self.archive_members = {}
        for dep in self.dependencies.values():
            for kind in ['lean', 'olean']:
                entry = dep[kind]
                prefix = 'sources/' if kind == 'lean' else 'objects/'
                require(entry['member'] == prefix + dep['module'].replace('.', '/') + '.' + kind,
                        'canonical dependency member')
                require(entry['member'] not in self.archive_members, 'unique accepted member')
                self.archive_members[entry['member']] = entry
        self.validate_original_provenance()
        self.validate_gap_transport()
        self.report.update(local_source_and_gap_transport_passed=True,
                           inherited_accepted_pairs=132, pending_accepted_pairs=3)
        self.save()
        self.require_pending_bindings()
        self.validate_reviewed_failed_attempt()

    def validate_gap_transport(self):
        spec = self.p['gap_transport']
        path = self.packet_file(spec['manifest_file'])
        require(file_sha(path) == spec['manifest_sha256'], 'exact four-pair transport manifest')
        transport = json.loads(path.read_text())
        require(transport['module_count'] == spec['module_count'] == 4 and len(transport['modules']) == 4,
                'only four accepted Gap-family pairs')
        require(len(transport['files']) == 49 and len({r['file'] for r in transport['files']}) == 49,
                'exact original evidence selection')
        for item in transport['files']:
            data = self.packet_file(item['file']).read_bytes()
            require(len(data) == item['bytes'] and digest(data) == item['sha256'], 'original Gap evidence bytes')
        for row in transport['modules']:
            module = row['module']
            require(module not in self.dependencies and module not in FIFTH_MODULES and module != MODULE,
                    'Gap input never shadows an existing or future target')
            source = self.packet_file(row['lean']['file']).read_bytes()
            require(len(source) == row['lean']['bytes'] and digest(source) == row['lean']['sha256'] and
                    imports(source.decode()) == row['imports'], 'exact accepted Gap source')
            payload = self.packet_file(row['payload']['file']).read_bytes()
            require(len(payload) == row['payload']['bytes'] and digest(payload) == row['payload']['sha256'],
                    'unchanged original base64 payload')
            compressed = base64.b64decode(b''.join(payload.split()), validate=True)
            require(len(compressed) == row['payload']['compressed_bytes'] and
                    digest(compressed) == row['payload']['compressed_sha256'], 'exact original compressed object')
            with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as stream:
                obj = stream.read(row['olean']['bytes'] + 1)
            require(len(obj) == row['olean']['bytes'] and digest(obj) == row['olean']['sha256'],
                    'exact accepted decompressed object')
            record = self.frozen_json(row['target_receipt_file'])
            master = self.frozen_json(row['master_receipt_file'])
            require(master['targets'][module] == record and master['status'] == row['original_master_status'],
                    'preserved original target and master status')
            require(master['compiler_sha256'] == self.p['runtime']['compiler_sha256'] and
                    master['checker_sha256'] == self.p['runtime']['checker_sha256'] and
                    master['checker_commit'] == self.p['runtime']['checker_source_commit'],
                    'accepted Gap target used the identical official runtime')
            require(record['status'] == 'passed' and record['stage'] == 'complete' and
                    record['module'] == module and record['source_sha256'] == row['lean']['sha256'] and
                    record['object_sha256'] == row['olean']['sha256'] and
                    all(record[k] for k in ['source_unchanged', 'object_unchanged',
                        'object_unchanged_after_replay', 'strict_object_and_replayed_object_identical']),
                    'actual completed same-object acceptance')
            require(record['endpoints'] == row['endpoints'] and set(record['axioms']) == set(row['endpoints']) and
                    record['build_axioms'] == record['axioms'] and
                    all(set(a) <= set(ALLOWED_AXIOMS) for a in record['axioms'].values()),
                    'all exact accepted Gap endpoints audited')
            for stage in ['build', 'replay', 'endpoint_audit']:
                step = record[stage]
                log = self.packet_file(row['log_files'][stage]).read_bytes()
                require(step['status'] == 'passed' and step['exit_code'] == 0 and not step['wall_timeout'] and
                        digest(log) == step['log_sha256'], 'original successful stage and actual raw log')
                require(step['LEAN_PATH'] == record['build']['LEAN_PATH'] and step['LEAN_NUM_THREADS'] == '1',
                        'same original accepted import root')
                if stage == 'replay':
                    require(step['command'][-1] == module, 'official replay names the accepted module')
                else:
                    require('-DwarningAsError=true' in step['command'] and
                            parse_axioms(log.decode()) == record['axioms'], 'strict build and imported audit agree')
            audit = self.packet_file(row['audit_source_file']).read_bytes()
            require(digest(audit) == record['audit_source_sha256'] and
                    audit.decode().splitlines() == ['import ' + module] +
                    ['#print axioms ' + name for name in row['endpoints']], 'original import-only audit source')
            dep = {'module': module, 'imports': row['imports'], 'lean': row['lean'], 'olean': row['olean']}
            self.dependencies[module] = dep
            self.add_extra_pair(dep, source, obj)
        for row in transport['modules']:
            record = self.frozen_json(row['target_receipt_file'])
            for predecessor, object_hash in record['predecessor_objects'].items():
                require(predecessor in self.dependencies and
                        self.dependencies[predecessor]['olean']['sha256'] == object_hash,
                        'original accepted predecessor object is reused unchanged')
        closure = self.frozen_json('gap_evidence/reuse_closure.json')
        for module, row in closure['modules'].items():
            dep = self.dependencies[module]
            require(row['source_sha256'] == dep['lean']['sha256'] and
                    row['object_sha256'] == dep['olean']['sha256'] and row['imports'] == dep['imports'],
                    'same exact accepted Gap import closure')
        require(len(self.dependencies) == 132, '128 plus four accepted inputs')
        self.report['gap_dependency_reuse'] = {
            'pairs': 4, 'master_qualification': transport['historical_qualification'],
            'source_pin_qualification': transport['source_pin_qualification'],
            'new_compilations': 0, 'new_replays': 0, 'original_receipts_rewritten': False}
        self.save()

    def add_extra_pair(self, row, source, obj):
        for kind, data in [('lean', source), ('olean', obj)]:
            entry = row[kind]
            expected = ('sources/' if kind == 'lean' else 'objects/') + row['module'].replace('.', '/') + '.' + kind
            require(entry['member'] == expected and expected not in self.archive_members,
                    'extra accepted pair never shadows prior inputs')
            require(len(data) == entry['bytes'] and digest(data) == entry['sha256'], 'extra exact source/object pin')
            self.archive_members[expected] = entry
            self.extra_payload[expected] = data
        self.source_map[row['module']] = source.decode()

    def require_pending_bindings(self):
        pending = self.p['pending_fifth_acceptance']
        require(pending['owner'] == 58 and [r['module'] for r in pending['modules']] == FIFTH_MODULES and
                pending['required_new_endpoint_count'] == 16, 'exclusive researcher58 dependency outputs')
        require(all(row['endpoints'] == reviewed.ENDPOINTS[row['module']]
                    for row in pending['modules']), 'fixed eight/three/five accepted endpoint obligations')
        missing = []
        artifact = pending.get('artifact')
        nested = pending.get('nested_fourth_acceptance')
        for label, spec in [('artifact', artifact), ('nested_fourth_acceptance', nested)]:
            if not isinstance(spec, dict):
                missing.append(label + ' identity')
                continue
            for name in ['artifact_id', 'run_id', 'run_attempt', 'bytes']:
                if not isinstance(spec.get(name), int) or spec[name] <= 0:
                    missing.append(label + '.' + name)
            for name, length in [('source_commit', 40), ('zip_sha256', 64)]:
                if not is_hash(spec.get(name), length):
                    missing.append(label + '.' + name)
        for label, binding in [('outer', pending), ('nested', nested)]:
            if not isinstance(binding, dict):
                continue
            for name in ['receipt_sha256', 'pins_sha256', 'runner_sha256']:
                if not is_hash(binding.get(name)):
                    missing.append(label + '.' + name)
            if not isinstance(binding.get('zip_member_count'), int) or binding['zip_member_count'] <= 0:
                missing.append(label + '.zip_member_count')
        if isinstance(nested, dict):
            for name in ['failed_module_receipt_sha256', 'failed_compile_log_sha256']:
                if not is_hash(nested.get(name)):
                    missing.append('nested.' + name)
        for row in pending['modules']:
            for key in ['accepted_source_sha256', 'accepted_object_sha256', 'original_module_receipt_sha256']:
                if not is_hash(row.get(key)):
                    missing.append(row['module'] + '.' + key)
            for key in ['accepted_source_bytes', 'accepted_object_bytes']:
                if not isinstance(row.get(key), int) or row[key] <= 0:
                    missing.append(row['module'] + '.' + key)
        if missing:
            self.report['missing_acceptance_bindings'] = missing
            self.save()
            raise Hold('Three accepted dependency objects and original receipts are still missing; no retrieval or native work')
        require(pending['status'] == 'BOUND_TO_ACTUAL_OUTER_SUCCESS_AND_NESTED_FOURTH_ACCEPTANCE' and
                pending['runner_sha256'] == 'ae253f41450649f6f4e7daee137b57e5d42607d5f89d9a7e7f2ba7a240baabfa' and
                nested['runner_sha256'] == 'd0e382949cfa64d900659616127bbdcc118db1a29f32b0e0ec25d0a9eee9b96a',
                'actual two-target success and nested fourth acceptance controllers')
        require(artifact['run_id'] == 51663476498 and artifact['run_id'] not in pending['known_failed_runs'] and
                artifact['expected_conclusion'] == 'success' and artifact['run_attempt'] == 1,
                'exact successful two-target artifact')
        require(nested['run_id'] == 51661153538 and nested['run_id'] in pending['known_failed_runs'] and
                nested['expected_conclusion'] == 'failure' and nested['run_attempt'] == 1 and
                nested['zip_member'] == 'frozen_packet/continuation_evidence/run51661153538.zip',
                'nested overall failure is explicitly preserved')
        require([row['source_run'] for row in pending['modules']] ==
                [nested['run_id'], artifact['run_id'], artifact['run_id']],
                'one nested accepted module followed by two outer accepted modules')
        require(pending['modules'][0]['accepted_source_sha256'] not in FAILED_FOURTH_SOURCES,
                'failed fourth source is never accepted by this route')

    def validate_reviewed_failed_attempt(self, archive=None):
        prior = self.p['reviewed_failed_attempt']
        require(prior['status'] == 'ACTUAL_FAILED_ARTIFACT_INTAKE_VERIFIED' and prior['artifact'] == {
            'artifact_id': 17800697121, 'run_id': 51665897334, 'run_attempt': 1,
            'source_commit': '80d62ef41a5b0cf52a8dc29bd66a7ed520cd1ecf',
            'bytes': 4212587, 'expected_conclusion': 'failure',
            'zip_sha256': '5c6638241bbc7550c300372f6edf9c35f9c13519de5ae1184f581e0b1dd3792a'},
            'only the actual reviewed failed separation run may precede this repair')
        members = {
            'receipt.json': ('receipt.json', 'fb80151bdbff4e7242c6752556d1047f06e21376f92c26135701ea29919903e2'),
            'module.json': ('module_receipts/ReturnedFifthPhysicalSeparation.json',
                            '85a1c7e91c82e514911dbc31a318f37902d600f7e8018e7b9b6d636242ed9a4b'),
            'compile.log': ('logs/01_ReturnedFifthPhysicalSeparation_strict_compile.log',
                            '3958cda27a4fce5b81a6dd5f1d3c62b9f169ce82751e14b6f457c4a3f5d990dc'),
            'source-fa718.lean.txt': ('target_sources/' + MODULE.replace('.', '/') + '.lean',
                            'fa718803b55e835e09567e0fe13c9392bd7a1edc06a0f3415966e85bf437b560')}
        raw = {}
        for name, (_, expected) in members.items():
            raw[name] = self.packet_file('prior_attempt_evidence/' + name).read_bytes()
            require(digest(raw[name]) == expected, 'unchanged actual failed-run evidence: ' + name)
        receipt, record = json.loads(raw['receipt.json']), json.loads(raw['module.json'])
        require(receipt['status'] == 'FAILED' and int(receipt['workflow_run']) == 51665897334 and
                int(receipt['workflow_attempt']) == 1 and
                receipt['workflow_commit'] == prior['artifact']['source_commit'] and
                receipt['runner_sha256'] == 'e1582b17be108a46cdac54eafc695595be939eaa5f3041ccf0e2b0f78e5eea8d' and
                receipt['pins_sha256'] == 'fe6db17db9ad37d434c73933c57640c8561375b2269589f82131fbc1d2012cb8' and
                receipt['reviewed_native_controller_sha256'] == REVIEWED_RUNNER_SHA256,
                'original failed execution and exact controls are preserved')
        require(receipt['modules'] == [record] and receipt['completed_modules'] == [] and
                receipt['target_modules'] == MODULES and receipt['target_compilations'] == 1 and
                receipt['target_replays'] == receipt['imported_audits'] == receipt['accepted_endpoint_count'] == 0 and
                receipt['native_processes_started'] == len(receipt['steps']) == 2 and
                receipt['verified_dependency_pairs'] == 135 and
                receipt['dependency_compilations'] == receipt['dependency_replays'] == 0,
                'exactly one failed compile, no accepted object or endpoint')
        stages = record['stages']
        step = receipt['steps'][1]
        require(record['module'] == MODULE and record['verified'] is False and record['status'] == 'FAILED' and
                record['stage'] == 'strict_compile' and record['object_present_at_exit'] is False and
                stages['strict_compile']['process_started'] is True and
                stages['strict_compile']['exit_code'] == step['exit_code'] == 1 and
                step['status'] == stages['strict_compile']['native_status'] == 'FAILED' and
                step['label'] == stages['strict_compile']['native_label'] and
                step['log_sha256'] == stages['strict_compile']['log_sha256'] == digest(raw['compile.log']) and
                step['child_reaped'] and not step['wall_timeout'] and
                not step['control_errors'] and not step['cleanup_errors'] and
                stages['official_same_object_replay']['process_started'] is False and
                stages['imported_endpoint_audit']['process_started'] is False,
                'unstarted replay/audit and original compile failure receive no acceptance')
        old = raw['source-fa718.lean.txt'].decode()
        require(raw['compile.log'].decode().count('error: ambiguous, possible interpretations') == 14 and
                old.count(', cycle]') == 14 and
                old.replace(', cycle]', ', ReturnedTwelveCoherentFourth.cycle]') == self.sources[MODULE],
                'the repair changes only the fourteen actually ambiguous proof references')
        if archive is not None:
            spec = prior['artifact']
            require(archive.stat().st_size == spec['bytes'] and file_sha(archive) == spec['zip_sha256'],
                    'original full failed artifact verified before releasing the retry')
            with self.open_zip(archive) as z:
                require(len(z.namelist()) == 82 and
                        not any(n.startswith('target_objects/') for n in z.namelist()),
                        'complete original failure artifact contains no target object')
                for name, (member, _) in members.items():
                    require(z.read(member) == raw[name], 'original artifact and frozen evidence agree: ' + name)
            self.report['reviewed_failed_attempt'] = {
                'artifact': spec, 'overall_status': 'FAILED', 'accepted_endpoints': 0,
                'object_present': False, 'original_receipts_rewritten': False,
                'original_full_artifact_verified': True, 'prior_attempt_replayed': False}
            self.save()

    def release_and_dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Preparation-only packet remains held; no runtime or native work')
        require(isinstance(self.p['release_reference'], str) and
                self.p['release_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/'),
                'recorded exact one-target coordination release')
        require(os.environ.get('GITHUB_ACTIONS') == 'true' and os.environ.get('GITHUB_RUN_ATTEMPT') == '1',
                'one isolated hosted attempt')
        require(self.p['prior_run_policy'] == 'ALLOW_ONLY_REVIEWED_FAILED_RUN_51665897334',
                'one bounded proof repair; no automatic further retry')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        prior = [r for r in runs['workflow_runs'] if r['id'] != current]
        spec = self.p['reviewed_failed_attempt']['artifact']
        if not (current != spec['run_id'] and runs.get('total_count') == 2 and
                len(runs['workflow_runs']) == 2 and
                sum(r['id'] == current for r in runs['workflow_runs']) == 1 and len(prior) == 1 and
                prior[0]['id'] == spec['run_id'] and prior[0]['head_sha'] == spec['source_commit'] and
                prior[0]['run_attempt'] == 1 and prior[0]['status'] == 'completed' and
                prior[0]['conclusion'] == 'failure'):
            self.report['prior_workflow_runs'] = [
                {key: r.get(key) for key in ['id', 'head_sha', 'run_attempt', 'status', 'conclusion']}
                for r in prior]
            self.save()
            raise Hold('Any history other than the one exact reviewed source failure holds this retry')
        self.validate_reviewed_failed_attempt(self.download('reviewed_failed_attempt', spec))

    def read_acceptance_context(self, z, binding, spec):
        require(len(z.namelist()) == binding['zip_member_count'], 'complete unique original evidence ZIP')
        receipt_bytes, pin_bytes = z.read('receipt.json'), z.read('pins.json')
        require(digest(receipt_bytes) == binding['receipt_sha256'] and digest(pin_bytes) == binding['pins_sha256'],
                'actual original receipt and source pins')
        receipt, prior = json.loads(receipt_bytes), json.loads(pin_bytes)
        require(int(receipt['workflow_run']) == spec['run_id'] and
                int(receipt['workflow_attempt']) == spec['run_attempt'] and
                receipt['workflow_commit'] == spec['source_commit'], 'original artifact workflow binding')
        require(receipt['pins_sha256'] == binding['pins_sha256'] and
                receipt['runner_sha256'] == binding['runner_sha256'] == digest(z.read('frozen_packet/runner.py')),
                'actual original controller bytes; separate from the unchanged inherited d97 controller')
        require(prior['dependencies'] == self.p['coherent_dependencies'] and
                prior['dependency_count'] == receipt['verified_dependency_pairs'] == 128 and
                prior['runtime'] == self.p['runtime'] and prior['resource_limits'] == LIMITS and
                prior['accepted_archive'] == self.p['accepted_archive'] and
                prior['allowed_axioms'] == ALLOWED_AXIOMS and prior['toolchain'] == self.p['toolchain'] and
                prior['compiler_version'] == self.p['compiler_version'],
                'same original accepted import context, official runtime and standard axioms')
        require(receipt['dependency_compilations'] == receipt['dependency_replays'] == 0 and
                receipt['runtime_reuse']['compiler_sha256'] == self.p['runtime']['compiler_sha256'] and
                receipt['runtime_reuse']['checker_sha256'] == self.p['runtime']['checker_sha256'] and
                receipt['runtime_reuse']['runtime_rebuilt'] is False and
                receipt['runtime_reuse']['checker_rebuilt'] is False,
                'actual accepted continuation runtime identities without dependency rebuilding')
        steps = {s['label']: s for s in receipt['steps']}
        require(len(steps) == len(receipt['steps']) == receipt['native_processes_started'],
                'unique actual native stage labels and count')
        for step in receipt['steps']:
            require(digest(z.read('logs/' + step['label'] + '.log')) == step['log_sha256'],
                    'every original raw stage log is retained unchanged, including failure')
            require(step['limits'] == LIMITS and
                    reviewed.datetime.fromisoformat(step['started_at_utc']) <=
                    reviewed.datetime.fromisoformat(step['finished_at_utc']),
                    'actual original stage timestamps and resource limits')
        return receipt, prior, steps

    def validate_fifth_acceptance(self):
        pending = self.p['pending_fifth_acceptance']
        spec, nested = pending['artifact'], pending['nested_fourth_acceptance']
        archive = self.download('accepted_fifth_dependencies', spec)
        require(archive.stat().st_size == spec['bytes'] and file_sha(archive) == spec['zip_sha256'],
                'pinned actual outer artifact bytes')
        accepted = []
        with self.open_zip(archive) as z:
            receipt, prior, steps = self.read_acceptance_context(z, pending, spec)
            require(receipt['status'] == 'ALL_TWO_CONTINUATION_TARGETS_PASSED_WITH_THREE_REUSED_TARGETS' and
                    receipt['all_two_continuation_targets_verified'] is True and
                    receipt['completed_modules'] == receipt['target_modules'] == FIFTH_MODULES[1:] and
                    [r['module'] for r in receipt['modules']] == FIFTH_MODULES[1:] and
                    [r['module'] for r in prior['modules']] == FIFTH_MODULES[1:],
                    'only the two genuinely completed outer continuation targets')
            require(prior['module_count'] == receipt['target_compilations'] ==
                    receipt['target_replays'] == receipt['imported_audits'] == 2 and
                    prior['endpoint_count'] == receipt['accepted_endpoint_count'] == 8 and
                    receipt['native_processes_started'] == 7 and receipt['dependency_bytes_unchanged'],
                    'exact outer native stage and new endpoint counts')
            nested_bytes = z.read(nested['zip_member'])
            require(len(nested_bytes) == nested['bytes'] and digest(nested_bytes) == nested['zip_sha256'],
                    'exact embedded original failed-run ZIP')
            with self.open_zip(io.BytesIO(nested_bytes)) as nz:
                nr, np, ns = self.read_acceptance_context(nz, nested, nested)
                require(nr['status'] == 'FAILED' and nr['all_three_continuation_targets_verified'] is False and
                        nr['all_five_targets_verified'] is False and nr['completed_modules'] == FIFTH_MODULES[:1] and
                        nr['target_modules'] == [r['module'] for r in np['modules']] == FIFTH_MODULES and
                        [r['module'] for r in nr['modules']] == FIFTH_MODULES[:2],
                        'nested overall failure and sole completed fourth module are preserved')
                require(np['module_count'] == 3 and np['endpoint_count'] == nr['requested_endpoint_count'] == 16 and
                        nr['target_compilations'] == 2 and nr['target_replays'] == nr['imported_audits'] == 1 and
                        nr['native_processes_started'] == 5,
                        'exact nested accepted prefix and following compile failure')
                failed = nr['modules'][1]
                failed_raw = nz.read('module_receipts/CoherentFifthStream.json')
                require(digest(failed_raw) == nested['failed_module_receipt_sha256'] and
                        json.loads(failed_raw) == failed and failed['verified'] is False and
                        failed['status'] == 'FAILED' and failed['stage'] == 'strict_compile' and
                        failed['object_present_at_exit'] is False and
                        failed['stages']['strict_compile']['process_started'] is True and
                        failed['stages']['strict_compile']['exit_code'] == 1 and
                        failed['stages']['official_same_object_replay']['process_started'] is False and
                        failed['stages']['imported_endpoint_audit']['process_started'] is False,
                        'failed fifth compile receives no acceptance or replay/audit credit')
                failed_stage = failed['stages']['strict_compile']
                failed_step = ns[failed_stage['native_label']]
                require(failed_step['status'] == failed_stage['native_status'] == 'FAILED' and
                        failed_step['exit_code'] == 1 and failed_step['child_reaped'] and
                        not failed_step['control_errors'] and not failed_step['cleanup_errors'] and
                        digest(nz.read('logs/' + failed_stage['native_label'] + '.log')) ==
                        failed_stage['log_sha256'] == failed_step['log_sha256'] ==
                        nested['failed_compile_log_sha256'],
                        'original failed native stage and raw failure log remain exact')
                fourth = pending['modules'][0]
                reused, attempt = receipt['reused_fourth_target'], prior['accepted_fourth_attempt']
                for key in ['artifact_id', 'run_id', 'source_commit', 'zip_sha256']:
                    require(reused[key] == attempt[key] == nested[key],
                            'outer reuse binds the exact nested accepted fourth provenance')
                for key in ['receipt_sha256', 'pins_sha256', 'runner_sha256', 'run_attempt']:
                    require(attempt[key] == nested[key], 'nested acceptance control pins agree')
                require(attempt['zip_bytes'] == nested['bytes'] and
                        'frozen_packet/' + attempt['zip_file'] == nested['zip_member'] and
                        attempt['historical_modules'] == np['modules'] and
                        reused['overall_prior_status'] == 'FAILED' and reused['module'] == FIFTH_MODULES[0] and
                        reused['endpoint_count'] == attempt['new_accepted_endpoints'] == 8 and
                        attempt['new_accepted_targets'] == 1 and
                        reused['compilations'] == reused['replays'] == reused['new_audits'] == 0,
                        'outer execution reused exactly the accepted nested fourth without rewriting failure')
                for actual_key, bound_key in [
                        ('source_sha256', 'accepted_source_sha256'),
                        ('object_sha256', 'accepted_object_sha256'),
                        ('object_bytes', 'accepted_object_bytes')]:
                    require(reused[actual_key] == attempt[actual_key] == fourth[bound_key],
                            'same nested fourth source/object used by the outer accepted targets')
                require(reused['original_module_receipt_sha256'] == attempt['module_receipt_sha256'] ==
                        fourth['original_module_receipt_sha256'],
                        'same original fourth module receipt bound across both artifacts')
                contexts = [
                    (fourth, nz, np, nr['modules'][0], ns),
                    (pending['modules'][1], z, prior, receipt['modules'][0], steps),
                    (pending['modules'][2], z, prior, receipt['modules'][1], steps)]
                for expected, evidence, original_pins, record, original_steps in contexts:
                    source_rows = {r['module']: r for r in original_pins['modules']}
                    module = expected['module']
                    row = source_rows[module]
                    raw = evidence.read('module_receipts/' + module.split('.')[-1] + '.json')
                    require(digest(raw) == expected['original_module_receipt_sha256'] and json.loads(raw) == record,
                            'original separate and master module receipts agree')
                    require(record['verified'] and record['same_object'] and record['source_unchanged'] and
                            record['dependency_bytes_unchanged'] and record['stage'] == 'complete' and
                            record['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED',
                            'actual strict compile, unchanged-object replay, imported audit acceptance')
                    source_member = 'target_sources/' + module.replace('.', '/') + '.lean'
                    object_member = 'target_objects/' + module.replace('.', '/') + '.olean'
                    source, obj = evidence.read(source_member), evidence.read(object_member)
                    require(digest(source) == expected['accepted_source_sha256'] == row['source_sha256'] ==
                            record['source_sha256'] == record['source_at_exit']['sha256'] and
                            len(source) == expected['accepted_source_bytes'] == row['source_bytes'] ==
                            record['source_at_exit']['bytes'] and record['source_at_exit']['artifact'] == source_member and
                            source == evidence.read('frozen_packet/' + row['source_file']), 'actual accepted source bytes')
                    require(digest(obj) == expected['accepted_object_sha256'] == record['object_sha256_before_replay'] ==
                            record['object_sha256_after_replay'] == record['object_sha256_after_audit'] ==
                            record['object_at_exit']['sha256'] and len(obj) == expected['accepted_object_bytes'] ==
                            record['object_bytes'] == record['object_at_exit']['bytes'] and
                            record['object_at_exit']['artifact'] == object_member, 'identical actual compiled/replayed/audited object')
                    require(imports(source.decode()) == expected['imports'] == row['imports'] and
                            set(project_imports(source.decode())) <= set(self.dependencies),
                            'exact accepted imports use only already-bound dependency objects')
                    clean = strip_lean(source.decode())
                    require(not list(banned_matches(clean)) and not list(meta_matches(clean)) and
                            not re.search(r'\bsorryAx\b', clean), 'accepted source contains no unchecked proof mechanism')
                    require(record['expected_endpoints'] == row['endpoints'] == expected['endpoints'] and
                            set(record['imported_axioms']) == set(expected['endpoints']) and
                            all(set(a) <= set(ALLOWED_AXIOMS) for a in record['imported_axioms'].values()),
                            'all original eight/three/five imported endpoints')
                    audit = 'import ' + module + '\n' + ''.join('#print axioms ' + n + '\n' for n in expected['endpoints'])
                    require(evidence.read('frozen_packet/' + row['audit_file']).decode() == audit,
                            'original independent import-only endpoint audit')
                    self.validate_prior_stages(evidence, record, original_steps)
                    dep = {'module': module, 'imports': expected['imports'],
                           'lean': {'member': 'sources/' + module.replace('.', '/') + '.lean',
                                    'bytes': len(source), 'sha256': digest(source)},
                           'olean': {'member': 'objects/' + module.replace('.', '/') + '.olean',
                                     'bytes': len(obj), 'sha256': digest(obj)}}
                    require(module not in self.dependencies, 'newly accepted dependency never shadows a prior pair')
                    self.dependencies[module] = dep
                    self.add_extra_pair(dep, source, obj)
                    accepted.append({'module': module, 'source_sha256': digest(source), 'object_sha256': digest(obj),
                                     'module_receipt_sha256': digest(raw), 'endpoints': len(expected['endpoints']),
                                     'source_run': expected['source_run']})
        self.report['accepted_fifth_dependency_reuse'] = {
            'artifact': spec, 'outer_status': receipt['status'],
            'nested_fourth_acceptance': nested, 'nested_overall_status': nr['status'],
            'pairs': accepted, 'accepted_dependency_endpoints': 16,
            'outer_new_endpoints': 8, 'nested_accepted_endpoints': 8,
            'original_receipts_rewritten': False, 'compilations': 0, 'replays': 0, 'new_audits': 0}
        self.report['pending_accepted_pairs'] = 0
        self.save()

    def reconstruct_archive(self):
        spec = self.p['archive_transport']
        require(spec['source_commit'] == COHERENT_COMMIT and spec['source_repository_path'] ==
                'research/checkpoints/serotine58-returned-twelve/hosted', 'unchanged original chunk source')
        manifest_path = self.packet_file(spec['manifest_file'])
        require(file_sha(manifest_path) == spec['manifest_sha256'] ==
                'f8d63287b1f121fe9f50a3fd1d82119c6f960f835b51fa9ec90eb99f09b80d35', 'exact original chunk manifest')
        manifest = json.loads(manifest_path.read_text())
        parts = manifest['parts']
        require(parts == spec['parts'] and len(parts) == spec['part_count'] == 35, 'original ordered chunks')
        require([r['path'] for r in parts] == ['accepted_dependency_parts/part-' + str(i).zfill(3)
                                             for i in range(35)], 'unique ordered original chunk names')
        archive = self.p['accepted_archive']
        require(manifest['archive_sha256'] == archive['sha256'] ==
                'f1b06444b8f1a60c3d468d35141d27003ee3f75297d635d69bbbbde4f12942b8' and
                manifest['archive_bytes'] == archive['bytes'] == 18120827, 'exact whole accepted archive')
        self.archive_path = self.work / 'accepted_dependencies.tar.gz'
        combined, total = hashlib.sha256(), 0
        with self.archive_path.open('xb') as output:
            for index, row in enumerate(parts):
                remote = self.api('/git/blobs/' + row['git_blob_sha'])
                require(remote['sha'] == row['git_blob_sha'] and remote['encoding'] == 'base64',
                        'immutable existing original Git chunk identity')
                data = base64.b64decode(''.join(remote['content'].split()), validate=True)
                require(len(data) == row['bytes'] == (524288 if index < 34 else 295035) and
                        digest(data) == row['sha256'] and
                        hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest() == row['git_blob_sha'],
                        'exact existing chunk bytes')
                output.write(data)
                combined.update(data)
                total += len(data)
            output.flush()
            os.fsync(output.fileno())
        require(total == archive['bytes'] and combined.hexdigest() == archive['sha256'], 'exact reassembled archive')
        seen, payload_bytes = set(), 0
        expected = {entry['member']: entry for dep in self.p['coherent_dependencies'] for entry in [dep['lean'], dep['olean']]}
        with tarfile.open(self.archive_path, 'r:gz') as tf:
            for member in tf:
                require(member.isfile() and not member.issym() and not member.islnk() and
                        member.name in expected and member.name not in seen, 'only unique original regular members')
                row = expected[member.name]
                require(member.size == row['bytes'], 'original archived member size')
                data = tf.extractfile(member).read()
                require(digest(data) == row['sha256'], 'original archived member hash')
                if member.name.startswith('sources/'):
                    module = member.name[len('sources/'):].removesuffix('.lean').replace('/', '.')
                    self.source_map[module] = data.decode()
                seen.add(member.name)
                payload_bytes += len(data)
        require(seen == set(expected) and len(seen) == archive['member_count'] == 256 and
                payload_bytes == archive['uncompressed_file_bytes'], 'complete unchanged original 128-pair payload')
        self.report['archive_transport'] = {'source_commit': COHERENT_COMMIT,
            'archive_sha256': archive['sha256'], 'archive_bytes': total, 'part_count': 35,
            'existing_chunks_reused': True, 'chunks_republished': False, 'source_objects_rebuilt': False}
        self.save()

    def validate_complete_closure(self):
        require(len(self.dependencies) == len(self.source_map) == 135 and
                len(self.archive_members) == 270, 'exact future accepted context')
        for module, source in self.source_map.items():
            require(imports(source) == self.dependencies[module]['imports'], 'exact direct accepted import list')
        seen, active = set(), set()
        def visit(module):
            if module in seen:
                return
            require(module not in active, 'acyclic source import graph')
            active.add(module)
            text = self.sources.get(module, self.source_map.get(module))
            require(text is not None, 'closed exact source imports')
            for child in project_imports(text):
                visit(child)
            active.remove(module)
            seen.add(module)
        visit(MODULE)
        require(seen == set(self.dependencies) | {MODULE}, 'exact 136-module consumer closure')
        self.report.update(verified_dependency_pairs=135, complete_source_closure_count=136,
                           source_preflight_passed=True, requested_endpoint_count=2)
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for relative in self.p['prepared_files']:
            out = self.output / 'frozen_packet' / relative
            out.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.packet_file(relative), out)
        self.save()

    def restore_dependencies(self):
        self.dependency_root = self.work / 'accepted_dependencies'
        self.dependency_root.mkdir()
        with tarfile.open(self.archive_path, 'r:gz') as tf:
            for member in tf:
                require(member.name in self.archive_members and member.isfile(), 'pinned original regular member')
                target = self.dependency_root / member.name
                target.parent.mkdir(parents=True, exist_ok=True)
                require(not target.exists(), 'never overwrite original accepted material')
                target.write_bytes(tf.extractfile(member).read())
        for member, data in self.extra_payload.items():
            target = self.dependency_root / member
            target.parent.mkdir(parents=True, exist_ok=True)
            require(not target.exists(), 'extra accepted pair never overwrites original inputs')
            target.write_bytes(data)
        self.object_root = self.dependency_root / 'objects'
        self.check_dependency_bytes()

    def verify_targets(self):
        # Lean and the official checker need one real namespace tree. New
        # sources and objects share this root with 135 previously accepted objects.
        candidate = self.object_root
        accepted_objects = {candidate / member.removeprefix('objects/')
                            for member in self.archive_members if member.startswith('objects/')}
        require(len(accepted_objects) == 135 and set(candidate.rglob('*.olean')) == accepted_objects,
                'exactly 135 accepted dependency objects before the sole new compilation')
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
        require(self.report['completed_modules'] == MODULES, 'the sole separation target independently completed')
        self.report.update(status='ONE_SEPARATION_TARGET_TWO_ENDPOINTS_PASSED',
                           phase='complete', all_target_endpoints_verified=True,
                           accepted_endpoint_count=2, dependency_bytes_unchanged=True)
        self.save()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--validate-only', action='store_true')
    args = parser.parse_args()
    gate = SeparationGate(args)
    try:
        if not args.validate_only:
            for signum in reviewed.NATIVE_STOP_SIGNALS:
                signal.signal(signum, reviewed.native_signal_handler)
        gate.preflight()
        if args.validate_only:
            gate.report.update(status='LOCAL_SOURCE_TRANSPORT_AND_PIN_SHAPE_ONLY_NO_NATIVE',
                               phase='complete', actual_three_dependency_receipts_verified=False)
        else:
            gate.release_and_dedup()
            gate.validate_fifth_acceptance()
            gate.reconstruct_archive()
            gate.validate_complete_closure()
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
