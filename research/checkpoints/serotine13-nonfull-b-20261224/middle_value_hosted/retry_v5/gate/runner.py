#!/usr/bin/env python3
"""Resume three exact-value and padded-middle targets after accepted FullWord.

All P196 imports are restored from exact original acceptance evidence.
No research dependency or pending six/eight-row theorem is imported. Each new
module receives strict compilation, same-object official replay, and its own
import-only public endpoint audit. Preparation starts no native proof process.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import subprocess
import sys
import time
import urllib.request

from accepted_objects import AcceptedObjects
from runtime_reuse import ArtifactRuntime, SafeRedirect, digest, file_sha, require, save_json


FULLWORD = 'P196Research13.BDeltaOneFullWord'
MODULES = ['P196Research13.' + name for name in [
    'BDeltaOneExactValue', 'BMiddleProjection', 'BMiddleActual']]
NAMESPACES = {module: module for module in MODULES}
ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']
LIMITS = {'address_space_bytes': 8589934592, 'cpu_seconds': 1200,
          'wall_seconds': 1200, 'kernel_processes': 1}


def utc_now():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds')


def imports(source):
    return re.findall(r'^import\s+([^\s]+)', source, re.M)


def parse_axioms(text):
    # Both outputs are produced by Lean 4.19; the bracket list may wrap.
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|"
                         r"does not depend on any axioms)")
    require(not pattern.sub('', text).strip(), 'unrecognized imported axiom audit output')
    findings = {}
    for match in pattern.finditer(text):
        require(match[1] not in findings, 'exactly one result per audited declaration')
        findings[match[1]] = [name.strip() for name in (match[2] or '').split(',')
                            if name.strip()]
    return findings


class Hold(RuntimeError):
    pass


class Gate(ArtifactRuntime, AcceptedObjects):
    def __init__(self, args):
        self.pins_path = Path(args.pins).resolve()
        self.source_root = self.pins_path.parent
        self.p = json.loads(self.pins_path.read_text())
        self.work, self.output = Path(args.work).resolve(), Path(args.output).resolve()
        require(self.work != self.output and self.source_root not in [self.work, self.output],
                'source, work, and evidence directories are distinct')
        self.work.mkdir(parents=True, exist_ok=True)
        self.output.mkdir(parents=True, exist_ok=True)
        require(not (self.output / 'receipt.json').exists(), 'do not overwrite prior gate evidence')
        self.identity_only = args.identity_only
        self.local = json.loads(Path(args.local_inputs).read_text()) if args.local_inputs else {}
        require(not self.local or self.identity_only, 'local archive inputs only for identity checks')
        self.opener = urllib.request.build_opener(SafeRedirect())
        self.base = 'https://api.github.com/repos/' + self.p['repository']
        self.report = {
            'schema': self.p['schema'], 'status': 'PREPARING', 'phase': 'source_preflight',
            'started_at_utc': utc_now(), 'workflow_commit': os.environ.get('GITHUB_SHA'),
            'workflow_run': os.environ.get('GITHUB_RUN_ID'),
            'workflow_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
            'runner_sha256': file_sha(__file__), 'pins_sha256': file_sha(self.pins_path),
            'prior_source_checkpoint': self.p['prior_source_checkpoint'],
            'claims': self.p['claims'], 'artifacts': {}, 'steps': [], 'modules': [],
            'native_processes_started': 0, 'canonical_whole_project_pass': False,
            'proof_module_compilations': 0, 'prior_compilations_reused': 0,
            'mathematical_module_replays': 0, 'imported_audit_compilations': 0,
            'all_requested_module_gates_passed': False, 'scope': self.p['scope']}
        self.save()

    def save(self):
        save_json(self.output / 'receipt.json', self.report)

    def source_file(self, relative):
        path = PurePosixPath(relative)
        require(not path.is_absolute() and '..' not in path.parts and '\\' not in relative,
                'regular packet-relative file')
        local = self.source_root / Path(*path.parts)
        require(local.is_file() and not local.is_symlink(), 'regular frozen input: ' + relative)
        return local

    def preflight(self):
        require(self.p['schema'] == 'p196-r13-middle-value-resume-v5', 'fixed three-target continuation schema')
        require([row['module'] for row in self.p['modules']] == MODULES and
                self.p['module_count'] == 3, 'exact three remaining targets in dependency order')
        require(self.p['resource_limits'] == LIMITS, '8GiB/1200s single-process native caps')
        require(self.p['toolchain'] == self.p['runtime']['toolchain'] ==
                'leanprover/lean4:v4.19.0', 'exact Lean toolchain')
        require(self.p['allowed_axioms'] == ALLOWED, 'only the three standard axioms')
        require(not any(self.p['claims'].values()), 'no broader theorem or repeated dependency claim')
        require(self.p['workflow_file'] == 'serotine13-middle-value-independent.yml' and
                self.p['workflow_ref'] == 'refs/heads/research/serotine13-nonfull-b-verify-20261224',
                'existing coordinated ref and separate workflow')
        for relative, expected in self.p['prepared_files'].items():
            require(file_sha(self.source_file(relative)) == expected, 'frozen packet: ' + relative)
        self.sources = {}
        earlier, endpoint_count, audited = set(), 0, set()
        for row in self.p['modules']:
            module = row['module']
            data = self.source_file(row['source_file']).read_bytes()
            require(len(data) == row['source_bytes'] and digest(data) == row['source_sha256'],
                    'exact frozen candidate: ' + module)
            source = data.decode()
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b',
                                  source), 'no unchecked proof command: ' + module)
            require(imports(source) == row['imports'], 'exact candidate imports: ' + module)
            require(all(name in earlier for name in row['imports'] if name in MODULES),
                    'new dependencies precede their consumer')
            require(row['namespace'] == NAMESPACES[module] and row['allowed_axioms'] == ALLOWED,
                    'exact namespace and standard-axiom scope')
            names = [NAMESPACES[module] + '.' + name for name in
                     re.findall(r'^theorem\s+([^\s:(]+)', source, re.M)]
            require(names == row['audited_endpoints'] and names and
                    not audited.intersection(names), 'every new public theorem audited once')
            require(row['compile_mode'] == 'fresh_compile', 'only three remaining targets receive compilation')
            expected_audit = 'import ' + module + '\n' + ''.join(
                '#print axioms ' + name + '\n' for name in names)
            require(self.source_file(row['audit_file']).read_text() == expected_audit,
                    'separate import-only public audit')
            self.sources[module] = source
            earlier.add(module)
            audited.update(names)
            endpoint_count += len(names)
        require(endpoint_count == 10, 'exactly 10 remaining public theorem audits')
        accepted = self.p['accepted_fullword']
        require(accepted['module'] == FULLWORD and len(accepted['audited_endpoints']) == 9,
                'only the already accepted FullWord dependency')
        source = self.source_file(accepted['source_file']).read_bytes()
        require(len(source) == accepted['source_bytes'] and digest(source) == accepted['source_sha256'],
                'exact accepted FullWord source')
        self.accepted_source = source.decode()
        dependencies = self.p['dependencies']
        require(len(dependencies) == self.p['dependency_count'] == 78 and
                len({row['module'] for row in dependencies}) == 78,
                '78 distinct accepted P196 modules')
        require(Counter(row['evidence'] for row in dependencies) == {
            'A6 original ledger': 26,
            'Gate12 original accepted report; exact source/object key reused': 52},
            'exact original A6/Gate12 acceptance scope')
        self.check_closure(use_restored=False)
        self.check_math_scope()
        self.check_prior_failure()
        self.check_latest_failure()
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for relative in self.p['prepared_files']:
            target = self.output / 'frozen_packet' / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_file(relative), target)
        self.report.update(candidate_module_count=3, audited_declaration_count=endpoint_count,
                           original_plan_module_count=4, original_plan_audited_declarations=19,
                           accepted_dependency_audited_declarations=9,
                           preparation_hold=self.p['preparation_hold'])
        self.save()

    def check_closure(self, use_restored):
        dependencies = {row['module']: row for row in self.p['dependencies']}
        remaining, external, internal, accepted = list(MODULES), set(), set(), set()
        while remaining:
            module = remaining.pop()
            if module in self.sources:
                if module in internal:
                    continue
                internal.add(module)
                remaining.extend(imports(self.sources[module]))
            elif module == FULLWORD:
                if module in accepted:
                    continue
                accepted.add(module)
                remaining.extend(imports(self.accepted_source))
            elif module.startswith('P196.'):
                if module in external:
                    continue
                external.add(module)
                require(module in dependencies, 'complete accepted closure: ' + module)
                if use_restored:
                    require(module in self.restored_sources, 'accepted source restored')
                    require([name for name in imports(self.restored_sources[module])
                             if name.startswith('P196.')] == dependencies[module]['imports'],
                            'restored project imports equal accepted metadata: ' + module)
                    remaining.extend(imports(self.restored_sources[module]))
                else:
                    remaining.extend(dependencies[module]['imports'])
            else:
                require(module in ['Std', 'Lean', 'Init'] or
                        module.startswith(('Std.', 'Lean.', 'Init.')), 'no unknown proof dependency')
        require(internal == set(MODULES) and external == set(dependencies) and accepted == {FULLWORD},
                'exact closure: three remaining targets, accepted FullWord, and 78 P196 imports')
        self.report['exact_transitive_dependency_count'] = len(external) + len(accepted)

    def check_math_scope(self):
        scope = self.p['scope']
        require(scope['actual_time'] == '0<t' and scope['exact_value_width'] == '2*m+9'
                and scope['exact_value_m'] == 'arbitrary Nat', 'exact-value hypothesis scope')
        require(scope['middle_width'] == '2*(m+4)+c' and scope['middle_length'] == '1<=c'
                and scope['middle_keeps_padded_original_digits'] is True
                and scope['canonical_middle_claimed'] is False, 'same padded original middle')
        require(scope['source_value'] == '(66*10^(m+2)+55)*(10^(m+5)+1)' and
                scope['successor_value'] == '121*(10^(m+2)+1)*(10^(m+5)+1)',
                'two explicit exact-value targets')
        require(scope['pending_six_or_eight_row_dependency'] is False and
                scope['source_namespace_correction_pending'] is False,
                'independent frozen corrected source scope')
        self.report['scope_preflight'] = {
            'new_modules': list(MODULES), 'pending_research_dependencies': [],
            'mathematical_statement_verified_by_python': False,
            'canonical_middle_claimed': False}

    def check_prior_failure(self):
        pin = self.p['prior_failed_gate']
        require(pin['run_id'] == 51658255092 and pin['artifact_id'] == 17797825844 and
                pin['source_commit'] == '18757325f6d48fb351a5b88f90d81775c3ea4960' and
                pin['expected_conclusion'] == 'failure' and pin['run_attempt'] == 1,
                'exact observed partial-pass execution')
        require(self.p['prior_source_checkpoint'] == self.p['latest_failed_gate']['source_commit'],
                'retain latest failed release ancestry')
        evidence = {}
        for name, row in pin['files'].items():
            data = self.source_file(row['packet_file']).read_bytes()
            require(len(data) == row['bytes'] and digest(data) == row['sha256'],
                    'exact original partial-pass evidence: ' + name)
            evidence[name] = data
        receipt, old_pins = json.loads(evidence['receipt']), json.loads(evidence['pins'])
        require(receipt['status'] == 'FAILED' and receipt['workflow_run'] == str(pin['run_id']) and
                receipt['workflow_commit'] == pin['source_commit'] and receipt['workflow_attempt'] == '1' and
                receipt['pins_sha256'] == digest(evidence['pins']) and
                receipt['runner_sha256'] == digest(evidence['runner']), 'genuine executed original inputs')
        require(receipt['native_processes_started'] == 4 and
                all(receipt[k] == 1 for k in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']) and
                receipt['prior_compilations_reused'] == 0 and
                receipt['all_requested_module_gates_passed'] is False and
                receipt['phase'] == '01_P196Research13.BDeltaOneExactValue_compile' and
                len(receipt['steps']) == 4 and len(receipt['modules']) == 2,
                'one fully accepted predecessor followed by the failed next compile')
        accepted, failed = receipt['modules']
        row = self.p['accepted_fullword']
        require(accepted['module'] == FULLWORD and accepted['status'] ==
                'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and accepted['same_object'] is True and
                accepted['source_sha256'] == row['source_sha256'] and
                all(accepted[k] == row['object_sha256'] for k in ['object_sha256_before_replay',
                    'object_sha256_after_replay', 'object_sha256_after_audit']),
                'same accepted FullWord object through all three original gates')
        require(evidence['accepted_source'].decode() == self.accepted_source,
                'unchanged accepted FullWord source')
        expected_audit = 'import ' + FULLWORD + '\n' + ''.join(
            '#print axioms ' + name + '\n' for name in row['audited_endpoints'])
        require(evidence['accepted_audit'].decode() == expected_audit and
                set(accepted['axioms']) == set(row['audited_endpoints']) and
                all(set(xs) <= set(ALLOWED) for xs in accepted['axioms'].values()),
                'all nine original FullWord imported endpoints use standard axioms')
        for index, phase in enumerate(['compile', 'replay', 'imported_audit']):
            step = receipt['steps'][index]
            require(step['label'] == '00_' + FULLWORD + '_' + phase and
                    step['status'] == 'PASSED' and step['exit'] == 0 and not step['wall_timeout'] and
                    step['limits'] == LIMITS and
                    step['log_sha256'] == digest(evidence['accepted_' + phase + '_log']),
                    'genuine original FullWord stage: ' + phase)
            command = step['command']
            if phase == 'replay':
                require(len(command) == 2 and Path(command[0]).name == 'lean4checker' and
                        command[1] == FULLWORD, 'original explicit same-object official replay')
            else:
                require(Path(command[0]).name == 'lean' and '-j1' in command and
                        '-DwarningAsError=true' in command, 'original strict Lean invocation')
                if phase == 'compile':
                    require('-o' in command and command[-1].endswith(
                        'P196Research13/BDeltaOneFullWord.lean'), 'original mathematical source compile')
                else:
                    require('-o' not in command and parse_axioms(
                        evidence['accepted_imported_audit_log'].decode()) == accepted['axioms'],
                        'original separate imported audit stdout')
        last = receipt['steps'][-1]
        require(failed['module'] == MODULES[0] and failed['status'] == 'STARTING' and
                failed.get('compile_status') is None and
                failed['source_sha256'] == digest(evidence['failed_source']) and
                last['label'] == receipt['phase'] and last['status'] == 'FAILED' and
                last['exit'] == 1 and not last['wall_timeout'] and
                last['log_sha256'] == digest(evidence['failed_compile_log']),
                'failed ExactValue proof is never treated as accepted')
        for key in ['runtime', 'dependencies', 'accepted_A6', 'accepted_Gate12', 'accepted_Gate5',
                    'resource_limits', 'allowed_axioms', 'scope', 'claims', 'workflow_file', 'workflow_ref']:
            require(self.p[key] == old_pins[key], 'unchanged original contract: ' + key)
        require([r['module'] for r in old_pins['modules']] == [FULLWORD] + MODULES,
                'retain exact original four-module plan')
        for key, value in old_pins['modules'][0].items():
            if key != 'compile_mode':
                require(row[key] == value, 'unchanged accepted dependency contract: ' + key)
        require(row['compile_mode'] == 'reuse_completed_gates', 'never recompile accepted FullWord')
        for index, target in enumerate(self.p['modules']):
            original = dict(old_pins['modules'][index + 1])
            if index == 0:
                require(original['source_sha256'] == digest(evidence['failed_source']),
                        'repair the exact source that failed')
                original.update(source_sha256=target['source_sha256'], source_bytes=target['source_bytes'])
            require(target == original, 'unchanged public statements, imports, audits, and other sources')
        before = '  rw [List.append_assoc,wordValue_append,wordValue_cons,Nat.zero_add]\n'
        after = ('  rw [List.append_assoc,wordValue_append,List.cons_append,List.nil_append,\n'
                 '    wordValue_cons,Nat.zero_add]\n')
        original = evidence['failed_source'].decode()
        tail = '    Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm]\n'
        repaired = original.replace(before, after).replace(
            tail, tail + '  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]\n')
        require(original.count(before) == 1 and original.count(tail) == 1 and
                self.sources[MODULES[0]] == repaired,
                'only the diagnosed append normalization and final distributivity rewrites')
        errors = [line for line in evidence['failed_compile_log'].decode().splitlines() if ': error:' in line]
        require(len(errors) == 1 and 'BDeltaOneExactValue.lean:37:41: error:' in errors[0] and
                "tactic 'rewrite' failed" in errors[0], 'exact observed rewrite diagnostic')
        earlier = self.p['earlier_failed_gate']
        require(earlier['run_id'] == 51656374315 and earlier['source_commit'] ==
                '60538690d0c052b5c61020a3c26cb74229bbe687' and earlier['run_attempt'] == 1 and
                receipt['prior_failure_binding']['run_id'] == earlier['run_id'] and
                receipt['prior_failure_binding']['artifact_download_verified'] is True,
                'original first failure remains preserved and attributed')
        self.original_partial_receipt = receipt
        self.report['prior_failure_binding'] = {'run_id': pin['run_id'],
            'source_commit': pin['source_commit'], 'artifact_id': pin['artifact_id'],
            'zip_sha256': pin['zip_sha256'], 'receipt_sha256': digest(evidence['receipt']),
            'original_aggregate_status': 'FAILED', 'accepted_target_modules': 1,
            'accepted_native_stages': 3, 'successful_native_stages_repeated': 0,
            'failed_target': MODULES[0], 'original_failure_preserved': True,
            'artifact_download_verified': False}

    def check_latest_failure(self):
        pin = self.p['latest_failed_gate']
        require(pin['run_id'] == 51660194376 and pin['artifact_id'] == 17798159549 and
                pin['source_commit'] == 'ac9e32c228049bc5d64b5288a720366ff8a63120' and
                pin['run_attempt'] == 1 and pin['expected_conclusion'] == 'failure',
                'exact observed arithmetic failure after accepted dependency reuse')
        evidence = {}
        for name, row in pin['files'].items():
            data = self.source_file(row['packet_file']).read_bytes()
            require(len(data) == row['bytes'] and digest(data) == row['sha256'],
                    'exact latest failure evidence: ' + name)
            evidence[name] = data
        receipt, old_pins = json.loads(evidence['receipt']), json.loads(evidence['pins'])
        require(receipt['status'] == 'FAILED' and receipt['workflow_run'] == str(pin['run_id']) and
                receipt['workflow_commit'] == pin['source_commit'] and receipt['workflow_attempt'] == '1' and
                receipt['pins_sha256'] == digest(evidence['pins']) and
                receipt['runner_sha256'] == digest(evidence['runner']), 'original arithmetic-failure execution')
        require(receipt['native_processes_started'] == 1 and
                all(receipt[k] == 0 for k in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']) and
                receipt['prior_compilations_reused'] == 1 and
                receipt['accepted_fullword_native_stages_repeated'] == 0 and
                receipt['all_requested_module_gates_passed'] is False and
                receipt['phase'] == '00_P196Research13.BDeltaOneExactValue_compile' and
                len(receipt['steps']) == len(receipt['modules']) == 1,
                'no remaining target passed and accepted FullWord was never rerun')
        accepted = receipt['accepted_fullword']
        require(accepted['status'] == 'PRIOR_COMPILE_REPLAY_IMPORTED_AUDIT_REUSED' and
                accepted['new_native_stages'] == 0 and accepted['object_sha256'] ==
                self.p['accepted_fullword']['object_sha256'] and accepted['source_sha256'] ==
                self.p['accepted_fullword']['source_sha256'], 'unchanged accepted FullWord attribution')
        step, module = receipt['steps'][0], receipt['modules'][0]
        require(step['label'] == receipt['phase'] and step['status'] == 'FAILED' and
                step['exit'] == 1 and not step['wall_timeout'] and step['limits'] == LIMITS and
                step['log_sha256'] == digest(evidence['compile_log']) and
                module['module'] == MODULES[0] and module['status'] == 'STARTING' and
                module.get('compile_status') is None and
                module['source_sha256'] == digest(evidence['source']), 'genuine failed compile only')
        for key in ['runtime', 'dependencies', 'accepted_A6', 'accepted_Gate12', 'accepted_Gate5',
                    'accepted_fullword', 'prior_failed_gate', 'earlier_failed_gate', 'resource_limits',
                    'allowed_axioms', 'scope', 'claims', 'workflow_file', 'workflow_ref']:
            require(self.p[key] == old_pins[key], 'unchanged v4 contract: ' + key)
        require([r['module'] for r in old_pins['modules']] == MODULES, 'same remaining three targets')
        for index, target in enumerate(self.p['modules']):
            original = dict(old_pins['modules'][index])
            if index == 0:
                require(original['source_sha256'] == digest(evidence['source']), 'exact source to repair')
                original.update(source_sha256=target['source_sha256'], source_bytes=target['source_bytes'])
            require(target == original, 'all public statements, imports, audits, and other sources unchanged')
        source = evidence['source'].decode()
        tail = '    Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm]\n'
        require(source.count(tail) == 1 and self.sources[MODULES[0]] == source.replace(
            tail, tail + '  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]\n'),
            'only close the displayed distributivity and associativity goal')
        errors = [s for s in evidence['compile_log'].decode().splitlines() if ': error:' in s]
        require(len(errors) == 1 and errors[0].endswith(
            'BDeltaOneExactValue.lean:36:75: error: unsolved goals'), 'actual remaining arithmetic diagnostic')
        self.report['latest_failure_binding'] = {'run_id': pin['run_id'],
            'source_commit': pin['source_commit'], 'artifact_id': pin['artifact_id'],
            'zip_sha256': pin['zip_sha256'], 'original_status': 'FAILED',
            'receipt_sha256': digest(evidence['receipt']), 'new_target_stages_accepted': 0,
            'accepted_fullword_native_stages_repeated': 0, 'artifact_download_verified': False}

    def dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Frozen continuation held for coordinated review and release')
        require(os.environ.get('GITHUB_REF') == self.p['workflow_ref'], 'exact coordinated existing ref')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'no automatic repeated workflow attempts')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        previous = [run for run in runs['workflow_runs'] if run['id'] != current]
        known = {p['run_id']: p for p in [self.p['prior_failed_gate'], self.p['earlier_failed_gate'],
                                        self.p['latest_failed_gate']]}
        if len(previous) != 3 or {r['id'] for r in previous} != set(known):
            raise Hold('An additional or unknown execution requires a reviewed stage-preserving continuation')
        for run in previous:
            pin = known[run['id']]
            require(run['status'] == 'completed' and run['conclusion'] == 'failure' and
                    run['head_sha'] == pin['source_commit'] and run['run_attempt'] == 1,
                    'only the three exact completed failures are superseded')
        latest = self.p['latest_failed_gate']
        with self.open_zip(self.download('latest_failed_gate', latest)) as archive:
            for name, row in latest['files'].items():
                require(archive.read(row['artifact_path']) == self.source_file(row['packet_file']).read_bytes(),
                        'latest failure equals original GitHub artifact bytes: ' + name)
        self.report['latest_failure_binding']['artifact_download_verified'] = True
        pin = self.p['prior_failed_gate']
        self.prior_archive_path = self.download('prior_failed_gate', pin)
        with self.open_zip(self.prior_archive_path) as archive:
            for name, row in pin['files'].items():
                require(archive.read(row['artifact_path']) == self.source_file(row['packet_file']).read_bytes(),
                        'preserved evidence equals original GitHub artifact bytes: ' + name)
        self.report['prior_failure_binding']['artifact_download_verified'] = True
        self.save()

    def restore_accepted_fullword(self):
        self.report['phase'] = 'accepted_fullword_identity_only'
        self.save()
        pin, row = self.p['prior_failed_gate'], self.p['accepted_fullword']
        path = self.prior_archive_path if not self.identity_only else self.artifact_path('prior_failed_gate', pin)
        with self.open_zip(path) as archive:
            require(sorted(n for n in archive.namelist() if n.startswith('candidate_objects/') and
                    n.endswith('.olean')) == [row['object_file_in_artifact']],
                    'only the accepted FullWord candidate object is restored')
            obj = archive.read(row['object_file_in_artifact'])
            require(len(obj) == row['object_bytes'] and digest(obj) == row['object_sha256'],
                    'exact accepted FullWord object bytes')
            for name, identity in pin['files'].items():
                require(archive.read(identity['artifact_path']) ==
                        self.source_file(identity['packet_file']).read_bytes(), 'original evidence: ' + name)
        destination = self.object_root / Path(*FULLWORD.split('.'))
        destination.parent.mkdir(parents=True, exist_ok=True)
        require(not destination.with_suffix('.lean').exists() and
                not destination.with_suffix('.olean').exists(), 'no accepted research namespace shadow')
        destination.with_suffix('.lean').write_text(self.accepted_source)
        destination.with_suffix('.olean').write_bytes(obj)
        saved = self.output / 'candidate_objects' / Path(*FULLWORD.split('.'))
        saved.parent.mkdir(parents=True, exist_ok=True)
        saved.with_suffix('.olean').write_bytes(obj)
        original = self.output / 'original_candidate_evidence'
        original.mkdir()
        for identity in pin['files'].values():
            target = original / identity['artifact_path']
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(self.source_file(identity['packet_file']).read_bytes())
        self.report['accepted_fullword'] = {'status': 'PRIOR_COMPILE_REPLAY_IMPORTED_AUDIT_REUSED',
            'module': FULLWORD, 'source_sha256': row['source_sha256'],
            'object_sha256': row['object_sha256'], 'original_run_id': pin['run_id'],
            'original_source_commit': pin['source_commit'], 'original_artifact_id': pin['artifact_id'],
            'original_aggregate_status': 'FAILED', 'original_aggregate_failure_preserved': True,
            'original_module_state': self.original_partial_receipt['modules'][0],
            'original_steps': self.original_partial_receipt['steps'][:3], 'new_native_stages': 0}
        self.report['prior_compilations_reused'] = 1
        self.report['accepted_fullword_native_stages_repeated'] = 0
        self.save()

    def artifact_path(self, label, pin):
        if self.identity_only:
            require(label in self.local, 'explicit local archive for identity-only mode')
            path = Path(self.local[label]).resolve()
            require(file_sha(path) == pin['zip_sha256'], 'local exact archive identity: ' + label)
            self.report['artifacts'][label] = {'mode': 'LOCAL_BYTE_IDENTITY_ONLY',
                'artifact_id': pin['artifact_id'], 'run_id': pin['run_id'],
                'zip_sha256': pin['zip_sha256'], 'bytes': path.stat().st_size}
            self.save()
            return path
        return self.download(label, pin)

    def run_native(self, label, command, cwd, env):
        limits = self.p['resource_limits']
        def set_limits():
            resource.setrlimit(resource.RLIMIT_AS, (limits['address_space_bytes'],) * 2)
            resource.setrlimit(resource.RLIMIT_CPU, (limits['cpu_seconds'],) * 2)
        step = {'label': label, 'command': command, 'status': 'STARTING', 'limits': limits,
            'requested_at_utc': utc_now(), 'cwd': str(Path(cwd).resolve()),
            'environment': {key: env[key] for key in ['LEAN_PATH', 'LEAN_SYSROOT',
                'LEAN_NUM_THREADS', 'KERNEL_REPLAY_JOBS', 'KERNEL_REPLAY_BATCH_SIZE']}}
        self.report['steps'].append(step)
        self.report.update(status='RUNNING', phase=label)
        self.save()
        log = self.output / 'logs' / (label + '.log')
        log.parent.mkdir(exist_ok=True)
        require(not log.exists(), 'never overwrite a native verification log')
        started = last_save = time.monotonic()
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        peak, timeout = 0, False
        with log.open('w') as output:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                stderr=subprocess.STDOUT, preexec_fn=set_limits)
            step.update(status='RUNNING', started_at_utc=utc_now(), pid=process.pid)
            self.report['native_processes_started'] += 1
            self.save()
            while process.poll() is None:
                try:
                    status = Path('/proc/' + str(process.pid) + '/status').read_text()
                    rss = re.search(r'^VmRSS:\s+(\d+)\s+kB$', status, re.M)
                    if rss:
                        peak = max(peak, int(rss[1]))
                except FileNotFoundError:
                    pass
                now = time.monotonic()
                if now - started > limits['wall_seconds']:
                    timeout = True
                    process.kill()
                    break
                if now - last_save >= 5:
                    step.update(elapsed_seconds=now - started, sampled_peak_rss_kib=peak)
                    self.save()
                    last_save = now
                time.sleep(0.25)
            code = process.wait()
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        step.update(status='PASSED' if code == 0 and not timeout else 'FAILED', exit=code,
            finished_at_utc=utc_now(), wall_timeout=timeout, seconds=time.monotonic() - started,
            sampled_peak_rss_kib=peak, log_sha256=file_sha(log),
            cpu_user_seconds=after.ru_utime-before.ru_utime,
            cpu_system_seconds=after.ru_stime-before.ru_stime)
        self.save()
        if code != 0 or timeout:
            print(log.read_text(), file=sys.stderr, flush=True)
        require(code == 0 and not timeout, label + ': actual native process did not pass')
        return log

    def verify_candidates(self):
        # New modules and all accepted imports share one complete directory tree.
        # There is no second partial P196/P196Research13 namespace in LEAN_PATH.
        self.new_root = self.object_root
        audits = self.work / 'imported_audits'
        audits.mkdir()
        saved = self.output / 'candidate_objects'
        saved.mkdir(exist_ok=True)
        env = os.environ.copy()
        env.pop('GITHUB_TOKEN', None)
        env.update(LEAN_PATH=str(self.object_root), LEAN_SYSROOT=str(self.sysroot),
                   LEAN_NUM_THREADS='1', KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1')
        env['PATH'] = str(self.sysroot / 'bin') + ':' + env['PATH']
        lean = str(self.sysroot / 'bin/lean')
        for index, row in enumerate(self.p['modules']):
            module = row['module']
            source = (self.new_root / Path(*module.split('.'))).with_suffix('.lean')
            source.parent.mkdir(parents=True, exist_ok=True)
            require(not source.exists(), 'no overwrite of any accepted source')
            source.write_text(self.sources[module])
            obj = source.with_suffix('.olean')
            require(not obj.exists(), 'one new object per target')
            state = {'module': module, 'source_sha256': row['source_sha256'],
                     'compile_mode': 'fresh_compile', 'status': 'STARTING'}
            self.report['modules'].append(state)
            self.save()
            label = str(index).zfill(2) + '_' + module
            self.run_native(label + '_compile', [lean, '-j1', '-DwarningAsError=true',
                '--root=' + str(self.new_root), '-o', str(obj), str(source)], self.new_root, env)
            self.report['proof_module_compilations'] += 1
            state['compile_status'] = 'FRESH_COMPILE_PASSED'
            require(obj.is_file() and not obj.is_symlink(), 'regular actual compiler output')
            require(file_sha(source) == row['source_sha256'], 'frozen source after compilation')
            object_hash = file_sha(obj)
            state['object_sha256_before_replay'] = object_hash
            saved_object = saved / obj.relative_to(self.new_root)
            saved_object.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(obj, saved_object)
            self.save()
            matches = [candidate for candidate in self.new_root.rglob('*.olean') if
                '.'.join(candidate.relative_to(self.new_root).with_suffix('').parts) == module or
                '.'.join(candidate.relative_to(self.new_root).with_suffix('').parts).startswith(module + '.')]
            require(matches == [obj], 'one explicit nonempty official checker target')
            command = [str(self.checker), module]
            require(len(command) == 2 and command[1] == module, 'exact sole-argument replay command')
            self.run_native(label + '_replay', command, self.new_root, env)
            require(file_sha(obj) == object_hash, 'same object after official replay')
            state['object_sha256_after_replay'] = object_hash
            self.report['mathematical_module_replays'] += 1
            audit = audits / (module.replace('.', '_') + 'ImportedAudit.lean')
            audit.write_bytes(self.source_file(row['audit_file']).read_bytes())
            log = self.run_native(label + '_imported_audit',
                [lean, '-j1', '-DwarningAsError=true', '--root=' + str(audits), str(audit)], audits, env)
            findings = parse_axioms(log.read_text())
            require(set(findings) == set(row['audited_endpoints']), 'all exact public endpoints audited')
            require(all(set(xs) <= set(ALLOWED) for xs in findings.values()), 'only standard axioms')
            self.report['imported_audit_compilations'] += 1
            require(file_sha(source) == row['source_sha256'] and file_sha(obj) == object_hash,
                    'same source/object through all three required stages')
            state.update(status='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED',
                         object_sha256_after_audit=object_hash, axioms=findings, same_object=True)
            self.save()
        require(self.report['proof_module_compilations'] == 3 and
                self.report['mathematical_module_replays'] == 3 and
                self.report['imported_audit_compilations'] == 3 and
                self.report['native_processes_started'] == 9 and
                self.report['prior_compilations_reused'] == 1, 'nine new stages and one accepted dependency reused')
        accepted = self.p['accepted_fullword']
        accepted_path = self.object_root / Path(*FULLWORD.split('.'))
        require(file_sha(accepted_path.with_suffix('.lean')) == accepted['source_sha256'] and
                file_sha(accepted_path.with_suffix('.olean')) == accepted['object_sha256'],
                'accepted FullWord remains byte-identical through the three new targets')
        require(file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                'unchanged official compiler and checker')
        self.report.update(status='INDEPENDENT_MIDDLE_VALUE_GATES_PASSED', phase='complete',
            all_requested_module_gates_passed=True, canonical_whole_project_pass=False,
            dependency_replays=0, dependency_proof_compilations=0,
            actual196_middle_contract_verified=True, actual196_exact_values_verified=True,
            six_or_eight_row_history_verified=False, p196_proved_or_disproved=False)
        self.save()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', required=True)
    parser.add_argument('--output', required=True)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--validate-only', action='store_true')
    modes.add_argument('--identity-only', action='store_true')
    parser.add_argument('--local-inputs')
    args = parser.parse_args()
    gate = Gate(args)
    try:
        gate.preflight()
        if args.validate_only:
            gate.report.update(status='SOURCE_PREFLIGHT_ONLY_NO_NATIVE', phase='complete')
        else:
            if not args.identity_only:
                gate.dedup()
            gate.restore_p196()
            gate.restore_accepted_fullword()
            gate.check_closure(use_restored=True)
            if args.identity_only:
                gate.report.update(status='LOCAL_BYTE_IDENTITY_ONLY_NO_NATIVE', phase='complete')
            else:
                gate.restore_runtime()
                gate.verify_candidates()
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
