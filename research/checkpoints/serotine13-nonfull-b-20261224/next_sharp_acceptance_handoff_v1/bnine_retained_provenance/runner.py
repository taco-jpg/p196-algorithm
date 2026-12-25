#!/usr/bin/env python3
"""Verify the single corrected BNineClockControl module and 16 public endpoints.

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


MODULES = ['P196Research13.BNineClockControl']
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
        require(self.p['schema'] == 'p196-r13-nine-control-retry-v1', 'fixed independent schema')
        require([row['module'] for row in self.p['modules']] == MODULES and
                self.p['module_count'] == 1, 'exact one corrected target')
        require(self.p['resource_limits'] == LIMITS, '8GiB/1200s single-process native caps')
        require(self.p['toolchain'] == self.p['runtime']['toolchain'] ==
                'leanprover/lean4:v4.19.0', 'exact Lean toolchain')
        require(self.p['allowed_axioms'] == ALLOWED, 'only the three standard axioms')
        require(not any(self.p['claims'].values()), 'no broader theorem or repeated dependency claim')
        require(self.p['workflow_file'] == 'serotine13-eight-clock-independent.yml' and
                self.p['workflow_ref'] == 'refs/heads/research/serotine13-nonfull-b-verify-20261224',
                'existing coordinated ref and existing eight-clock workflow')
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
            require(row['compile_mode'] == 'fresh_compile', 'single corrected target receives fresh compilation')
            expected_audit = 'import ' + module + '\n' + ''.join(
                '#print axioms ' + name + '\n' for name in names)
            require(self.source_file(row['audit_file']).read_text() == expected_audit,
                    'separate import-only public audit')
            self.sources[module] = source
            earlier.add(module)
            audited.update(names)
            endpoint_count += len(names)
        require(endpoint_count == 16, 'exactly 16 public theorem audits')
        dependencies = self.p['dependencies']
        require(len(dependencies) == self.p['dependency_count'] == 79 and
                len({row['module'] for row in dependencies}) == 79,
                '79 distinct accepted old P196 modules')
        require(Counter(row['evidence'] for row in dependencies) == {
            'A6 original ledger': 25,
            'Gate12 original accepted report; exact source/object key reused': 54},
            'exact original A6/Gate12 acceptance scope')
        self.check_closure(use_restored=False)
        self.check_math_scope()
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for relative in self.p['prepared_files']:
            target = self.output / 'frozen_packet' / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_file(relative), target)
        self.report.update(candidate_module_count=1, audited_declaration_count=endpoint_count,
                           preparation_hold=self.p['preparation_hold'])
        self.save()

    def check_closure(self, use_restored):
        dependencies = {row['module']: row for row in self.p['dependencies']}
        remaining, external, internal = list(MODULES), set(), set()
        while remaining:
            module = remaining.pop()
            if module in self.sources:
                if module in internal:
                    continue
                internal.add(module)
                remaining.extend(imports(self.sources[module]))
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
        require(internal == set(MODULES) and external == set(dependencies),
                'exact complete closure: one corrected module and 79 accepted old P196 imports')
        self.report['exact_transitive_dependency_count'] = len(external)

    def check_math_scope(self):
        scope = self.p['scope']
        require(scope == {
            'seed': '3391995599996000070007', 'original_seed': '9391995599996000070001',
            'widths': [22,23,23,23,23,24,25,25,25,25,26],
            'clock': [1,0,0,0,1,1,0,0,0,1], 'first_palindrome_step': 10,
            'current_parameter_m': 8, 'mod9_phase_shift': 2,
            'actual196_membership_claimed': False, 'new_second_branch_included': False,
            'prior_passed_modules_repeated': 0}, 'exact different-seed control scope')
        prior = self.p['prior_failed_execution']
        require(prior['run_id'] == 51655665929 and prior['run_attempt'] == 1 and
                prior['source_commit'] == '952b59a91063237b2866ad895f769c2faa11fb11',
                'sole known failed execution')
        receipt = json.loads(self.source_file(prior['receipt_file']).read_text())
        require(file_sha(self.source_file(prior['receipt_file'])) == prior['receipt_sha256'] and
                file_sha(self.source_file(prior['compile_log_file'])) == prior['compile_log_sha256'],
                'exact original failed receipt and diagnostic')
        require(receipt['status'] == 'FAILED' and receipt['phase'] ==
                '04_P196Research13.BNineClockControl_compile' and
                str(receipt['workflow_run']) == str(prior['run_id']) and
                str(receipt['workflow_attempt']) == str(prior['run_attempt']) and
                receipt['workflow_commit'] == prior['source_commit'], 'bound original failure')
        require(receipt['native_processes_started'] == 13 and
                receipt['proof_module_compilations'] ==
                receipt['mathematical_module_replays'] ==
                receipt['imported_audit_compilations'] == 4, 'four old passed gates, then compile failure')
        passed = receipt['modules'][:-1]
        require([row['module'] for row in passed] == prior['passed_modules_not_repeated'] and
                len(passed) == 4 and all(row['status'] ==
                'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and row['same_object'] is True
                for row in passed), 'retain four original accepted results without repeating them')
        failed = receipt['modules'][-1]
        require(failed['module'] == MODULES[0] and failed['status'] == 'STARTING' and
                failed['source_sha256'] == prior['original_source_sha256'] and
                failed.get('compile_status') is None, 'no accepted object for the failed target')
        step = receipt['steps'][-1]
        require(step['label'] == receipt['phase'] and step['exit'] == 1 and
                step['status'] == 'FAILED' and not step['wall_timeout'] and
                step['log_sha256'] == prior['compile_log_sha256'], 'exact failed strict-compile stage')
        old = self.source_file(prior['original_source_file']).read_text()
        require(digest(old.encode()) == prior['original_source_sha256'], 'original failed source preserved')
        before = '  have hd := all_canonical ⟨k.val + 1,by omega⟩\n'
        after = ('  have hd : Canonical (orbit seed (k.val + 1)) (digitAt (k.val + 1))\n'
                 '      (widths.getD (k.val + 1) 0) := all_canonical ⟨k.val + 1,by omega⟩\n')
        require(old.count(before) == 1 and self.sources[MODULES[0]] == old.replace(before, after),
                'only the diagnosed successor-witness type repair')
        self.report['scope_preflight'] = {
            'new_modules': list(MODULES), 'pending_research_dependencies': [],
            'mathematical_statement_verified_by_python': False,
            'actual196_membership_claimed': False, 'prior_passed_modules_repeated': 0,
            'prior_failure_run_id': prior['run_id']}

    def dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Frozen independent packet held for coordinated review and release')
        require(os.environ.get('GITHUB_REF') == self.p['workflow_ref'], 'exact coordinated existing ref')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'no automatic repeated workflow attempts')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        previous = [run for run in runs['workflow_runs'] if run['id'] != current]
        prior = self.p['prior_failed_execution']
        if {run['id'] for run in previous} != {prior['run_id']}:
            raise Hold('Unexpected earlier execution; preserve its stages before a new reviewed continuation')
        known = previous[0]
        require(known['head_sha'] == prior['source_commit'] and known['run_attempt'] == 1 and
                known['status'] == 'completed' and known['conclusion'] == 'failure',
                'only the exact diagnosed failed predecessor is exempted')
        self.report['dedup_prior_failed_run'] = prior['run_id']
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
        saved.mkdir()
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
        require(self.report['proof_module_compilations'] == 1 and
                self.report['mathematical_module_replays'] == 1 and
                self.report['imported_audit_compilations'] == 1 and
                self.report['native_processes_started'] == 3, 'all three requested native stages completed')
        require(file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                'unchanged official compiler and checker')
        self.report.update(status='BNINE_CONTROL_CORRECTED_GATE_PASSED', phase='complete',
            all_requested_module_gates_passed=True, canonical_whole_project_pass=False,
            dependency_replays=0, dependency_proof_compilations=0,
            different_seed_control_verified=True, actual196_membership_verified=False,
            repeated_prior_passed_modules=0, p196_proved_or_disproved=False)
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
