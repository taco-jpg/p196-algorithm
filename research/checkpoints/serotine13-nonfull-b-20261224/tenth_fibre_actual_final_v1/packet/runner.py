#!/usr/bin/env python3
"""Verify only the corrected final fibre adapter using5 accepted research objects.

Accepted P196 and research dependencies are restored by exact identity only.
The original failed aggregates remain unchanged; only explicitly passed
module subresults are reused. Each new target receives
strict compilation, same-object official replay, and a separate imported audit.
Preparation/identity modes start no compiler, checker, or network request.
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
from accepted_research import AcceptedResearch
from runtime_reuse import ArtifactRuntime, SafeRedirect, digest, file_sha, require, save_json


MODULES = ['P196Research13.BTenthFibreActual']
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


class Gate(ArtifactRuntime, AcceptedObjects, AcceptedResearch):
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
            'complete_certificate_verified': False, 'all_requested_module_gates_passed': False,
            'scope': self.p['scope']}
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
        require(self.p['schema'] == 'p196-r13-tenth-fibre-actual-final-v1', 'fixed final fibre adapter continuation schema')
        require([r['module'] for r in self.p['modules']] == MODULES and self.p['module_count'] == 1,
                'exact one corrected final adapter')
        require(self.p['resource_limits'] == LIMITS, 'original 8GiB/1200s single-process caps')
        require(self.p['toolchain'] == self.p['runtime']['toolchain'] == 'leanprover/lean4:v4.19.0',
                'exact Lean toolchain')
        require(self.p['allowed_axioms'] == ALLOWED and not any(self.p['claims'].values()),
                'only standard axioms and no premature wider acceptance claim')
        require(self.p['workflow_file'] == 'serotine13-tenth-fibre-independent.yml' and
                self.p['workflow_ref'] == 'refs/heads/research/serotine13-nonfull-b-verify-20261224',
                'same coordinated ref and distinct consumer workflow')
        for relative, expected in self.p['prepared_files'].items():
            require(file_sha(self.source_file(relative)) == expected, 'frozen packet input: ' + relative)
        self.sources = {}
        earlier, audited = set(), set()
        for row in self.p['modules']:
            module = row['module']
            raw = self.source_file(row['source_file']).read_bytes()
            require(len(raw) == row['source_bytes'] and digest(raw) == row['source_sha256'],
                    'exact frozen consumer source')
            source = raw.decode()
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b', source),
                    'no unchecked proof command')
            require(imports(source) == row['imports'] and
                    all(x in earlier for x in row['imports'] if x in MODULES), 'exact ordered consumer imports')
            require(row['namespace'] == NAMESPACES[module] and row['allowed_axioms'] == ALLOWED,
                    'exact namespace and permitted axiom scope')
            names = [NAMESPACES[module] + '.' + name for name in
                     re.findall(r'^theorem\s+([^\s:(]+)', source, re.M)]
            require(names == row['audited_endpoints'] and names and not audited.intersection(names),
                    'audit every public consumer theorem exactly once')
            require(row['compile_mode'] == 'fresh_compile', 'only the corrected final adapter is a native target')
            expected = 'import ' + module + '\n' + ''.join('#print axioms ' + name + '\n' for name in names)
            require(self.source_file(row['audit_file']).read_text() == expected, 'separate exact imported audit')
            self.sources[module] = source
            earlier.add(module)
            audited.update(names)
        require(len(audited) == 9, 'exact9 unchanged public endpoints of the final adapter')
        deps = self.p['dependencies']
        require(len(deps) == self.p['dependency_count'] == len({r['module'] for r in deps}) == 79,
                'exact79 accepted P196 dependencies')
        require(Counter(r['evidence'] for r in deps) == {'A6 original ledger': 25,
            'Gate12 original accepted report; exact source/object key reused': 54}, 'original accepted P196 scope')
        research = self.p['accepted_research_modules']
        require(len(research) == len({r['module'] for r in research}) == 5,
                'exact5 accepted research dependencies')
        require(Counter(r['artifact_label'] for r in research) == {
            'accepted_prefix_core': 2, 'accepted_bnine_control': 1, 'accepted_tenth_partial': 2},
                'only accepted Incoming/Ninth profiles, BNine, TenthProfiles, and Core')
        self.accepted_research_sources = {}
        for row in research:
            raw = self.source_file(row['source_file']).read_bytes()
            require(len(raw) == row['source_bytes'] and digest(raw) == row['source_sha256'],
                    'frozen accepted research source: ' + row['module'])
            self.accepted_research_sources[row['module']] = raw.decode()
        self.check_prior_failure()
        self.check_closure(use_restored=False)
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for relative in self.p['prepared_files']:
            target = self.output / 'frozen_packet' / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_file(relative), target)
        self.report.update(candidate_module_count=1, audited_declaration_count=9,
            accepted_research_dependency_count=5, preparation_hold=self.p['preparation_hold'])
        self.save()


    def check_closure(self, use_restored):
        dependencies = {row['module']: row for row in self.p['dependencies']}
        remaining, external, internal, research = list(MODULES), set(), set(), set()
        while remaining:
            module = remaining.pop()
            if module in self.sources:
                if module in internal:
                    continue
                internal.add(module)
                remaining.extend(imports(self.sources[module]))
            elif module in self.accepted_research_sources:
                if module in research:
                    continue
                research.add(module)
                remaining.extend(imports(self.accepted_research_sources[module]))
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
        require(internal == set(MODULES) and external == set(dependencies) and research == set(self.accepted_research_sources),
                'exact complete closure: one corrected adapter,79 accepted P196,5 accepted research')
        self.report['exact_transitive_dependency_count'] = len(external) + len(research)



    @staticmethod
    def parse_axioms_text(text):
        return parse_axioms(text)

    def check_prior_failure(self):
        pin = self.p['prior_failed_gate']
        report_raw = self.source_file('prior_failure/receipt.json').read_bytes()
        pins_raw = self.source_file('prior_failure/pins.json').read_bytes()
        original_runner = self.source_file('prior_failure/runner.py').read_bytes()
        require(digest(report_raw) == pin['receipt_sha256'] and
                digest(pins_raw) == pin['pins_sha256'] and
                digest(original_runner) == pin['runner_sha256'], 'exact prior failed controller evidence')
        report, old = json.loads(report_raw), json.loads(pins_raw)
        require(report['status'] == 'FAILED' and report['phase'] == pin['phase'] ==
                '03_P196Research13.BTenthFibreActual_compile', 'only the original failed final compile')
        require(report['workflow_commit'] == pin['source_commit'] and
                int(report['workflow_run']) == pin['run_id'] == 51664353056 and
                int(report['workflow_attempt']) == pin['run_attempt'] == 1,
                'exact original failed source/run/attempt')
        require(report['runner_sha256'] == pin['runner_sha256'] and
                report['pins_sha256'] == pin['pins_sha256'], 'original executed inputs')
        require(report['native_processes_started'] == 10 and
                all(report[k] == 3 for k in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']),
                'preserve all nine completed native stages and the failed tenth')
        require([r['module'] for r in old['modules']] == [
            'P196Research13.BDeltaOneTenthProfiles', 'P196Research13.BDeltaOneTenthClock',
            'P196Research13.BTenthFibreCore', 'P196Research13.BTenthFibreActual'],
            'exact original four-module inventory')
        require([r['module'] for r in report['modules']] == [r['module'] for r in old['modules']] and
                all(r['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
                    for r in report['modules'][:3]) and report['modules'][3]['status'] == 'STARTING',
                'only the final module remains unaccepted')
        require(old['modules'][3]['audited_endpoints'] == self.p['modules'][0]['audited_endpoints'] and
                old['modules'][3]['source_sha256'] == pin['failed_source_sha256'],
                'unchanged nine public endpoints and exact failed source')
        require(digest(self.source_file('prior_failure/BTenthFibreActual.lean.txt').read_bytes()) ==
                pin['failed_source_sha256'], 'preserved original failed Lean source')
        stages = report['steps']
        require(len(stages) == 10 and all(s['status'] == 'PASSED' and s['exit'] == 0 and
                not s['wall_timeout'] for s in stages[:9]), 'exact nine prior completed stages')
        failed = stages[9]
        require(failed['label'] == pin['phase'] and failed['status'] == 'FAILED' and
                failed['exit'] == 1 and not failed['wall_timeout'] and
                failed['limits'] == self.p['resource_limits'], 'actual prior failed Lean elaboration')
        require(digest(self.source_file('prior_failure/BTenthFibreActual_compile.log').read_bytes()) ==
                pin['failed_compile_log_sha256'] == failed['log_sha256'], 'exact actual error log')
        universe = self.p['accepted_dependency_universe']
        require(universe == old['dependencies'] and len(universe) ==
                len({r['module'] for r in universe}) == 91, 'exact historical metadata universe')
        by_name = {r['module']: r for r in universe}
        require(all(by_name.get(r['module']) == r for r in self.p['dependencies']),
                'current79 imports are exact historical accepted tuples')
        self.report['prior_failed_execution_preserved'] = {
            'run_id': pin['run_id'], 'aggregate_status': report['status'],
            'passed_module_count': 3, 'passed_native_stages': 9, 'failed_native_stages': 1,
            'native_stages_repeated': 0, 'historical_metadata_modules_not_all_restored': 91}

    def dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Frozen final-adapter packet held for coordinated review and release')
        require(os.environ.get('GITHUB_REF') == self.p['workflow_ref'], 'exact coordinated existing ref')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'no automatic repeated workflow attempts')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        previous = [run for run in runs['workflow_runs'] if run['id'] != current]
        pin = self.p['prior_failed_gate']
        require(len(previous) == 1 and previous[0]['id'] == pin['run_id'],
                'only the exact original completed failure may precede this continuation')
        run = previous[0]
        require(run['status'] == 'completed' and run['conclusion'] == 'failure' and
                run['head_sha'] == pin['source_commit'] and run['run_attempt'] == pin['run_attempt'],
                'do not duplicate any active, successful, or different prior run')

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
                self.report['native_processes_started'] == 3, 'all3 final-adapter native stages completed')
        require(all(file_sha((self.object_root / Path(*r['module'].split('.'))).with_suffix('.olean')) ==
                r['object_sha256'] for r in self.p['accepted_research_modules']),
                'all5 accepted research objects unchanged')
        require(file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                'unchanged official compiler and checker')
        self.report.update(status='TENTH_FIBRE_ACTUAL_FINAL_GATE_PASSED', phase='complete',
            complete_certificate_verified=False, tenth_history_consumers_verified=False,
            different_seed_fibre_controls_verified=True, control_actual196_membership_claimed=False,
            all_requested_module_gates_passed=True, canonical_whole_project_pass=False,
            dependency_replays=0, dependency_proof_compilations=0,
            dependent_actual196_history_verified=False, p196_proved_or_disproved=False)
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
            gate.restore_accepted_research()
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
