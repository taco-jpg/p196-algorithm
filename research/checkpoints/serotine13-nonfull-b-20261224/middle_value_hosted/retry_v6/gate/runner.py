#!/usr/bin/env python3
"""Verify the final actual196 padded-middle contract using two accepted research objects.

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


MODULES = ['P196Research13.BMiddleActual']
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
        require(self.p['schema'] == 'p196-r13-middle-actual-final-v6', 'fixed final-one-consumer continuation schema')
        require([r['module'] for r in self.p['modules']] == MODULES and self.p['module_count'] == 1,
                'only the final actual middle contract')
        require(self.p['resource_limits'] == LIMITS, 'original 8GiB/1200s single-process caps')
        require(self.p['toolchain'] == self.p['runtime']['toolchain'] == 'leanprover/lean4:v4.19.0',
                'exact Lean toolchain')
        require(self.p['allowed_axioms'] == ALLOWED and not any(self.p['claims'].values()),
                'only standard axioms and no premature wider acceptance claim')
        require(self.p['workflow_file'] == 'serotine13-middle-value-independent.yml' and
                self.p['workflow_ref'] == 'refs/heads/research/serotine13-nonfull-b-verify-20261224',
                'same coordinated ref and original middle workflow')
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
            require(row['compile_mode'] == 'fresh_compile', 'only one remaining mathematical target')
            expected = 'import ' + module + '\n' + ''.join('#print axioms ' + name + '\n' for name in names)
            require(self.source_file(row['audit_file']).read_text() == expected, 'separate exact imported audit')
            self.sources[module] = source
            earlier.add(module)
            audited.update(names)
        require(len(audited) == 1, 'the exact remaining public endpoint')
        deps = self.p['dependencies']
        require(len(deps) == self.p['dependency_count'] == len({r['module'] for r in deps}) == 78,
                'exact78 accepted P196 dependencies')
        require(Counter(r['evidence'] for r in deps) == {'A6 original ledger': 26,
            'Gate12 original accepted report; exact source/object key reused': 52}, 'original accepted P196 scope')
        research = self.p['accepted_research_modules']
        require(len(research) == len({r['module'] for r in research}) == 2,
                'exact two accepted research dependencies')
        require(Counter(r['artifact_label'] for r in research) == {
            'accepted_fullword': 1, 'accepted_middle_projection': 1},
                'only accepted FullWord and accepted MiddleProjection')
        self.accepted_research_sources = {}
        for row in research:
            raw = self.source_file(row['source_file']).read_bytes()
            require(len(raw) == row['source_bytes'] and digest(raw) == row['source_sha256'],
                    'frozen accepted research source: ' + row['module'])
            self.accepted_research_sources[row['module']] = raw.decode()
        self.check_closure(use_restored=False)
        self.check_latest_failure()
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for relative in self.p['prepared_files']:
            target = self.output / 'frozen_packet' / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_file(relative), target)
        self.report.update(candidate_module_count=1, audited_declaration_count=1,
            accepted_research_dependency_count=2, preparation_hold=self.p['preparation_hold'])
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
                'exact closure: one new,78 accepted P196,two accepted research')
        self.report['exact_transitive_dependency_count'] = len(external) + len(research)



    def check_latest_failure(self):
        pin = self.p['latest_failed_gate']
        require(pin['run_id'] == 51662260380 and pin['artifact_id'] == 17798782439 and
                pin['source_commit'] == '647967ad8ad10ddb6d415e3f2d96103f3941818a' and
                pin['expected_conclusion'] == 'failure' and pin['run_attempt'] == 1,
                'exact original final-wrapper failure')
        evidence = {}
        for name, row in pin['files'].items():
            data = self.source_file(row['packet_file']).read_bytes()
            require(len(data) == row['bytes'] and digest(data) == row['sha256'],
                    'genuine retained final-failure evidence: ' + name)
            evidence[name] = data
        report, old_pins = json.loads(evidence['receipt']), json.loads(evidence['pins'])
        require(report['status'] == 'FAILED' and report['workflow_run'] == str(pin['run_id']) and
                report['workflow_commit'] == pin['source_commit'] and report['workflow_attempt'] == '1' and
                report['pins_sha256'] == digest(evidence['pins']) and
                report['runner_sha256'] == digest(evidence['runner']), 'genuine original executed inputs')
        require(report['native_processes_started'] == 7 and len(report['steps']) == 7 and
                report['proof_module_compilations'] == report['mathematical_module_replays'] ==
                report['imported_audit_compilations'] == 2 and
                report['all_requested_module_gates_passed'] is False and
                report['accepted_fullword_native_stages_repeated'] == 0,
                'retain two accepted subresults and the failed aggregate')
        require([r['module'] for r in report['modules']] == [
                'P196Research13.BDeltaOneExactValue', 'P196Research13.BMiddleProjection', MODULES[0]] and
                all(r['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' for r in report['modules'][:2]),
                'the two completed modules are excluded from all new native stages')
        failed = report['steps'][-1]
        require(failed['label'] == '02_' + MODULES[0] + '_compile' and failed['exit'] == 1 and
                failed['status'] == 'FAILED' and not failed['wall_timeout'] and
                failed['log_sha256'] == digest(evidence['compile_log']) and
                report['modules'][-1]['status'] == 'STARTING' and
                report['modules'][-1]['source_sha256'] == digest(evidence['source']),
                'the final wrapper has no accepted object')
        require("unexpected identifier; expected '}'" in evidence['compile_log'].decode(),
                'the observed record parser diagnostic')
        for key in ['runtime', 'dependencies', 'accepted_A6', 'accepted_Gate12', 'accepted_Gate5',
                    'resource_limits', 'toolchain', 'allowed_axioms', 'scope', 'claims',
                    'workflow_file', 'workflow_ref']:
            require(self.p[key] == old_pins[key], 'unchanged original contract: ' + key)
        old_target = dict(old_pins['modules'][-1])
        old_target.update(source_sha256=self.p['modules'][0]['source_sha256'],
                          source_bytes=self.p['modules'][0]['source_bytes'])
        require(old_target == self.p['modules'][0], 'same final theorem, imports and public audit')
        old = evidence['source'].decode()
        before = """  refine ⟨{ source := e, canonical_source := he, full_carry := hce,
    source_prefix := hS, full_join := hcols, left_boundary := hleft,
    right_boundary := hright', middle_carry := hcore, middle_width := hwidth,
    same_middle_input := ?_, middle_join := ?_ }⟩"""
        after = """  refine ⟨{
    source := e
    canonical_source := he
    full_carry := hce
    source_prefix := hS
    full_join := hcols
    left_boundary := hleft
    right_boundary := hright'
    middle_carry := hcore
    middle_width := hwidth
    same_middle_input := ?_
    middle_join := ?_
  }⟩"""
        require(old.count(before) == 1 and self.sources[MODULES[0]] == old.replace(before, after),
                'only align the eleven existing record fields; all proof terms stay unchanged')
        accepted_pin = self.p['accepted_research_artifacts']['accepted_middle_projection']
        require(all(accepted_pin[k] == pin[k] for k in ['run_id', 'artifact_id', 'source_commit',
                'zip_sha256', 'run_attempt', 'expected_conclusion']) and
                accepted_pin['receipt_sha256'] == digest(evidence['receipt']) and
                accepted_pin['pins_sha256'] == digest(evidence['pins']) and
                accepted_pin['runner_sha256'] == digest(evidence['runner']),
                'accepted projection and failed wrapper share the exact original artifact')
        self.report['latest_failure_binding'] = {'run_id': pin['run_id'],
            'source_commit': pin['source_commit'], 'artifact_id': pin['artifact_id'],
            'zip_sha256': pin['zip_sha256'], 'original_aggregate_status': 'FAILED',
            'accepted_target_modules': 2, 'accepted_native_stages': 6,
            'failed_target': MODULES[0], 'successful_native_stages_repeated': 0,
            'receipt_sha256': digest(evidence['receipt']), 'artifact_download_verified': False}

    def restore_accepted_research(self):
        AcceptedResearch.restore_accepted_research(self)
        label = 'accepted_middle_projection'
        path = Path(self.local[label]).resolve() if self.identity_only else self.work / (label + '.zip')
        with self.open_zip(path) as archive:
            for name, row in self.p['latest_failed_gate']['files'].items():
                require(archive.read(row['artifact_path']) == self.source_file(row['packet_file']).read_bytes(),
                        'last failure bytes equal the original downloaded archive: ' + name)
        self.report['latest_failure_binding']['artifact_download_verified'] = True
        self.save()

    @staticmethod
    def parse_axioms_text(text):
        return parse_axioms(text)

    def dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Frozen independent packet held for coordinated review and release')
        require(os.environ.get('GITHUB_REF') == self.p['workflow_ref'], 'exact coordinated existing ref')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'no automatic repeated workflow attempts')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        previous = [run for run in runs['workflow_runs'] if run['id'] != current]
        known = {r['run_id']: r for r in self.p['superseded_runs']}
        if len(previous) != 4 or {r['id'] for r in previous} != set(known):
            raise Hold('Unknown or additional execution requires a reviewed stage-preserving continuation')
        for run in previous:
            pin = known[run['id']]
            require(run['status'] == 'completed' and run['conclusion'] == 'failure' and
                    run['head_sha'] == pin['source_commit'] and run['run_attempt'] == 1,
                    'only four exact completed original middle failures are superseded')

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
                self.report['native_processes_started'] == 3 and
                self.report['prior_compilations_reused'] == 2, 'only three new native stages; two accepted imports reused')
        require(all(file_sha((self.object_root / Path(*r['module'].split('.'))).with_suffix('.olean')) ==
                r['object_sha256'] and file_sha((self.object_root / Path(*r['module'].split('.'))).with_suffix('.lean')) ==
                r['source_sha256'] for r in self.p['accepted_research_modules']),
                'both accepted research sources and objects unchanged')
        require(file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                'unchanged official compiler and checker')
        self.report.update(status='ACTUAL196_PADDED_MIDDLE_CONTRACT_GATES_PASSED', phase='complete',
            complete_certificate_verified=False, actual196_middle_contract_verified=True,
            all_requested_module_gates_passed=True, canonical_whole_project_pass=False,
            dependency_replays=0, dependency_proof_compilations=0,
            accepted_exact_value_stages_repeated=0, p196_proved_or_disproved=False)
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
