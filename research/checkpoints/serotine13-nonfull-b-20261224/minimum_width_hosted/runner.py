#!/usr/bin/env python3
"""Compile one new module, replay that exact object, audit four endpoints."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tarfile
import time
import urllib.parse
import urllib.request
from accepted_objects import AcceptedObjects
from runtime_reuse import ArtifactRuntime, SafeRedirect, digest, file_sha, require, save_json

MODULE = 'P196Research13.BNonfullMinimumWidth'
ENDPOINTS = [MODULE + '.' + name for name in [
    'three_step_minimum_impossible', 'actual_minimum_width_impossible',
    'actual_nonfull_width_strict', 'actual_first_hit_overflow_stricter_coverage']]

def utc_now():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds')

def parse_axioms(text):
    pattern = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^]]*)\]")
    require(not pattern.sub('', text).strip(), 'unrecognized imported axiom audit output')
    findings = {}
    for match in pattern.finditer(text):
        require(match[1] not in findings, 'one audit result per endpoint')
        findings[match[1]] = [x.strip() for x in match[2].split(',') if x.strip()]
    return findings

class Hold(RuntimeError):
    pass

class Gate(ArtifactRuntime, AcceptedObjects):
    def __init__(self, args):
        self.pins_path = Path(args.pins).resolve()
        self.source_root = self.pins_path.parent
        self.p = json.loads(self.pins_path.read_text())
        self.work, self.output = Path(args.work).resolve(), Path(args.output).resolve()
        self.work.mkdir(parents=True, exist_ok=True)
        self.output.mkdir(parents=True, exist_ok=True)
        self.identity_only = args.identity_only
        self.local = json.loads(Path(args.local_inputs).read_text()) if args.local_inputs else {}
        require(not self.local or self.identity_only, 'local inputs only in identity-only mode')
        self.opener = urllib.request.build_opener(SafeRedirect())
        self.base = 'https://api.github.com/repos/' + self.p['repository']
        self.report = {
            'schema': 'p196-r13-minimum-width-isolated-gate-v1',
            'status': 'PREPARING', 'phase': 'source_preflight', 'module': MODULE,
            'started_at_utc': utc_now(),
            'workflow_commit': os.environ.get('GITHUB_SHA'),
            'workflow_run': os.environ.get('GITHUB_RUN_ID'),
            'workflow_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
            'runner_sha256': file_sha(__file__), 'pins_sha256': file_sha(self.pins_path),
            'claims': self.p['claims'], 'artifacts': {}, 'steps': [],
            'native_processes_started': 0, 'canonical_whole_project_pass': False,
            'source_sha256': self.p['source_sha256'], 'audited_endpoints': ENDPOINTS}
        self.save()

    def save(self):
        save_json(self.output / 'receipt.json', self.report)

    def preflight(self):
        require(self.p['module'] == MODULE and self.p['audited_endpoints'] == ENDPOINTS,
                'exact target and four public endpoints')
        require(not any(self.p['claims'].values()), 'no broader or repeated verification claim')
        require(self.p['resource_limits'] == {
            'address_space_bytes': 8589934592, 'cpu_seconds': 1200,
            'wall_seconds': 1200, 'kernel_processes': 1}, 'reviewed native resource limits')
        require(self.p['toolchain'] == self.p['runtime']['toolchain'], 'one exact toolchain')
        for name, pin in self.p['prepared_files'].items():
            require(file_sha(self.source_root / name) == pin, 'reviewed source bytes: ' + name)
        self.source = (self.source_root / self.p['source_file']).read_bytes()
        require(len(self.source) == self.p['source_bytes'] and
                digest(self.source) == self.p['source_sha256'], 'frozen new theorem source')
        require(not re.search(r'\b(sorry|admit|axiom|native_decide)\b', self.source.decode()),
                'no unchecked proof commands in new target')
        require(len(self.p['dependencies']) == self.p['dependency_count'] and
                len({x['module'] for x in self.p['dependencies']}) == self.p['dependency_count'],
                'nonduplicated exact dependency crosswalk')
        expected = 'import ' + MODULE + '\n' + ''.join('#print axioms ' + x + '\n' for x in ENDPOINTS)
        require((self.source_root / self.p['audit_file']).read_text() == expected,
                'independent import-only four-endpoint audit source')
        original = self.source_root / 'Gate5-dependency_identity_receipt.json'
        require(file_sha(original) == self.p['dependency_identity_receipt_sha256'],
                'unchanged original dependency-restoration receipt')
        shutil.copyfile(original, self.output / original.name)
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for name in self.p['prepared_files']:
            shutil.copyfile(self.source_root / name, self.output / name)
        self.save()

    def dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Prepared candidate is held for root source review and CI-ref coordination')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1',
                'automatic repeated attempts are not authorized')
        own = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        current = int(os.environ['GITHUB_RUN_ID'])
        previous = [r for r in own['workflow_runs'] if r['id'] != current]
        if any(r['status'] != 'completed' or r['conclusion'] == 'success' for r in previous):
            raise Hold('Prior active or successful minimum-width gate exists; inspect and reuse it')

    def artifact_path(self, label, pin):
        if self.identity_only:
            path = Path(self.local[label]).resolve()
            require(file_sha(path) == pin['zip_sha256'], 'local exact artifact identity: ' + label)
            self.report['artifacts'][label] = {
                'mode': 'LOCAL_BYTE_IDENTITY_ONLY', 'artifact_id': pin['artifact_id'],
                'run_id': pin['run_id'], 'zip_sha256': pin['zip_sha256'],
                'bytes': path.stat().st_size}
            self.save()
            return path
        return self.download(label, pin)

    def published_archive(self, label):
        pin = self.p[label]
        if self.identity_only:
            path = Path(self.local[label]).resolve()
        else:
            path = self.work / (label + '.tar.gz')
            require(not path.exists(), 'single published-package download: ' + label)
            route = '/contents/' + urllib.parse.quote(pin['path'], safe='/') + '?ref=' + pin['commit']
            request = urllib.request.Request(self.base + route, headers={
                'Authorization': 'Bearer ' + os.environ['GITHUB_TOKEN'],
                'Accept': 'application/vnd.github.raw+json', 'X-GitHub-Api-Version': '2022-11-28'})
            with self.opener.open(request, timeout=120) as response, path.open('wb') as out:
                shutil.copyfileobj(response, out, length=1024 * 1024)
        require(path.stat().st_size == pin['bytes'] and
                file_sha(path) == pin['archive_sha256'], 'exact published accepted package: ' + label)
        saved = self.output / 'reused_packages'
        saved.mkdir(exist_ok=True)
        shutil.copyfile(path, saved / (label + '.tar.gz'))
        archive = tarfile.open(path, 'r:gz')
        members = archive.getmembers()
        require(len(members) == len({x.name for x in members}) and all(x.isfile() for x in members),
                'unique regular published-package entries')
        self.report['artifacts'][label] = {k: pin[k] for k in ['commit', 'path', 'archive_sha256', 'bytes']}
        self.save()
        return archive

    @staticmethod
    def tar_bytes(archive, name):
        stream = archive.extractfile(name)
        require(stream is not None, 'required published file: ' + name)
        return stream.read()

    def restore_newer_dependencies(self):
        for label in ['published_numeric', 'published_suffix']:
            pin = self.p[label]
            with self.published_archive(label) as archive:
                stem = 'lean/' + pin['module'].replace('.', '/')
                source = self.tar_bytes(archive, stem + '.lean.txt')
                obj = self.tar_bytes(archive, stem + '.olean')
                require(digest(source) == pin['source_sha256'] and digest(obj) == pin['object_sha256'],
                        'exact accepted research module: ' + pin['module'])
                if label == 'published_numeric':
                    base = 'verification/P196Research13.BNonfullSuffixNumeric.finite_rows2'
                    receipt = json.loads(self.tar_bytes(archive, base + '.verified.json'))
                    require(receipt['success'] is True and receipt['same_object'] is True,
                            'original numeric acceptance')
                    require(receipt['source_sha256'] == pin['source_sha256'] and
                            receipt['object_sha256_before'] == receipt['object_sha256_after'] == pin['object_sha256'],
                            'numeric same original source/object')
                    for stage, suffix in [('compiler', '.log'), ('replay', '.replay.log'),
                                          ('audit', '.audit.log')]:
                        require(receipt[stage]['exit'] == 0 and
                                digest(self.tar_bytes(archive, base + suffix)) == receipt[stage]['log_sha256'],
                                'exact completed original numeric ' + stage)
                    prior_audit = self.tar_bytes(archive, base + '.audit.log').decode()
                else:
                    prefix = 'verification/P196Research13.BNonfullSuffix'
                    receipt = json.loads(self.tar_bytes(archive, prefix + '.acceptance.json'))
                    compile_raw = self.tar_bytes(archive, prefix + '.attempt2.verification.json')
                    require(digest(compile_raw) == receipt['compile_and_replay_receipt_sha256'],
                            'original suffix compiler/replay receipt binding')
                    original = json.loads(compile_raw)
                    require(receipt['source_sha256'] == original['source_sha256'] == pin['source_sha256'] and
                            receipt['object_sha256'] == original['object_sha256_before_replay'] ==
                            original['object_sha256_after_replay'] == pin['object_sha256'],
                            'suffix same original source/object')
                    for stage, suffix in [('compile', '.attempt2.compile.log'), ('kernel', '.attempt2.kernel.log')]:
                        step = next(x for x in original['steps'] if x['label'] == stage)
                        require(step['exit'] == 0 and
                                digest(self.tar_bytes(archive, prefix + suffix)) == step['log_sha256'],
                                'exact completed original suffix ' + stage)
                    audit_path = 'verification/original_B_missing_replay_attempt3/adapter_imported_audit.log'
                    raw_log = self.tar_bytes(archive, audit_path)
                    require(receipt['imported_audit_step']['exit'] == 0 and
                            digest(raw_log) == receipt['imported_audit_step']['log_sha256'],
                            'exact completed original suffix imported audit')
                    prior_audit = raw_log.decode()
                    require(receipt['original_B_dependency_object_sha256'] ==
                            'e422568cbd75bbcf64051ff156d64fe52b3cf796d82ed147eac63bf2075caf92',
                            'original suffix B object is exactly the Gate5 accepted object')
                prior_findings = parse_axioms(prior_audit)
                endpoint = pin['module'] + ('.profile_no_suffix' if label == 'published_numeric'
                                            else '.good_no_suffix_terminal')
                require(set(prior_findings) == {endpoint} and
                        set(prior_findings[endpoint]) <= set(self.p['allowed_axioms']),
                        'exact original research imported audit has only standard axioms')
                path = self.object_root / Path(*pin['module'].split('.'))
                path.parent.mkdir(parents=True, exist_ok=True)
                path.with_suffix('.lean').write_bytes(source)
                path.with_suffix('.olean').write_bytes(obj)
                self.restored_sources[pin['module']] = source.decode()
                self.report.setdefault('reused_research_modules', []).append({
                    'module': pin['module'], 'source_sha256': digest(source), 'object_sha256': digest(obj),
                    'original_package': label, 'all_three_original_gates_reused': True,
                    'recompiled': False, 'replayed': False})
        self.save()

    def check_closure(self):
        def imports(text):
            return re.findall(r'^import\s+([^\s]+)', text, re.M)
        remaining, closure = imports(self.source.decode()), set()
        while remaining:
            module = remaining.pop()
            if not (module.startswith('P196.') or module.startswith('P196Research13.')):
                continue
            if module in closure:
                continue
            closure.add(module)
            require(module in self.restored_sources, 'complete exact import closure: ' + module)
            remaining.extend(imports(self.restored_sources[module]))
        require(closure == set(self.restored_sources), 'no omitted or unrelated restored proof modules')
        self.report['exact_transitive_dependency_count'] = len(closure)
        self.save()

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
        log = self.output / (label + '.log')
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
                    status = Path(f'/proc/{process.pid}/status').read_text()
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
            finished_at_utc=utc_now(),
            wall_timeout=timeout, seconds=time.monotonic() - started,
            sampled_peak_rss_kib=peak, log_sha256=file_sha(log),
            cpu_user_seconds=after.ru_utime-before.ru_utime,
            cpu_system_seconds=after.ru_stime-before.ru_stime)
        self.save()
        if code != 0 or timeout:
            print(log.read_text(), file=sys.stderr, flush=True)
        require(code == 0 and not timeout, label + ': actual native process did not pass')
        return log

    def verify_new_module(self):
        self.dedup()
        self.target = self.object_root / Path(*MODULE.split('.')).with_suffix('.lean')
        self.target.parent.mkdir(parents=True, exist_ok=True)
        self.target.write_bytes(self.source)
        obj = self.target.with_suffix('.olean')
        require(not obj.exists(), 'new target has never been compiled by this gate')
        env = os.environ.copy()
        env.update(LEAN_PATH=str(self.object_root), LEAN_SYSROOT=str(self.sysroot),
                   LEAN_NUM_THREADS='1', KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1')
        env['PATH'] = str(self.sysroot / 'bin') + ':' + env['PATH']
        lean = str(self.sysroot / 'bin/lean')
        compile_command = [lean, '-j1', '-DwarningAsError=true', '--root=' + str(self.object_root),
                           '-o', str(obj), str(self.target)]
        self.run_native('strict_compile', compile_command, self.object_root, env)
        require(obj.is_file() and not obj.is_symlink(), 'one actual newly compiled regular object')
        object_hash = file_sha(obj)
        self.report['object_sha256_after_compile'] = object_hash
        self.report['source_sha256_after_compile'] = file_sha(self.target)
        shutil.copyfile(obj, self.output / 'BNonfullMinimumWidth.olean')
        self.save()
        command = [str(self.checker), '--verbose', MODULE]
        require(len(command) == 3 and command[2] == MODULE, 'explicit nonempty one-module replay')
        matches = [p for p in self.object_root.rglob('*.olean') if
            '.'.join(p.relative_to(self.object_root).with_suffix('').parts) == MODULE or
            '.'.join(p.relative_to(self.object_root).with_suffix('').parts).startswith(MODULE + '.')]
        require(matches == [obj], 'exactly one checker target match')
        replay = self.run_native('same_object_replay', command, self.object_root, env)
        require(replay.read_text().strip() == 'replaying ' + MODULE,
                'exact one-target official verbose replay log')
        require(file_sha(obj) == object_hash, 'same compiled object after official replay')
        self.report['object_sha256_after_replay'] = object_hash
        audit_dir = self.work / 'imported_audit'
        audit_dir.mkdir()
        audit = audit_dir / 'MinimumWidthImportedAudit.lean'
        audit.write_bytes((self.source_root / self.p['audit_file']).read_bytes())
        audit_log = self.run_native('imported_four_endpoint_audit',
            [lean, '-j1', '-DwarningAsError=true', '--root=' + str(audit_dir), str(audit)], audit_dir, env)
        findings = parse_axioms(audit_log.read_text())
        require(set(findings) == set(ENDPOINTS), 'all four actual public endpoints audited')
        require(all(set(names) <= set(self.p['allowed_axioms']) for names in findings.values()),
                'no custom or unchecked axioms in new endpoints')
        require(file_sha(obj) == object_hash and file_sha(self.target) == self.p['source_sha256'],
                'same original new source/object after all three gates')
        require(file_sha(self.checker) == self.p['runtime']['checker_sha256'], 'unchanged official checker')
        self.report.update(status='NEW_MODULE_COMPILE_REPLAY_FOUR_ENDPOINT_AUDIT_PASSED', phase='complete',
            object_sha256_after_audit=object_hash, axioms=findings, same_object=True,
            proof_module_compilations=1, mathematical_module_replays=1, imported_audit_compilations=1,
            canonical_whole_project_pass=False, dependency_replays=0, dependency_proof_compilations=0)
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
            gate.restore_newer_dependencies()
            gate.check_closure()
            if args.identity_only:
                gate.report.update(status='LOCAL_BYTE_IDENTITY_ONLY_NO_NATIVE', phase='complete')
            else:
                gate.restore_runtime()
                gate.verify_new_module()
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
