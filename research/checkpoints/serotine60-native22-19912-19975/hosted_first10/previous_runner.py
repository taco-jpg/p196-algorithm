#!/usr/bin/env python3
"""Bounded serial gate for the explicit two-direct/eight-transport source scope.

Default operation validates source pins only. Execution requires reviewed pins,
an explicit frozen19963 mode, and a coordination reference. Initial/global proof
modules and every accepted dependency are excluded from new native execution.
"""
import argparse
import ctypes
from datetime import datetime, timezone
import fcntl
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import time
import urllib.request
from portable_common import (ALLOWED_AXIOMS, LIMITS, PREFIX, PRIOR_MODULE, STRICT_FLAGS,
    audit_text, canonical, digest, file_sha, imports, pin, require, restore_tar,
    save_json, source_endpoints, stage_evidence, uncomment, verify)
from runtime_reuse import ArtifactRuntime, SafeRedirect

STAGES = ('compile', 'replay', 'audit')
MODULE_NAMES = ['SavedRupDirect19963', 'SavedRupDirect19950'] + [
    f'SavedRupTransports{a}_{a+7}' for a in range(19912, 19976, 8)]
MODULES = [PREFIX + n for n in MODULE_NAMES]
DEPENDENCIES = [PREFIX + n for n in ['RupComposition', 'SignedRenaming',
                                    'SavedRupDirect19853', 'SavedRupDirect19869', 'SavedRupDirect19871']]

def now():
    return datetime.now(timezone.utc).isoformat()

def link(original, target):
    original, target = Path(original), Path(target)
    require(original.is_file() and not original.is_symlink(), 'regular hardlink source')
    target.parent.mkdir(parents=True, exist_ok=True)
    require(not any(p.is_symlink() for p in [target, *target.parents]), 'real namespace directories')
    if target.exists(): require(os.path.samefile(original, target), 'existing object inode differs')
    else:
        require(original.stat().st_dev == target.parent.stat().st_dev, 'hardlink devices differ')
        os.link(original, target)

def child_identity(pid):
    try:
        value = Path(f'/proc/{pid}/stat').read_text()
        return value[value.rfind(')')+2:].split()[19]
    except (FileNotFoundError, ProcessLookupError): return None

def stop_child(process):
    if process is None: return
    if process.poll() is not None: return
    try: os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError: pass
    try: process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        try: os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError: pass
        process.wait(timeout=5)

class Gate(ArtifactRuntime):
    def __init__(self, args):
        self.args = args
        self.pins_path = Path(args.pins).resolve()
        self.bundle = self.pins_path.parent
        self.p = json.loads(self.pins_path.read_text())
        self.pins_sha = file_sha(self.pins_path)
        self.started = time.monotonic()
        self.work, self.output = Path(args.work).resolve(), Path(args.output).resolve()
        self.report = {'schema': 'p196-r60-portable-native22-gate-v1', 'status': 'PREPARING',
                       'started_at': now(), 'pins_sha256': self.pins_sha,
                       'native_processes_started': 0, 'artifacts': {}, 'modules': [],
                       'global_refutation_claim': False, 'P196_resolved_claim': False}
        self.known = {}
        self.opener = urllib.request.build_opener(SafeRedirect())
        self.base = 'https://api.github.com/repos/' + self.p['repository']
        self.boot = Path('/proc/sys/kernel/random/boot_id').read_text().strip()

    def save(self):
        save_json(self.output / 'run.json', self.report)

    def preflight(self):
        require(self.p['schema'] == 'p196-r60-portable-first10-candidate-v1', 'candidate schema')
        require([r['module'] for r in self.p['targets']] == MODULES, 'explicit ten-source scope')
        require(self.p['accepted_modules'] == DEPENDENCIES, 'exact five-dependency scope')
        require(self.p['resource_limits'] == LIMITS and self.p['strict_flags'] == STRICT_FLAGS,
                'reviewed strict/resource controls')
        require(self.p['allowed_axioms'] == sorted(ALLOWED_AXIOMS), 'axiom policy')
        for name, expected in self.p['prepared_files'].items(): verify(self.bundle / name, expected)
        verify(self.bundle / self.p['dependency_archive']['file'], self.p['dependency_archive'])
        for row in self.p['targets']:
            source = self.bundle / row['source_file']; verify(source, row['source'])
            text = source.read_text(); stripped = uncomment(text)
            require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b|#eval|skipKernelTC', stripped),
                    'unchecked new source command')
            require(imports(text) == row['imports'] and source_endpoints(text) == row['endpoints'],
                    'source import/endpoint contract')
            require((self.bundle / row['audit_file']).read_text() == audit_text(row['module'], row['endpoints']),
                    'imported endpoint audit text')
        require(self.p['mode19963'] in {'PARENT_SELECTION_PENDING', 'compile_once', 'reuse_actual_local'}, 'known19963 mode')
        if self.args.execute:
            require(self.args.pins_sha256 == self.pins_sha, 'explicit reviewed pins digest')
            require(not self.p['preparation_hold'] and self.p['mode19963'] != 'PARENT_SELECTION_PENDING', 'held candidate')
            require(bool(self.p['coordination_reference']), 'actual coordinated mode selection required')
            if self.p['mode19963'] == 'compile_once':
                require(self.p['local022_disposition'] == 'WITHDRAWN_BEFORE_HOSTED_EXECUTION',
                        'pending local022 must be withdrawn before hosted19963 compilation')
                require(self.p.get('accepted19963') is None, 'compile/reuse modes cannot be combined')
            else:
                require(self.p.get('accepted19963') is not None, 'actual accepted19963 export required in reuse mode')
                verify(self.bundle / self.p['accepted19963']['file'], self.p['accepted19963'])

    def first_hosted_run_only(self):
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'automatic repeated native attempts are excluded')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        previous = [r for r in runs['workflow_runs'] if r['id'] != current]
        require(runs['total_count'] <= 100, 'complete bounded previous-run inventory')
        old = self.p.get('zero_native_predecessor')
        if old is None:
            require(not previous, 'Earlier hosted scope exists; inspect and reuse its actual artifacts before a continuation candidate')
            return
        require({r['id'] for r in previous} == {old['run_id']}, 'only the exact documented predecessor')
        run = self.api('/actions/runs/' + str(old['run_id']))
        require(run['head_sha'] == old['source_commit'] and run['run_attempt'] == 1 and
                run['status'] == 'completed' and run['conclusion'] == 'failure', 'actual failed predecessor')
        metadata = self.api('/actions/artifacts/' + str(old['artifact_id']))
        require(metadata['id'] == old['artifact_id'] and not metadata['expired'] and
                metadata['digest'] == 'sha256:' + old['sha256'] and
                metadata['size_in_bytes'] == old['bytes'] and
                metadata['workflow_run']['id'] == old['run_id'] and
                metadata['workflow_run']['head_sha'] == old['source_commit'], 'original failure artifact identity')
        path = self.bundle / old['file']
        verify(path, old)
        with self.open_zip(path) as archive:
            require(set(archive.namelist()) == {'pins.json', 'run.json', 'native.lock'},
                    'zero-stage predecessor archive only')
            old_pins_raw = archive.read('pins.json')
            require(digest(old_pins_raw) == old['pins_sha256'], 'original reviewed predecessor profile')
            old_pins = json.loads(old_pins_raw)
            outcome = json.loads(archive.read('run.json'))
        require(outcome['native_processes_started'] == 0 and outcome['modules'] == [] and
                outcome['artifacts'] == {} and outcome['phase'] == 'exact_runtime_restore' and
                outcome['status'] == 'STOPPED_FIRST_FAILURE_OR_BOUND' and
                outcome['error'] == "TimeoutError('The read operation timed out')" and
                outcome['pins_sha256'] == old['pins_sha256'], 'exact zero-native transport failure')
        for key in ['targets', 'accepted_modules', 'dependency_archive', 'runtime',
                    'strict_flags', 'resource_limits', 'allowed_axioms', 'excluded_modules',
                    'mode19963', 'accepted19963', 'local022_disposition', 'repository', 'toolchain']:
            require(self.p[key] == old_pins[key], 'unchanged failed-before-native proof scope: ' + key)
        saved = self.output / 'prior_failure'
        saved.mkdir(exist_ok=True)
        (saved / 'artifact.zip').write_bytes(path.read_bytes())
        save_json(saved / 'actual_run_metadata.json', run)
        save_json(saved / 'actual_artifact_metadata.json', metadata)
        self.report['zero_native_predecessor'] = {'run_id': old['run_id'], 'artifact_id': old['artifact_id'],
            'zip_sha256': old['sha256'], 'native_processes_started': 0, 'new_accepted_proofs': 0}
        self.save()

    def restore_dependencies(self):
        p = self.p['dependency_archive']
        destination = self.work / 'accepted_dependencies'
        manifest = restore_tar(self.bundle / p['file'], destination, p, p['manifest_sha256'])
        require([r['module'] for r in manifest['modules']] == DEPENDENCIES, 'exact accepted subset')
        self.object_root = self.work / 'objects'; self.object_root.mkdir(parents=True, exist_ok=True)
        for row in manifest['modules']:
            stem = self.object_root / row['module'].replace('.', '/')
            for suffix, field in [('.lean','source'),('.olean','object')]:
                original = destination / row[field + '_member']
                verify(original, row[field]); link(original, stem.with_suffix(suffix))
            self.known[row['module']] = {'source': row['source'], 'object': row['object']}
        save_json(self.output / 'original_dependency_manifest.json', manifest)
        self.report['accepted_dependency_recompilations'] = 0
        self.report['accepted_dependency_replays'] = 0
        self.save()

    def restore_or_reuse_runtime(self):
        root = self.work / 'runtime'
        if not root.exists():
            self.restore_runtime()
        else:
            listing = root / 'runtime-files.json'
            require(file_sha(listing) == self.p['runtime']['runtime_files_sha256'], 'retained runtime listing')
            records = json.loads(listing.read_text())
            self.runtime_root, self.sysroot, self.checker = root, root / records['prefix'], root / 'lean4checker'
            for name, row in records['files'].items():
                path = self.sysroot / name
                if row['kind'] == 'symlink':
                    require(path.is_symlink() and os.readlink(path) == row['target'], 'retained runtime symlink')
                else: verify(path, row)
            require(file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'] and
                    file_sha(self.checker) == self.p['runtime']['checker_sha256'], 'retained runtime binaries')
            self.report['runtime_reuse'] = {'runtime_rebuilt': False, 'checker_rebuilt': False,
                                           'retained_runtime_rehashed': True}
        self.runtime_files = json.loads((self.runtime_root / 'runtime-files.json').read_text())['files']

    def command(self, stage, row, owned):
        if stage == 'replay': return [str(self.checker), '--verbose', row['module']]
        base = [str(self.sysroot / 'bin/lean'), *STRICT_FLAGS, '--root=' + str(self.object_root)]
        if stage == 'compile':
            source = self.object_root / Path(row['module'].replace('.', '/')).with_suffix('.lean')
            return base + ['-o', str(owned), str(source)]
        # Audit files are kept inside the same real namespace root.
        audit = self.object_root / '_audits' / (row['module'].split('.')[-1] + '.lean')
        audit.parent.mkdir(parents=True, exist_ok=True)
        raw = (self.bundle / row['audit_file']).read_bytes()
        if audit.exists(): require(audit.read_bytes() == raw, 'same audit source')
        else: audit.write_bytes(raw)
        return base + [str(audit)]

    def check_owned_alias(self, row, owned):
        target = self.object_root / Path(row['module'].replace('.', '/')).with_suffix('.olean')
        require(target.is_file() and not target.is_symlink() and os.path.samefile(target, owned),
                'LEAN_PATH target is not the retained owned object')
        require(pin(target) == pin(owned), 'LEAN_PATH target hash differs')
        return {'module': row['module'], **pin(target)}

    def stage(self, row, stage, owned=None):
        before = self.context(row)
        require(before['compiler_sha256'] == self.p['runtime']['compiler_sha256'] and
                before['checker_sha256'] == self.p['runtime']['checker_sha256'], 'exact native runtime')
        base = self.output / 'stages' / row['module'].split('.')[-1] / stage
        accepted = []
        for path in sorted(base.glob('attempt_*/receipt.json')):
            receipt = json.loads(path.read_text())
            if receipt.get('status') == 'PASSED': accepted.append((path, receipt))
        require(len(accepted) <= 1, 'duplicate accepted stage')
        if accepted:
            path, receipt = accepted[0]
            require(receipt['module'] == row['module'] and receipt['stage'] == stage and
                    receipt['input_pins'] == before and receipt['after_pins'] == before and
                    receipt['returncode'] == 0, 'accepted stage input identity')
            log = self.output / receipt['log']['file']; verify(log, receipt['log'])
            require(stage_evidence(stage, log.read_text(), row['module'], row['endpoints']) == receipt['evidence'],
                    'accepted stage evidence identity')
            retained = self.output / receipt['owned_object']['file']; verify(retained, receipt['owned_object'])
            if owned is not None: require(pin(owned) == pin(retained), 'accepted same-object stage')
            if stage != 'compile':
                alias = self.check_owned_alias(row, retained)
                require(receipt['target_alias_before'] == receipt['target_alias_after'] == alias,
                        'accepted LEAN_PATH alias identity')
            if stage == 'audit':
                require(receipt['executed_audit_before'] == receipt['executed_audit_after'] == row['audit'],
                        'accepted executed audit identity')
            return retained, {'stage': stage, 'disposition': 'REUSED_ACCEPTED_STAGE',
                              'receipt': str(path.relative_to(self.output)), 'new_native_processes': 0}
        require(LIMITS['total_run_seconds'] - (time.monotonic() - self.started) >= LIMITS['wall_seconds'],
                'bounded run budget exhausted before starting another stage; passed stages remain reusable')
        index = 1
        while (base / f'attempt_{index:04d}').exists(): index += 1
        attempt = base / f'attempt_{index:04d}'; attempt.mkdir(parents=True)
        if stage == 'compile': owned = attempt / 'owned.olean'
        require(owned is not None and (stage == 'compile' or owned.is_file()), 'accepted predecessor object required')
        previous_object = pin(owned) if owned.is_file() else None
        if stage == 'compile': require(previous_object is None, 'never compile over a retained object')
        source = self.bundle / row['source_file']
        (attempt / 'source.lean.snapshot').write_bytes(source.read_bytes())
        (attempt / 'audit.lean.snapshot').write_bytes((self.bundle / row['audit_file']).read_bytes())
        command = self.command(stage, row, owned)
        alias_before = self.check_owned_alias(row, owned) if stage != 'compile' else None
        executed_audit = Path(command[-1]) if stage == 'audit' else None
        if executed_audit is not None: verify(executed_audit, row['audit'])
        if stage == 'replay':
            target = self.object_root / Path(row['module'].replace('.', '/')).with_suffix('.olean')
            require(target.is_file() and os.path.samefile(target, owned), 'same owned replay object')
            descendant = self.object_root / row['module'].replace('.', '/')
            require(not descendant.exists() or not list(descendant.rglob('*.olean')), 'one checker-prefix target')
        environment = {'PATH': str(self.sysroot / 'bin') + ':/usr/bin:/bin',
                       'LEAN_PATH': str(self.object_root), 'LEAN_SYSROOT': str(self.sysroot),
                       'LEAN_NUM_THREADS': '1', 'KERNEL_REPLAY_JOBS': '1', 'KERNEL_REPLAY_BATCH_SIZE': '1',
                       'LD_LIBRARY_PATH': str(self.sysroot / 'lib/lean') + ':' + str(self.sysroot / 'lib'),
                       'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1', 'LC_ALL': 'C.UTF-8', 'TZ': 'UTC'}
        scratch = attempt / 'tmp'; scratch.mkdir(); environment['TMPDIR'] = str(scratch)
        receipt = {'schema': 'p196-r60-portable-stage-v1', 'status': 'RUNNING', 'stage': stage,
                   'module': row['module'], 'input_pins': before, 'command': command,
                   'origin_pins_sha256': self.pins_sha,
                   'environment': environment, 'started_at': now(), 'boot_id': self.boot,
                   'resource_limits': LIMITS, 'object_before': previous_object}
        if alias_before is not None: receipt['target_alias_before'] = alias_before
        if executed_audit is not None:
            receipt['executed_audit_path'] = str(executed_audit)
            receipt['executed_audit_before'] = pin(executed_audit)
        receipt_path = attempt / 'receipt.json'; save_json(receipt_path, receipt)
        log = attempt / 'stage.log'; process = None; started = time.monotonic()
        parent = os.getpid()
        def set_limits():
            resource.setrlimit(resource.RLIMIT_AS, (LIMITS['address_space_bytes'],) * 2)
            resource.setrlimit(resource.RLIMIT_CPU, (LIMITS['cpu_seconds'],) * 2)
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
            libc = ctypes.CDLL(None, use_errno=True)
            if libc.prctl(1, signal.SIGKILL, 0, 0, 0) != 0: raise OSError('PR_SET_PDEATHSIG')
            if os.getppid() != parent: os._exit(125)
        def interrupt(_signal, _frame): raise KeyboardInterrupt
        handlers = {s: signal.signal(s, interrupt) for s in [signal.SIGINT, signal.SIGTERM]}
        try:
            with log.open('xb') as stream:
                process = subprocess.Popen(command, cwd=self.object_root, env=environment,
                    stdin=subprocess.DEVNULL, stdout=stream, stderr=subprocess.STDOUT,
                    start_new_session=True, preexec_fn=set_limits)
                self.report['native_processes_started'] += 1
                receipt['native_pid'], receipt['native_pid_start_ticks'] = process.pid, child_identity(process.pid)
                save_json(receipt_path, receipt)
                self.save()
                heartbeat = time.monotonic()
                while process.poll() is None:
                    if time.monotonic() - started >= LIMITS['wall_seconds']:
                        stop_child(process); raise TimeoutError('native stage wall timeout')
                    if time.monotonic() - heartbeat >= 30:
                        print(json.dumps({'event': 'RUNNING', 'module': row['module'], 'stage': stage,
                                          'seconds': time.monotonic() - started}), flush=True)
                        heartbeat = time.monotonic()
                    time.sleep(0.2)
                receipt['returncode'] = process.wait()
            require(receipt['returncode'] == 0, 'native stage failed')
            require(owned.is_file(), 'native stage object missing')
            if previous_object is not None: require(pin(owned) == previous_object, 'same-object replay/audit')
            receipt['evidence'] = stage_evidence(stage, log.read_text(), row['module'], row['endpoints'])
            receipt['owned_object'] = {'file': str(owned.relative_to(self.output)), **pin(owned)}
            receipt['status'] = 'PASSED'
        except BaseException as error:
            stop_child(process)
            receipt['status'] = 'FAILED'; receipt['error'] = repr(error)
            receipt['returncode'] = process.returncode if process else None
            if owned.is_file(): receipt['preserved_unaccepted_or_previous_object'] = {'file': str(owned.relative_to(self.output)), **pin(owned)}
        finally:
            for signum, handler in handlers.items(): signal.signal(signum, handler)
            receipt['finished_at'], receipt['seconds'] = now(), time.monotonic() - started
            if log.is_file(): receipt['log'] = {'file': str(log.relative_to(self.output)), **pin(log)}
            try:
                receipt['after_pins'] = self.context(row)
                require(receipt['after_pins'] == before, 'source/import/runtime mutation during native stage')
                if stage != 'compile':
                    receipt['target_alias_after'] = self.check_owned_alias(row, owned)
                    require(receipt['target_alias_after'] == alias_before, 'executed target alias changed')
                if executed_audit is not None:
                    receipt['executed_audit_after'] = verify(executed_audit, row['audit'])
            except Exception as error:
                receipt['status'] = 'FAILED'; receipt['after_state_capture_error'] = repr(error)
            save_json(receipt_path, receipt)
        require(receipt['status'] == 'PASSED', 'stage stopped; complete evidence preserved: ' + str(receipt_path))
        return owned, {'stage': stage, 'disposition': 'NEW_ACCEPTED_STAGE',
                       'receipt': str(receipt_path.relative_to(self.output)), 'new_native_processes': 1}

    def execute(self):
        self.work.mkdir(parents=True, exist_ok=True); self.output.mkdir(parents=True, exist_ok=True)
        require(self.work.stat().st_dev == self.output.stat().st_dev, 'work/output need one hardlink device')
        with (self.output / 'native.lock').open('a+') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            for path in self.output.glob('stages/*/*/attempt_*/receipt.json'):
                old = json.loads(path.read_text())
                if old.get('status') == 'RUNNING' and old.get('boot_id') == self.boot and old.get('native_pid'):
                    identity = child_identity(old['native_pid'])
                    require(identity is None or (old.get('native_pid_start_ticks') is not None and
                            identity != old['native_pid_start_ticks']), 'earlier native child still live')
            self.save()
            save_json(self.output / 'pins.json', self.p)
            self.first_hosted_run_only()
            self.restore_or_reuse_runtime(); self.restore_dependencies()
            if self.p['mode19963'] == 'reuse_actual_local': self.restore_prior()
            for row in self.p['targets']:
                if row['module'] == PRIOR_MODULE and self.p['mode19963'] == 'reuse_actual_local': continue
                require(row['module'] not in self.known, 'accepted module must not be recompiled')
                target = self.object_root / Path(row['module'].replace('.', '/')).with_suffix('.lean')
                target.parent.mkdir(parents=True, exist_ok=True)
                raw = (self.bundle / row['source_file']).read_bytes()
                if target.exists(): require(target.read_bytes() == raw, 'same source snapshot')
                else: target.write_bytes(raw)
                owned, steps = None, []
                for stage in STAGES:
                    owned, step = self.stage(row, stage, owned); steps.append(step)
                    if stage == 'compile': link(owned, target.with_suffix('.olean'))
                self.known[row['module']] = {'source': row['source'], 'object': pin(owned)}
                self.report['modules'].append({'module': row['module'], 'status': 'THREE_STAGES_PASSED',
                                               'source': row['source'], 'object': pin(owned), 'stages': steps})
                self.save()
            self.report['status'] = 'PASS_EXPLICIT_FIRST10_SCOPE'
            self.report['finished_at'] = now(); self.save()

    def runtime_pin(self, path):
        relative = str(Path(path).relative_to(self.sysroot))
        row = self.runtime_files[relative]
        require(row['kind'] != 'symlink', 'import source/object is a regular runtime file')
        return verify(path, row)

    def module_files(self, module):
        rel = Path(module.replace('.', '/'))
        if module.startswith('P196.'):
            require(module in self.known, 'unaccepted imported custom module: ' + module)
            source, obj = self.object_root / rel.with_suffix('.lean'), self.object_root / rel.with_suffix('.olean')
            return source, obj, self.known[module]
        source, obj = self.sysroot / 'src/lean' / rel.with_suffix('.lean'), self.sysroot / 'lib/lean' / rel.with_suffix('.olean')
        return source, obj, {'source': self.runtime_pin(source), 'object': self.runtime_pin(obj)}

    def context(self, row):
        source = self.object_root / Path(row['module'].replace('.', '/')).with_suffix('.lean')
        verify(source, row['source']); verify(self.bundle / row['audit_file'], row['audit'])
        closure = {}
        def visit(module):
            if module in closure: return
            src, obj, expected = self.module_files(module)
            closure[module] = {'source': verify(src, expected['source']), 'object': verify(obj, expected['object'])}
            for child in imports(src.read_text()): visit(child)
        for module in row['imports']: visit(module)
        return {'module': row['module'], 'source': row['source'], 'audit': row['audit'],
                'imports': closure, 'compiler_sha256': file_sha(self.sysroot / 'bin/lean'),
                'checker_sha256': file_sha(self.checker), 'strict_flags': STRICT_FLAGS,
                'resource_limits': LIMITS, 'endpoints': row['endpoints']}

    def restore_prior(self):
        p = self.p['accepted19963']; destination = self.work / 'accepted19963'
        manifest = restore_tar(self.bundle / p['file'], destination, p, p['manifest_sha256'])
        target = self.p['targets'][0]
        require(manifest['schema'] == 'p196-r60-accepted-local19963-export-v1' and
                manifest['status'] == 'THREE_ACTUAL_ACCEPTED_STAGES' and
                manifest['module'] == PRIOR_MODULE and manifest['source'] == target['source'] and
                manifest['endpoints'] == target['endpoints'], 'actual matching19963 export')
        plan = json.loads((destination / 'plan.json').read_text())
        require(plan['compiler']['sha256'] == self.p['runtime']['compiler_sha256'] and
                plan['checker']['sha256'] == self.p['runtime']['checker_sha256'], 'prior runtime identity')
        for stage in STAGES:
            receipt = json.loads((destination / ('receipts/' + stage + '.json')).read_text())
            require(receipt['status'] == 'PASSED' and receipt['returncode'] == 0 and
                    receipt['module'] == PRIOR_MODULE and receipt['source_and_imports_unchanged'], 'actual prior acceptance')
            require(receipt['plan']['sha256'] == file_sha(destination / 'plan.json') and
                    receipt['after']['source']['sha256'] == target['source']['sha256'] and
                    receipt['after']['object']['sha256'] == manifest['object']['sha256'], 'prior source/object binding')
            if stage != 'compile': require(receipt['before'] == receipt['after'], 'prior same-object replay/audit')
            log = destination / ('logs/' + stage + '.log'); verify(log, receipt['log'])
            stage_evidence(stage, log.read_text(), PRIOR_MODULE, target['endpoints'])
        inventory = json.loads((destination / 'import_inventory.json').read_text())
        for row in inventory['modules']:
            _, _, actual = self.module_files(row['module'])
            require(row['source']['sha256'] == actual['source']['sha256'] and
                    row['object']['sha256'] == actual['object']['sha256'], 'prior exact imported bytes')
        stem = self.object_root / PRIOR_MODULE.replace('.', '/')
        link(destination / 'source.lean', stem.with_suffix('.lean'))
        link(destination / 'module.olean', stem.with_suffix('.olean'))
        self.known[PRIOR_MODULE] = {'source': manifest['source'], 'object': manifest['object']}
        saved = self.output / 'reused19963'; saved.mkdir(parents=True, exist_ok=True)
        for path in destination.rglob('*'):
            if path.is_file(): link(path, saved / path.relative_to(destination))
        self.report['modules'].append({'module': PRIOR_MODULE, 'disposition': 'REUSED_ACTUAL_ACCEPTANCE',
                                       'object': manifest['object'], 'new_native_processes': 0})
        self.save()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', default='./native22-hosted-work')
    parser.add_argument('--output', default='./native22-hosted-result')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--pins-sha256')
    args = parser.parse_args(); gate = Gate(args)
    try:
        gate.preflight()
        if not args.execute:
            print(json.dumps({'status': 'SOURCE_PREFLIGHT_ONLY_NO_NATIVE_OR_NETWORK',
                              'pins_sha256': gate.pins_sha, 'mode19963': gate.p['mode19963'],
                              'preparation_hold': gate.p['preparation_hold'], 'source_count': 10,
                              'accepted_dependency_count': 5, 'new_native_processes': 0}, indent=2))
            return
        gate.execute()
    except BaseException as error:
        gate.report['status'] = 'STOPPED_FIRST_FAILURE_OR_BOUND'; gate.report['error'] = repr(error)
        gate.report['finished_at'] = now()
        if args.execute: gate.save()
        raise

if __name__ == '__main__': main()
