#!/usr/bin/env python3
"""Compile only new targets, replay the same objects, audit exact imported endpoints."""
import argparse
import datetime
import gzip
import json
import os
import resource
import shutil
import signal
import subprocess
import time
from pathlib import Path
from common import (CONTROL, atomic_json, checked, copy_exact, direct_imports, extract_tar,
                    identity_projection, module_path, read_json, safe_rel, sha,
                    source_guard, validate_original_stage_command, verify_controls)
from inventory import parse_axiom_inventory


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def audit_text(item):
    return 'import ' + item['module'] + '\n' + '\n'.join('#print axioms ' + e for e in item['endpoints']) + '\n'


class Gate:
    def __init__(self, plan, results):
        self.plan, self.results = plan, results
        ready = read_json(results / 'INPUTS_READY.json')
        assert ready['status'] == 'RESTORED_EXACT_INPUTS' and ready['plan_sha256'] == sha(CONTROL / 'plan.json')
        self.leanroot = Path(ready['lean_root'])
        self.toolchain = Path(ready['work']) / 'native_runtime/runtime/toolchain'
        self.lean = Path(ready['runtime_ready']['lean'])
        self.checker = Path(ready['runtime_ready']['checker'])
        # Lean chooses one root for a package. A complete first P196 root is mandatory.
        self.objects = Path(ready['work']) / 'execution_objects'
        self.objects.mkdir()
        inherited_staging = {}
        for module, pin in plan['frozen_imports'].items():
            if module.startswith('P196.'):
                source = checked(self.leanroot / module_path(module, '.olean'), pin['object_sha256'])
                target = copy_exact(source, self.objects / module_path(module, '.olean'), pin['object_sha256'])
                assert target.is_file() and not target.is_symlink()
                inherited_staging[module] = {'object_sha256': sha(target), 'method': 'exact_regular_file_copy', 'new_native_calls': 0}
        atomic_json(results / 'execution_object_tree.json', inherited_staging)
        self.accepted = {}
        self.elapsed = 0.0
        self.events = []
        self.native_calls = 0
        self.env = dict(os.environ)
        self.env.update({'LEAN_PATH': str(self.objects),
                         'LEAN_SYSROOT': str(self.toolchain), 'LEAN_NUM_THREADS': '1',
                         'LD_LIBRARY_PATH': ready['runtime_ready']['bundled_library_path']})
        self.resumed = {}
        activation = read_json(CONTROL / 'activation.json')
        assert activation['enabled'] and activation['local_011_reconciled']
        resume = activation.get('resume')
        assert resume, 'Reconcile actual local stages with export_resume.py before native execution'
        destination = results / 'resume_evidence'
        extract_tar(checked(CONTROL / safe_rel(resume['path']), resume['sha256'], resume['bytes']),
                    destination, 'manifest.json', resume['manifest_sha256'])
        snapshot = read_json(destination / 'resume.json')
        assert snapshot['schema'] == 'p196-r22-portable-stage-resume-v1'
        assert snapshot['plan_sha256'] == sha(CONTROL / 'plan.json')
        assert snapshot['original_driver_sha256'] == plan['original_driver_sha256']
        assert snapshot['original_short_plan_sha256'] == plan['original_short_plan_sha256']
        assert snapshot['local_resume_contract'] == plan['local_resume_contract']
        checked(destination / 'controls/native011_driver.py', plan['local_resume_contract'].get('driver_sha256', plan['original_driver_sha256']))
        checked(destination / 'controls/native011_plan.json', plan['local_resume_contract']['plan_sha256'])
        checked(destination / 'controls/external_dependency_helper.py', plan['original_helper_sha256'])
        assert [m['module'] for m in snapshot['modules']] == [m['module'] for m in plan['modules']]
        for item in snapshot['modules']:
            self.resumed[item['module']] = item
            if 'compile' in item['stages']:
                compressed = checked(destination / safe_rel(item['compressed_object']), item['compressed_sha256'])
                target = self.objects / module_path(item['module'], '.olean')
                target.parent.mkdir(parents=True, exist_ok=True)
                with gzip.open(compressed, 'rb') as src, target.open('xb') as out:
                    shutil.copyfileobj(src, out, 1024 * 1024)
                checked(target, item['object_sha256'], item['object_bytes'])
                self.retain_object(item['module'], target, 'resumed')
        self.report('READY')

    def retain_object(self, module, obj, stage):
        if obj.is_file():
            destination = self.results / 'new_objects' / stage / module_path(module, '.olean')
            copy_exact(obj, destination, sha(obj))

    def report(self, status, error=None):
        atomic_json(self.results / 'SUMMARY.json', {
            'schema': 'p196-r22-isolated-single-transport-result-v1', 'status': status,
            'updated_at_utc': utc(), 'plan_sha256': sha(CONTROL / 'plan.json'),
            'runtime': self.plan['runtime'], 'limits': self.plan['limits'],
            'observed_native_wall_seconds': self.elapsed, 'new_native_calls': self.native_calls,
            'events': self.events, 'accepted_modules': list(self.accepted.values()),
            'accepted_endpoint_count': sum(len(a['endpoints']) for a in self.accepted.values()),
            'error': error, 'scope': 'Single92-action transport; three inherited project objects reused; CoreHints excluded; P196 unresolved.'})

    def context(self, source, seen=None):
        context = {} if seen is None else seen
        for module in direct_imports(source):
            if module in context:
                continue
            if module in self.plan['frozen_imports']:
                pin = self.plan['frozen_imports'][module]
                base = self.objects if module.startswith('P196.') else self.toolchain / 'lib/lean'
                obj = checked(base / module_path(module, '.olean'), pin['object_sha256'])
                if not module.startswith('P196.'):
                    assert not (self.objects / module_path(module, '.olean')).exists(), 'Standard object shadowed'
                    assert not (self.leanroot / module_path(module, '.olean')).exists(), 'Standard object shadowed'
                pair = {'object_sha256': sha(obj)}
                if 'source_sha256' in pin:
                    child_source = checked(self.leanroot / module_path(module, '.lean'), pin['source_sha256'])
                    pair['source_sha256'] = sha(child_source)
            else:
                assert module in self.accepted, 'Target import is not yet accepted: ' + module
                accepted = self.accepted[module]
                child_source = checked(self.leanroot / module_path(module, '.lean'), accepted['source_sha256'])
                obj = checked(self.objects / module_path(module, '.olean'), accepted['object_sha256'])
                pair = {'source_sha256': sha(child_source), 'object_sha256': sha(obj)}
            context[module] = pair
            if module.startswith('P196.'):
                self.context(child_source, context)
        return context

    def reused_stage(self, item, stage, context, audit):
        entry = self.resumed[item['module']]
        cached = entry['stages'].get(stage)
        if cached is None:
            return None
        assert item['module'] in self.plan['local_resume_contract']['modules']
        evidence = self.results / 'resume_evidence'
        oldpath = checked(evidence / safe_rel(cached['receipt']), cached['receipt_sha256'])
        old = read_json(oldpath)
        validate_original_stage_command(old, item, stage, self.plan['local_resume_contract'])
        log = checked(evidence / safe_rel(cached['log']), cached['log_sha256'])
        assert old['status'] == 'PASSED' and old['returncode'] == 0
        assert old['runtime'] == self.plan['runtime']
        assert old['source_sha256'] == item['source_sha256'] and old['object_sha256'] == entry['object_sha256']
        checked(self.objects / module_path(item['module'], '.olean'), entry['object_sha256'])
        assert old['log_sha256'] == cached['log_sha256']
        assert identity_projection(old['imported_object_context']) == context == cached['import_identity']
        assert old['seconds'] <= old['timeout_seconds']
        assert old['timeout_seconds'] <= 1200 and old['address_space_limit_bytes'] <= 2 * 1024**3
        assert old['explicit_process_stack_limit_bytes'] == self.plan['local_resume_contract']['stack_kib'] * 1024
        assert old['explicit_lean_worker_stack_kib'] == (None if stage == 'replay' else self.plan['local_resume_contract']['stack_kib'])
        if stage != 'replay':
            assert '-s' + str(self.plan['local_resume_contract']['stack_kib']) in old['command']
        if old.get('bundle_limit_seconds') is not None:
            assert old['bundle_native_seconds_after'] <= old['bundle_limit_seconds'] <= 60
        if stage == 'audit':
            assert old['audit_source_sha256'] == sha(audit)
            self.check_inventory(log, item['endpoints'])
        if stage == 'replay':
            assert old['command'][1:] == ['--verbose', item['module']]
        else:
            assert '-DwarningAsError=true' in old['command']
        result = {'schema': 'p196-r22-relocated-stage-v1', 'status': 'REUSED_ORIGINAL_PASSED',
                  'stage': stage, 'module': item['module'], 'source_sha256': item['source_sha256'],
                  'object_sha256': entry['object_sha256'], 'original_receipt_sha256': sha(oldpath),
                  'original_log_sha256': sha(log), 'original_command': old['command'],
                  'current_import_identity': context, 'runtime': self.plan['runtime'], 'new_native_calls': 0}
        self.events.append(result)
        self.report('RUNNING')
        return result

    def stage(self, item, stage, command, source, obj, audit=None):
        context = self.context(source)
        reused = self.reused_stage(item, stage, context, audit)
        directory = self.results / 'logs' / item['module'].rsplit('.', 1)[-1]
        directory.mkdir(parents=True, exist_ok=True)
        if reused is not None:
            atomic_json(directory / (stage + '.json'), reused)
            return reused
        checked(self.lean, self.plan['runtime']['lean_binary_sha256'])
        checked(self.checker, self.plan['runtime']['checker_binary_sha256'])
        before = sha(obj) if obj.exists() else None
        if stage == 'compile':
            assert before is None, 'Unaccepted object exists; never overwrite prior evidence'
        else:
            assert before is not None
        remaining = self.plan['limits']['total_native_seconds'] - self.elapsed
        cap = min(self.plan['limits']['stage_seconds'], remaining)
        assert cap > 0, 'CI native budget exhausted'
        record = {'schema': 'p196-r22-isolated-stage-v1', 'status': 'RUNNING', 'stage': stage,
                  'module': item['module'], 'source_sha256': sha(source), 'object_before_sha256': before,
                  'source_path': str(source), 'object_path': str(obj), 'command': command,
                  'cwd': str(self.leanroot), 'runtime': self.plan['runtime'],
                  'import_identity': context, 'environment': {k: self.env[k] for k in ('LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_NUM_THREADS', 'LD_LIBRARY_PATH')},
                  'timeout_seconds': cap, 'address_space_limit_bytes': self.plan['limits']['memory_bytes'],
                  'explicit_process_stack_limit_bytes': self.plan['limits']['stack_kib'] * 1024,
                  'explicit_lean_worker_stack_kib': self.plan['limits']['stack_kib'] if stage != 'replay' else None,
                  'threads': 1, 'audit_source_sha256': sha(audit) if audit else None,
                  'started_at_utc': utc(), 'native_launch_attempted': True, 'new_native_calls': 0}
        path, log = directory / (stage + '.json'), directory / (stage + '.log')
        atomic_json(path, record)
        process = None
        start = time.monotonic()
        def limits():
            cap_bytes = self.plan['limits']['memory_bytes']
            resource.setrlimit(resource.RLIMIT_AS, (cap_bytes, cap_bytes))
            stack_bytes = self.plan['limits']['stack_kib'] * 1024
            resource.setrlimit(resource.RLIMIT_STACK, (stack_bytes, stack_bytes))
        with log.open('w') as output:
            try:
                process = subprocess.Popen(command, cwd=self.leanroot, env=self.env, stdout=output,
                                           stderr=subprocess.STDOUT, preexec_fn=limits, start_new_session=True)
                self.native_calls += 1
                record['new_native_calls'] = 1
                record['native_pid'] = process.pid
                atomic_json(path, record)
                available = cap - (time.monotonic() - start)
                if available <= 0:
                    raise subprocess.TimeoutExpired(command, cap)
                code = process.wait(timeout=available)
                record.update(returncode=code, status='PASSED' if code == 0 else 'FAILED')
            except BaseException as error:
                if process is not None:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait()
                record.update(returncode=None, status='TIMEOUT' if isinstance(error, subprocess.TimeoutExpired) else 'INTERRUPTED_OR_LAUNCH_ERROR',
                              error=type(error).__name__ + ': ' + str(error))
            finally:
                duration = time.monotonic() - start
                self.elapsed += duration
                record.update(seconds=duration, completed_at_utc=utc(), total_native_seconds_after=self.elapsed,
                              cumulative_child_peak_rss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        record['log_sha256'] = sha(log)
        record['object_sha256'] = sha(obj) if obj.exists() else None
        record['object_bytes'] = obj.stat().st_size if obj.exists() else None
        atomic_json(path, record)
        self.retain_object(item['module'], obj, stage)
        try:
            assert sha(source) == item['source_sha256']
            checked(self.lean, self.plan['runtime']['lean_binary_sha256'])
            checked(self.checker, self.plan['runtime']['checker_binary_sha256'])
            assert self.context(source) == context
            if record['status'] == 'PASSED':
                assert record['object_sha256'] is not None and record['object_bytes'] > 0, 'Missing emitted object'
            if stage != 'compile':
                assert record['object_sha256'] == before
            if audit:
                assert sha(audit) == record['audit_source_sha256']
            assert record['seconds'] <= cap and self.elapsed <= self.plan['limits']['total_native_seconds']
            if stage == 'audit' and record['status'] == 'PASSED':
                self.check_inventory(log, item['endpoints'])
        except BaseException as error:
            record['native_exit_status'] = record['status']
            record.update(status='IDENTITY_AUDIT_OR_DEADLINE_FAILURE', error=type(error).__name__ + ': ' + str(error))
        atomic_json(path, record)
        self.events.append({'module': item['module'], 'stage': stage, 'status': record['status'],
                            'receipt_sha256': sha(path), 'seconds': record['seconds'], 'new_native_calls': record['new_native_calls']})
        self.report('RUNNING' if record['status'] == 'PASSED' else 'STOPPED')
        print(json.dumps(self.events[-1]), flush=True)
        assert record['status'] == 'PASSED', 'Native stage failed; actual logs and object retained: ' + str(path)
        return record

    def check_inventory(self, log, endpoints):
        inventory = parse_axiom_inventory(log.read_text())
        assert [name for name, _ in inventory] == endpoints
        assert all(set(axioms) <= set(self.plan['allowed_axioms']) for _, axioms in inventory)

    def run(self):
        for item in self.plan['modules']:
            module = item['module']
            source = checked(self.leanroot / module_path(module, '.lean'), item['source_sha256'], item['source_bytes'])
            source_guard(source)
            assert direct_imports(source) == item['imports']
            assert all(dependency in self.accepted for dependency in item['internal_dependencies'])
            obj = self.objects / module_path(module, '.olean')
            obj.parent.mkdir(parents=True, exist_ok=True)
            audit = self.results / 'audits' / ('Audit' + module.rsplit('.', 1)[-1] + '.lean')
            audit.parent.mkdir(exist_ok=True)
            audit.write_text(audit_text(item))
            lean_prefix = [str(self.lean), '-j1', '-DwarningAsError=true', '-s' + str(self.plan['limits']['stack_kib'])]
            records = [self.stage(item, 'compile', lean_prefix + ['-o', str(obj), str(source)], source, obj),
                       self.stage(item, 'replay', [str(self.checker), '--verbose', module], source, obj),
                       self.stage(item, 'audit', lean_prefix + [str(audit)], source, obj, audit)]
            identity = sha(obj)
            assert all(record['object_sha256'] == identity and record['source_sha256'] == item['source_sha256'] for record in records)
            accepted = {'module': module, 'status': 'COMPILE_REPLAY_AUDIT_PASSED',
                        'source_sha256': item['source_sha256'], 'object_sha256': identity,
                        'object_bytes': obj.stat().st_size, 'endpoints': item['endpoints'],
                        'runtime': self.plan['runtime'], 'same_object_all_stages': True,
                        'new_native_stages': sum(record.get('new_native_calls', 0) for record in records)}
            self.accepted[module] = accepted
            atomic_json(self.results / 'logs' / module.rsplit('.', 1)[-1] / 'ACCEPTED.json', accepted)
            self.report('RUNNING')
        self.report('TRANSPORT_TARGET_ACCEPTED')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--results', type=Path, required=True)
    args = parser.parse_args()
    results = args.results.resolve()
    gate = None
    signal.signal(signal.SIGTERM, lambda *_: (_ for _ in ()).throw(KeyboardInterrupt('CI termination signal')))
    try:
        plan = verify_controls()
        gate = Gate(plan, results)
        gate.run()
    except BaseException as error:
        if gate is not None:
            gate.report('STOPPED', type(error).__name__ + ': ' + str(error))
        atomic_json(results / 'GATE_FAILED.json', {'status': 'FAILED', 'type': type(error).__name__, 'error': str(error)})
        raise
    finally:
        manifest = {str(path.relative_to(results)): sha(path) for path in sorted(results.rglob('*'))
                    if path.is_file() and path.name != 'results_manifest.json'}
        atomic_json(results / 'results_manifest.json', manifest)


if __name__ == '__main__':
    main()
