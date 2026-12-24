#!/usr/bin/env python3
"""Finite R70 gates; reuse the reviewed R13 runtime and accepted-object readers.

The first released scope is one generic module with two public theorems.
Consumer configuration is held until its separate accepted dependencies exist.
No native process is started by --validate-only or --release-check.
"""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import resource
import shutil
import sys
import traceback

from reviewed_runner import Gate as ReviewedGate, Hold, imports, parse_axioms, utc_now
from runtime_reuse import digest, file_sha, require
from lean_source import strip as strip_lean_comments

MODULE = 'P196Research70.CanonicalIntervalValue'
ENDPOINTS = [MODULE + '.canonical_interval_digit_join',
             MODULE + '.canonical_interval_value_join']
ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']
LIMITS = {'address_space_bytes': 8589934592, 'cpu_seconds': 600,
          'wall_seconds': 600, 'stack_bytes': 67108864, 'kernel_processes': 1}


class Gate(ReviewedGate):
    def __init__(self, args):
        super().__init__(args)
        self.report['reviewed_runner_sha256'] = self.report['runner_sha256']
        self.report['runner_sha256'] = file_sha(__file__)
        self.save()

    def preflight(self):
        p = self.p
        require(p['schema'] == 'p196-r70-scoped-gates-v1', 'fixed scoped schema')
        require(p['profile'] == 'generic', 'consumer scope remains held and cannot execute here')
        require(p['module_count'] == 1 and [r['module'] for r in p['modules']] == [MODULE],
                'exact generic one-module scope')
        require(p['resource_limits'] == LIMITS, 'fixed sequential native resource limits')
        require(p['toolchain'] == p['runtime']['toolchain'] == 'leanprover/lean4:v4.19.0',
                'exact Lean 4.19 toolchain')
        require(p['allowed_axioms'] == ALLOWED and not any(p['claims'].values()),
                'standard axioms only; no stronger mathematical claims')
        require(p['workflow_file'] == 'serotine70-middle-consumers.yml' and
                p['workflow_ref'] == 'refs/heads/research/serotine70-middle-consumers-20261224',
                'fixed finite workflow identity')
        require(p['accepted_R13'] is None and p['legacy_modules'] == [] and
                p['upstream_modules'] == [], 'generic gate has no pending research dependency')
        self.sources = {}
        for relative, expected in p['prepared_files'].items():
            require(file_sha(self.source_file(relative)) == expected, 'frozen packet: ' + relative)
        row = p['modules'][0]
        raw = self.source_file(row['source_file']).read_bytes()
        require(len(raw) == row['source_bytes'] and digest(raw) == row['source_sha256'],
                'exact unchanged generic source')
        source = raw.decode()
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b',
                              strip_lean_comments(source)), 'no unchecked proof command')
        require(imports(source) == row['imports'] == [
            'P196.Foundations.IncomingCarry', 'P196.Agent104P620Witness.PalindromeBridge'],
            'only the two established direct imports')
        require(row['namespace'] == MODULE and row['compile_mode'] == 'fresh_compile' and
                row['allowed_axioms'] == ALLOWED, 'exact new declaration namespace')
        names = [MODULE + '.' + n for n in re.findall(r'^theorem\s+([^\s:(]+)', source, re.M)]
        require(names == row['audited_endpoints'] == ENDPOINTS,
                'both exact public theorem declarations audited')
        audit = 'import ' + MODULE + '\n' + ''.join('#print axioms ' + n + '\n' for n in ENDPOINTS)
        require(self.source_file(row['audit_file']).read_text() == audit,
                'separate exact import-only axiom audit')
        self.sources[MODULE] = source
        dependencies = p['dependencies']
        require(len(dependencies) == p['dependency_count'] == len({r['module'] for r in dependencies}),
                'unique selected established dependencies')
        require(set(Counter(r['evidence'] for r in dependencies)) <= {
            'A6 original ledger', 'Gate12 original accepted report; exact source/object key reused'},
            'only original accepted A6/Gate12 dependencies')
        self.check_closure(False)
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for relative in p['prepared_files']:
            target = self.output / 'frozen_packet' / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_file(relative), target)
        self.report.update(profile='generic', candidate_module_count=1,
                           audited_declaration_count=2, preparation_hold=p['preparation_hold'],
                           legacy_recovery_compilations=0, legacy_recovery_replays=0)
        self.save()

    def check_closure(self, use_restored):
        dependencies = {r['module']: r for r in self.p['dependencies']}
        pending, seen = list(imports(self.sources[MODULE])), set()
        while pending:
            module = pending.pop()
            if module.startswith('P196.'):
                if module in seen:
                    continue
                require(module in dependencies, 'complete established closure: ' + module)
                seen.add(module)
                direct = dependencies[module]['imports']
                if use_restored:
                    require(module in self.restored_sources, 'exact accepted source was restored')
                    observed = imports(self.restored_sources[module])
                    require([n for n in observed if n.startswith('P196.')] == direct,
                            'restored imports match accepted metadata: ' + module)
                    pending.extend(observed)
                else:
                    pending.extend(direct)
            else:
                require(module in ['Std', 'Lean', 'Init'] or
                        module.startswith(('Std.', 'Lean.', 'Init.')), 'no pending proof import')
        require(seen == set(dependencies), 'exact established closure; no unused research imports')
        self.report['exact_transitive_dependency_count'] = len(seen)

    def dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Generic packet is held for exact-source review and coordinated release')
        require(os.environ.get('GITHUB_ACTIONS') == 'true', 'native gate is hosted only')
        require(os.environ.get('GITHUB_REF') == self.p['workflow_ref'], 'exact finite gate ref')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'no automatic repeated run attempt')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        require(runs['total_count'] <= 100, 'complete bounded dedup history')
        previous = [r for r in runs['workflow_runs'] if r['id'] != current]
        if previous:
            raise Hold('Prior workflow run exists; an explicitly reviewed continuation is required')
        self.report['dedup'] = {'status': 'FIRST_SCOPED_RUN', 'current_run': current,
                                'previous_runs': []}
        self.save()

    def run_native(self, label, command, cwd, env):
        require(self.report['native_processes_started'] < 3, 'exact three native stages at most')
        require(not self.p['preparation_hold'], 'no native process while held')
        resource.setrlimit(resource.RLIMIT_STACK, (LIMITS['stack_bytes'],) * 2)
        return super().run_native(label, command, cwd, env)

    def dependency_snapshot(self):
        rows = []
        for pin in self.p['dependencies']:
            stem = self.object_root / Path(*pin['module'].split('.'))
            for expected in pin['files']:
                path = stem.with_suffix(Path(expected['path']).suffix)
                require(path.is_file() and not path.is_symlink() and
                        path.stat().st_size == expected['bytes'] and
                        file_sha(path) == expected['sha256'], 'unchanged accepted dependency bytes')
                rows.append({'path': str(path.relative_to(self.object_root)),
                             'sha256': expected['sha256'], 'bytes': expected['bytes']})
        return rows

    def verify_candidates(self):
        row = self.p['modules'][0]
        module = row['module']
        self.new_root = self.object_root
        self.report['dependency_snapshot_before_native'] = self.dependency_snapshot()
        env = os.environ.copy()
        env.pop('GITHUB_TOKEN', None)
        env.update(LEAN_PATH=str(self.object_root), LEAN_SYSROOT=str(self.sysroot),
                   LEAN_NUM_THREADS='1', KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1')
        env['PATH'] = str(self.sysroot / 'bin') + ':' + env['PATH']
        lean = str(self.sysroot / 'bin/lean')
        source = (self.object_root / Path(*module.split('.'))).with_suffix('.lean')
        source.parent.mkdir(parents=True, exist_ok=True)
        require(not source.exists() and not source.with_suffix('.olean').exists(),
                'fresh target; no accepted source/object overwrite')
        source.write_bytes(self.source_file(row['source_file']).read_bytes())
        obj = source.with_suffix('.olean')
        state = {'module': module, 'source_sha256': row['source_sha256'],
                 'compile_mode': 'fresh_compile', 'status': 'STARTING'}
        self.report['modules'].append(state)
        self.save()
        self.run_native('00_' + module + '_compile', [lean, '-j1', '-DwarningAsError=true',
            '--root=' + str(self.object_root), '-o', str(obj), str(source)], self.object_root, env)
        self.report['proof_module_compilations'] += 1
        state['compile_status'] = 'FRESH_COMPILE_PASSED'
        require(obj.is_file() and not obj.is_symlink() and file_sha(source) == row['source_sha256'],
                'actual compiler object from exact source')
        object_hash = file_sha(obj)
        state['object_sha256_before_replay'] = object_hash
        saved = self.output / 'candidate_objects' / obj.relative_to(self.object_root)
        saved.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(obj, saved)
        self.save()
        matches = [p for p in self.object_root.rglob('*.olean') if
            '.'.join(p.relative_to(self.object_root).with_suffix('').parts) == module or
            '.'.join(p.relative_to(self.object_root).with_suffix('').parts).startswith(module + '.')]
        require(matches == [obj], 'one explicit nonempty official checker target')
        self.run_native('00_' + module + '_replay', [str(self.checker), module], self.object_root, env)
        require(file_sha(obj) == object_hash, 'same compiler object after official checker')
        self.report['mathematical_module_replays'] += 1
        state['object_sha256_after_replay'] = object_hash
        audits = self.work / 'imported_audits'
        audits.mkdir()
        audit = audits / 'CanonicalIntervalValueImportedAudit.lean'
        audit.write_bytes(self.source_file(row['audit_file']).read_bytes())
        log = self.run_native('00_' + module + '_imported_audit',
            [lean, '-j1', '-DwarningAsError=true', '--root=' + str(audits), str(audit)], audits, env)
        findings = parse_axioms(log.read_text())
        require(set(findings) == set(ENDPOINTS), 'exact complete two-declaration imported audit')
        require(all(set(xs) <= set(ALLOWED) for xs in findings.values()), 'only standard axioms')
        require(file_sha(source) == row['source_sha256'] and file_sha(obj) == object_hash,
                'same source/object through compilation, replay and imported audit')
        self.report['imported_audit_compilations'] += 1
        state.update(status='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED', same_object=True,
                     object_sha256_after_audit=object_hash, axioms=findings)
        self.report['dependency_snapshot_after_native'] = self.dependency_snapshot()
        require(self.report['native_processes_started'] == 3 and
                self.report['proof_module_compilations'] == 1 and
                self.report['mathematical_module_replays'] == 1 and
                self.report['imported_audit_compilations'] == 1, 'all three actual stages completed')
        require(file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                'unchanged official native tools')
        self.report.update(status='R70_GENERIC_GATE_PASSED', phase='complete',
            all_requested_module_gates_passed=True, dependency_replays=0,
            dependency_proof_compilations=0, canonical_whole_project_pass=False,
            p196_proved_or_disproved=False, accepted_R13_assumed=False)
        self.save()

    def preserve_partial_objects(self):
        if not hasattr(self, 'object_root'):
            return
        for row in self.p['modules']:
            obj = (self.object_root / Path(*row['module'].split('.'))).with_suffix('.olean')
            if obj.is_file() and not obj.is_symlink():
                target = self.output / 'candidate_objects' / obj.relative_to(self.object_root)
                target.parent.mkdir(parents=True, exist_ok=True)
                if not target.exists():
                    shutil.copyfile(obj, target)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', required=True)
    parser.add_argument('--output', required=True)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--validate-only', action='store_true')
    modes.add_argument('--release-check', action='store_true')
    args = parser.parse_args()
    args.identity_only, args.local_inputs = False, None
    gate = Gate(args)
    code = 0
    try:
        gate.preflight()
        if args.validate_only:
            gate.report.update(status='SOURCE_PREFLIGHT_ONLY_NO_NATIVE', phase='complete')
        else:
            gate.dedup()
            if args.release_check:
                gate.report.update(status='RELEASE_PREFLIGHT_ONLY_NO_NATIVE', phase='complete')
            else:
                gate.restore_p196()
                gate.check_closure(True)
                gate.restore_runtime()
                gate.verify_candidates()
    except Hold as exc:
        gate.report.update(status='HELD_NO_NATIVE', error=str(exc))
        code = 2
    except Exception as exc:
        gate.report.update(status='FAILED', error=type(exc).__name__ + ': ' + str(exc))
        (gate.output / 'python_error.log').write_text(traceback.format_exc())
        code = 1
    finally:
        gate.preserve_partial_objects()
        gate.report['finished_at_utc'] = utc_now()
        gate.save()
    print(gate.report['status'])
    if code:
        print(gate.report.get('error', 'gate did not pass'), file=sys.stderr)
    return code


if __name__ == '__main__':
    raise SystemExit(main())
