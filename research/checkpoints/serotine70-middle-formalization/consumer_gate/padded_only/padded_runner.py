#!/usr/bin/env python3
"""Held padded-only gate; three exact endpoints with accepted imports."""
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

HELPERS = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HELPERS))
from reviewed_runner import Gate as ReviewedGate, Hold, imports, parse_axioms, utc_now
from runtime_reuse import digest, file_sha, require
from lean_source import strip as strip_lean_comments
from component_imports import ComponentImports

MODULES = ['P196Research70.BMiddlePaddedValue']
ENDPOINTS = [MODULES[0] + '.' + n for n in
             ['padded_digit_join', 'padded_value_join', 'actual_B_padded_middle_contract']]
R13 = ['P196Research13.' + n for n in
       ['BDeltaOneFullWord', 'BMiddleProjection', 'BMiddleActual']]
GENERIC = 'P196Research70.CanonicalIntervalValue'
ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']
LIMITS = {'address_space_bytes': 8589934592, 'cpu_seconds': 600,
          'wall_seconds': 600, 'stack_bytes': 67108864, 'kernel_processes': 1}


class Gate(ComponentImports, ReviewedGate):
    def __init__(self, args):
        super().__init__(args)
        self.report['reviewed_runner_sha256'] = self.report['runner_sha256']
        self.report['runner_sha256'] = file_sha(__file__)
        self.report['runner_file'] = 'padded_runner.py'
        self.report.update(profile='padded', accepted_components=[], legacy_modules=[],
            legacy_recovery_compilations=0, legacy_recovery_replays=0,
            legacy_imported_audit_compilations=0, original_dependency_replays=0,
            original_dependency_compilations=0, accepted_research_dependency_replays=0,
            accepted_research_dependency_compilations=0)
        self.component_archives = {}
        self.component_object_pins = {}
        self.save()


    def run_native(self, label, command, cwd, env):
        require(not self.p['preparation_hold'] and self.report['native_processes_started'] < 3,
                'bounded released native scope')
        resource.setrlimit(resource.RLIMIT_STACK, (LIMITS['stack_bytes'],) * 2)
        return super().run_native(label, command, cwd, env)


    def dependency_snapshot(self):
        checked = {}
        for row in self.p['dependencies']:
            stem = self.object_root / Path(*row['module'].split('.'))
            for pin in row['files']:
                path = stem.with_suffix(Path(pin['path']).suffix)
                require(path.is_file() and not path.is_symlink() and
                        path.stat().st_size == pin['bytes'] and file_sha(path) == pin['sha256'],
                        'original accepted import remains byte-identical')
                checked[str(path.relative_to(self.object_root))] = pin['sha256']
        for module, pin in self.component_object_pins.items():
            stem = self.object_root / Path(*module.split('.'))
            for ext, key in [('.lean', 'source_sha256'), ('.olean', 'object_sha256'), ('.trace', 'trace_sha256')]:
                if key not in pin:
                    continue
                path = stem.with_suffix(ext)
                require(path.is_file() and not path.is_symlink() and file_sha(path) == pin[key],
                        'accepted or recovered component stays unchanged: ' + module)
                checked[str(path.relative_to(self.object_root))] = pin[key]
        return checked


    def verify_module(self, row, prefix, legacy=False):
        module = row['module']
        source = (self.object_root / Path(*module.split('.'))).with_suffix('.lean')
        source.parent.mkdir(parents=True, exist_ok=True)
        if not legacy:
            require(not source.exists(), 'fresh consumer source never overwrites an import')
            source.write_bytes(self.source_file(row['source_file']).read_bytes())
        require(file_sha(source) == row['source_sha256'], 'exact source before actual compilation')
        obj = source.with_suffix('.olean')
        require(not obj.exists(), 'compile only a fresh consumer or missing established object')
        state = {'module': module, 'source_sha256': row['source_sha256'],
                 'compile_mode': 'unchanged_established_recovery' if legacy else 'fresh_compile',
                 'status': 'STARTING', 'new_mathematical_credit': not legacy}
        self.report['legacy_modules' if legacy else 'modules'].append(state)
        label = prefix + '_' + module
        env = os.environ.copy()
        env.pop('GITHUB_TOKEN', None)
        env.update(LEAN_PATH=str(self.object_root), LEAN_SYSROOT=str(self.sysroot),
                   LEAN_NUM_THREADS='1', KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1')
        env['PATH'] = str(self.sysroot / 'bin') + ':' + env['PATH']
        lean = str(self.sysroot / 'bin/lean')
        self.run_native(label + '_compile', [lean, '-j1', '-DwarningAsError=true',
            '--root=' + str(self.object_root), '-o', str(obj), str(source)], self.object_root, env)
        self.report['legacy_recovery_compilations' if legacy else 'proof_module_compilations'] += 1
        state['compile_status'] = 'FRESH_COMPILE_PASSED'
        require(obj.is_file() and not obj.is_symlink() and file_sha(source) == row['source_sha256'],
                'real compiler output from unchanged source')
        object_hash = file_sha(obj)
        state['object_sha256_before_replay'] = object_hash
        saved = self.output / ('legacy_objects' if legacy else 'candidate_objects') / obj.relative_to(self.object_root)
        saved.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(obj, saved)
        self.save()
        matches = [p for p in self.object_root.rglob('*.olean') if
            '.'.join(p.relative_to(self.object_root).with_suffix('').parts) == module or
            '.'.join(p.relative_to(self.object_root).with_suffix('').parts).startswith(module + '.')]
        require(matches == [obj], 'one explicit nonempty official checker target')
        self.run_native(label + '_replay', [str(self.checker), module], self.object_root, env)
        require(file_sha(obj) == object_hash, 'same object after official kernel replay')
        state['object_sha256_after_replay'] = object_hash
        self.report['legacy_recovery_replays' if legacy else 'mathematical_module_replays'] += 1
        audits = self.work / 'imported_audits'
        audits.mkdir(exist_ok=True)
        audit = audits / (module.replace('.', '_') + 'ImportedAudit.lean')
        require(not audit.exists(), 'one immutable imported-audit input')
        audit.write_bytes(self.source_file(row['audit_file']).read_bytes())
        log = self.run_native(label + '_imported_audit',
            [lean, '-j1', '-DwarningAsError=true', '--root=' + str(audits), str(audit)], audits, env)
        findings = parse_axioms(log.read_text())
        require(set(findings) == set(row['audited_endpoints']) and
                all(set(xs) <= set(ALLOWED) for xs in findings.values()),
                'every exact public name audited with standard axioms only')
        self.report['legacy_imported_audit_compilations' if legacy else 'imported_audit_compilations'] += 1
        require(file_sha(source) == row['source_sha256'] and file_sha(obj) == object_hash,
                'same source and compiler object through all three required stages')
        state.update(status='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED', same_object=True,
                     object_sha256_after_audit=object_hash, axioms=findings)
        self.save()


    def preserve_partial_objects(self):
        if not hasattr(self, 'object_root'):
            return
        for row in self.p['modules']:
            obj = (self.object_root / Path(*row['module'].split('.'))).with_suffix('.olean')
            if obj.is_file() and not obj.is_symlink():
                category = 'candidate_objects' if row['module'] in MODULES else 'legacy_objects'
                target = self.output / category / obj.relative_to(self.object_root)
                target.parent.mkdir(parents=True, exist_ok=True)
                if not target.exists():
                    shutil.copyfile(obj, target)

    def preflight(self):
        p = self.p
        require(p['schema'] == 'p196-r70-padded-v1' and p['profile'] == 'padded',
                'fixed padded-only schema')
        require([r['module'] for r in p['modules']] == MODULES and p['module_count'] == 1 and
                [r['module'] for r in p['upstream_modules']] == R13 and
                p['generic_module']['module'] == GENERIC, 'exact one target and four accepted components')
        require(not any(k in p for k in ['legacy_cache', 'legacy_modules', 'accepted_full92af',
                                        'accepted_temporal_carrier']), 'no unrelated recovery scope')
        require(p['toolchain'] == p['runtime']['toolchain'] == 'leanprover/lean4:v4.19.0' and
                p['resource_limits'] == LIMITS, 'same official toolchain and bounded sequential stages')
        require(p['allowed_axioms'] == ALLOWED and not any(p['claims'].values()),
                'standard axioms only and no broader proof claims')
        require(p['workflow_file'] == 'serotine70-middle-consumers.yml' and
                p['workflow_ref'] == 'refs/heads/research/serotine70-middle-consumers-20261224',
                'same finite coordinated workflow')
        require(p['scope']['native_stages_max'] == 3 and p['scope']['consumer_public_theorems'] == 3 and
                p['scope']['complete_object_namespace_modules'] == 83, 'one finite three-stage padded gate')
        for name, expected in p['shared_helpers'].items():
            require(name in ['reviewed_runner.py', 'accepted_objects.py', 'runtime_reuse.py', 'lean_source.py']
                    and file_sha(HELPERS / name) == expected, 'unchanged reviewed shared helper: ' + name)
        require(len(p['shared_helpers']) == 4, 'all four reused helpers pinned')
        for path, expected in p['prepared_files'].items():
            require(file_sha(self.source_file(path)) == expected, 'exact frozen padded packet: ' + path)
        row = p['modules'][0]
        raw = self.source_file(row['source_file']).read_bytes()
        require(len(raw) == row['source_bytes'] == 3413 and
                digest(raw) == row['source_sha256'] ==
                    '7aff81f7c92148b22a8b2dcfa69959b216821aeafdd8cafd45e74ccb7af74fd0',
                'unchanged original padded source')
        source = raw.decode()
        code = strip_lean_comments(source)
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b', code),
                'no unchecked proof command')
        require(imports(source) == row['imports'] == [R13[2], GENERIC] and
                row['allowed_axioms'] == ALLOWED and row['compile_mode'] == 'fresh_compile',
                'exact original imports and proof policy')
        declarations = re.findall(r'(?m)^[ \t]*(?:@\[[^\n]*\][ \t]*)?'
            r'(?:noncomputable[ \t]+)?(?:theorem|lemma|def|abbrev)[ \t]+([^\s:(]+)', code)
        require([row['namespace'] + '.' + n for n in declarations] == row['audited_endpoints'] == ENDPOINTS,
                'all and only the three original public declarations')
        require(self.source_file(row['audit_file']).read_text() == 'import ' + MODULES[0] + '\n' +
                ''.join('#print axioms ' + n + '\n' for n in ENDPOINTS), 'exact imported public axiom audit')
        self.sources = {MODULES[0]: source}
        require(len(p['dependencies']) == p['dependency_count'] == 78 and
                len({r['module'] for r in p['dependencies']}) == 78, 'original 78 accepted dependencies')
        require(Counter(r['evidence'] for r in p['dependencies']) == {
            'A6 original ledger': 26, 'Gate12 original accepted report; exact source/object key reused': 52},
            'unchanged original acceptance provenance')
        require(self.source_file('accepted-closure.json').stat().st_size == 115008 and
                file_sha(self.source_file('accepted-closure.json')) ==
                    '0b6ff06839187e7ec0d9812672d07efbe38540358a20f19ba8971281ceb1593d',
                'immutable independently reviewed padded-only closure map')
        self.check_closure(False)
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for path in p['prepared_files']:
            dest = self.output / 'frozen_packet' / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_file(path), dest)
        for name in p['shared_helpers']:
            dest = self.output / 'frozen_packet/shared_helpers' / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(HELPERS / name, dest)
        self.report.update(candidate_module_count=1, audited_declaration_count=3,
                           preparation_hold=p['preparation_hold'])
        self.save()

    def check_closure(self, use_restored):
        rows = self.p['dependencies'] + self.p['upstream_modules'] + \
               [self.p['generic_module']] + self.p['modules']
        graph = {r['module']: r['imports'] for r in rows}
        require(len(graph) == len(rows) == 83, 'one complete 83-module padded namespace')
        accepted_map = json.loads(self.source_file('accepted-closure.json').read_text())['nodes']
        require({name: row['imports'] for name, row in accepted_map.items()} == graph,
                'every project edge agrees with the independently reviewed accepted closure')
        for row in self.p['dependencies']:
            node = accepted_map[row['module']]
            require(all(node[k] == row[k] for k in ['accepted_kernel_key', 'evidence', 'files']),
                    'unchanged original dependency tuples agree with the accepted map')
        for group in ['accepted_R13', 'accepted_generic']:
            for row in self.p[group]['components']:
                node = accepted_map[row['module']]
                require(all(node[k] == row[k] for k in ['source_sha256', 'object_sha256', 'object_bytes']),
                        'actual accepted research objects agree with the independent map')
        pending, seen = [MODULES[0]], set()
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            if module not in graph:
                require(module in ['Std', 'Lean', 'Init'] or
                        module.startswith(('Std.', 'Lean.', 'Init.')), 'no unknown proof dependency')
                continue
            seen.add(module)
            direct = graph[module]
            if use_restored and module not in MODULES:
                require(module in self.restored_sources, 'every accepted component source staged')
                observed = imports(self.restored_sources[module])
                is_project = lambda n: n.startswith(('P196.', 'P196Research13.', 'P196Research70.'))
                require([n for n in observed if is_project(n)] == [n for n in direct if is_project(n)],
                        'exact restored project-import edges')
                direct = observed
            pending.extend(direct)
        require(seen == set(graph), 'exact complete transitive padded-only closure')
        self.report['exact_transitive_dependency_count'] = 82

    def release_requirements(self):
        if self.p['preparation_hold'] or self.p['reviewed_clock_run'] is None:
            raise Hold('Padded release requires the completed clock history to be explicitly reviewed')
        for label in ['accepted_R13', 'accepted_generic']:
            group = self.p[label]
            require(group is not None and group['final'] is None and
                    set(group['artifacts']) == {r['origin'] for r in group['components']},
                    'all required actual component origins are explicit')
            for name, artifact in group['artifacts'].items():
                require(re.fullmatch(r'[A-Za-z0-9_]+', name) is not None, 'simple origin label')
                require(artifact['expected_conclusion'] in ['success', 'failure'] and
                        artifact['run_attempt'] == 1, 'explicit original completed run result')
                require(all(re.fullmatch(r'[0-9a-f]{64}', artifact[k]) is not None for k in
                    ['zip_sha256', 'receipt_sha256', 'pins_sha256']) and
                    re.fullmatch(r'[0-9a-f]{40}', artifact['source_commit']) is not None,
                    'complete immutable artifact identity pins')
        clock = self.p['reviewed_clock_run']
        require(clock['role'] == 'completed_clock_gate' and isinstance(clock['run_id'], int) and
                clock['expected_conclusion'] in ['success', 'failure'] and clock['run_attempt'] == 1 and
                re.fullmatch(r'[0-9a-f]{40}', clock['source_commit']) is not None,
                'explicit completed prior clock scope without an automatic retry bypass')

    def dedup(self):
        self.release_requirements()
        require(os.environ.get('GITHUB_ACTIONS') == 'true' and
                os.environ.get('GITHUB_REF') == self.p['workflow_ref'] and
                os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'one hosted run, no automatic rerun')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        require(runs['total_count'] <= 100, 'complete bounded workflow history')
        prior = [r for r in runs['workflow_runs'] if r['id'] != current]
        generic = self.p['reviewed_prior_workflow_runs']
        require(generic == [{'run_id': 51661571083,
                'source_commit': 'dc53c700088e861fd5e5075306cfb2ef75238595',
                'role': 'accepted_generic_gate', 'status': 'completed',
                'conclusion': 'success', 'run_attempt': 1}], 'exact accepted generic predecessor')
        empty = self.p['reviewed_empty_clock_run']
        require(empty == {'run_id': 51667256112,
                'source_commit': '98cf45c67e8b52f0ba2dcfea8c55ca08088b05bb',
                'role': 'zero_job_clock_validation_failure', 'expected_conclusion': 'failure'},
                'only the observed zero-job clock workflow failure is exempted')
        reviewed = generic + [empty, self.p['reviewed_clock_run']]
        require(len(reviewed) == len({r['run_id'] for r in reviewed}) and
                {r['id'] for r in prior} == {r['run_id'] for r in reviewed},
                'every prior execution explicitly reviewed; any prior padded attempt blocks')
        for pin in reviewed:
            found = next(r for r in prior if r['id'] == pin['run_id'])
            conclusion = 'success' if pin['role'] == 'accepted_generic_gate' else pin['expected_conclusion']
            require(found['head_sha'] == pin['source_commit'] and found['status'] == 'completed' and
                    found['conclusion'] == conclusion and found['run_attempt'] == 1,
                    'previous scope completed at the reviewed immutable revision')
        jobs = self.api('/actions/runs/51667256112/jobs?per_page=100')
        artifacts = self.api('/actions/runs/51667256112/artifacts?per_page=100')
        require(jobs['total_count'] == 0 and jobs['jobs'] == [] and
                artifacts['total_count'] == 0 and artifacts['artifacts'] == [],
                'the exempted workflow failure actually started zero jobs and produced no artifact')
        self.report['dedup'] = {'current_run': current, 'reviewed_previous_runs': reviewed,
                               'empty_run_jobs': jobs, 'empty_run_artifacts': artifacts}
        self.save()

    def restore_components(self):
        self.restore_component_group('accepted_R13', self.p['upstream_modules'], None)
        self.restore_component_group('accepted_generic', [self.p['generic_module']], None)

    def verify_consumers(self):
        require(set(self.component_object_pins) == set(R13 + [GENERIC]), 'four accepted imports only')
        self.report['dependency_snapshot_before_native'] = self.dependency_snapshot()
        self.save()
        self.check_closure(True)
        self.verify_module(self.p['modules'][0], 'padded_00')
        require(self.report['proof_module_compilations'] == self.report['mathematical_module_replays'] ==
                self.report['imported_audit_compilations'] == 1 and
                self.report['native_processes_started'] == 3, 'exact finite padded-only native scope')
        require(self.report['legacy_recovery_compilations'] == self.report['legacy_recovery_replays'] ==
                self.report['legacy_imported_audit_compilations'] == 0, 'no legacy stages')
        self.report['dependency_snapshot_after_native'] = self.dependency_snapshot()
        require(self.report['dependency_snapshot_after_native'] == self.report['dependency_snapshot_before_native'] and
                file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                'accepted imports and official tools remain unchanged')
        self.report.update(status='R70_PADDED_GATE_PASSED', phase='complete',
            all_requested_module_gates_passed=True, canonical_whole_project_pass=False,
            dependency_proof_compilations=0, dependency_replays=0,
            accepted_research_objects_reused=4, original_accepted_objects_reused=78,
            p196_proved_or_disproved=False)
        self.save()




def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', required=True)
    parser.add_argument('--output', required=True)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--validate-only', action='store_true')
    modes.add_argument('--release-check', action='store_true')
    modes.add_argument('--component-identity-only', action='store_true')
    parser.add_argument('--local-inputs')
    args = parser.parse_args()
    args.identity_only = args.component_identity_only
    gate = Gate(args)
    code = 0
    try:
        gate.preflight()
        if args.validate_only:
            gate.report.update(status='SOURCE_PREFLIGHT_ONLY_NO_NATIVE', phase='complete')
        elif args.component_identity_only:
            gate.object_root = gate.work / 'objects'
            gate.object_root.mkdir()
            gate.restored_sources = {}
            gate.restore_components()
            gate.report.update(status='COMPONENT_BYTE_IDENTITY_ONLY_NO_NATIVE', phase='complete')
        else:
            gate.dedup()
            if args.release_check:
                gate.report.update(status='RELEASE_PREFLIGHT_ONLY_NO_NATIVE', phase='complete')
            else:
                gate.restore_p196()
                gate.restore_components()
                gate.check_closure(True)
                gate.restore_runtime()
                gate.verify_consumers()
    except Hold as exc:
        gate.report.update(status='HELD_NO_NATIVE', error=str(exc))
        code = 2
    except Exception as exc:
        gate.report.update(status='FAILED', error=type(exc).__name__ + ': ' + str(exc))
        (gate.output / 'python_error.log').write_text(traceback.format_exc())
        code = 1
    finally:
        gate.preserve_partial_objects()
        for z, _, _, _ in gate.component_archives.values():
            z.close()
        gate.report['finished_at_utc'] = utc_now()
        gate.save()
    print(gate.report['status'])
    if code:
        print(gate.report.get('error', 'gate did not pass'), file=sys.stderr)
    return code


if __name__ == '__main__':
    raise SystemExit(main())
