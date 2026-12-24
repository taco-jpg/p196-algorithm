#!/usr/bin/env python3
"""Held common-time guard; one new endpoint with85 accepted imports."""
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

HELPERS = Path(__file__).resolve().parent.parent / 'consumer_gate'
sys.path.insert(0, str(HELPERS))
from reviewed_runner import Gate as ReviewedGate, Hold, imports, parse_axioms, utc_now
from runtime_reuse import digest, file_sha, require
from lean_source import strip as strip_lean_comments
from component_imports import ComponentImports
from clock_imports import ClockImports

MODULES = ['P196Research70.BSharpFrontierTime']
ENDPOINTS = [MODULES[0] + '.' + n for n in
             ['actual196_sharp_frontier_time']]
R13 = ['P196Research13.' + n for n in
       ['BDeltaOneFullWord', 'BDeltaOneExactValue']]
CLOCK = 'P196Research70.BDeltaOneClockResidue'
LEGACY = ['P196.ExactModulo99Periods.Arithmetic', 'P196.Agent119EightFamilies.TemporalResidues',
          'P196.Drafts.Agent1CeilhalfVerification.PairWeights', 'P196.ExactModulo99Periods.Main']
ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']
LIMITS = {'address_space_bytes': 8589934592, 'cpu_seconds': 600,
          'wall_seconds': 600, 'stack_bytes': 67108864, 'kernel_processes': 1}

SCOPE = {'consumer_modules': 1, 'consumer_public_theorems': 1,
         'original_accepted_dependencies': 78, 'upstream_r13_modules': 2,
         'accepted_legacy_modules': 4, 'accepted_clock_modules': 1,
         'complete_object_namespace_modules': 86, 'native_stages_max': 3,
         'native_stages_sequential': True}

class Gate(ClockImports, ComponentImports, ReviewedGate):
    def __init__(self, args):
        super().__init__(args)
        self.report['reviewed_runner_sha256'] = self.report['runner_sha256']
        self.report['runner_sha256'] = file_sha(__file__)
        self.report['runner_file'] = 'runner.py'
        self.report.update(profile='sharp_frontier_time', accepted_components=[], legacy_modules=[],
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


    def verify_module(self, row, prefix):
        module = row['module']
        source = (self.object_root / Path(*module.split('.'))).with_suffix('.lean')
        source.parent.mkdir(parents=True, exist_ok=True)
        require(not source.exists(), 'fresh consumer source never overwrites an import')
        source.write_bytes(self.source_file(row['source_file']).read_bytes())
        require(file_sha(source) == row['source_sha256'], 'exact source before actual compilation')
        obj = source.with_suffix('.olean')
        require(not obj.exists(), 'compile only a fresh consumer or missing established object')
        state = {'module': module, 'source_sha256': row['source_sha256'],
                 'compile_mode': 'fresh_compile',
                 'status': 'STARTING', 'new_mathematical_credit': True}
        self.report['modules'].append(state)
        label = prefix + '_' + module
        env = os.environ.copy()
        env.pop('GITHUB_TOKEN', None)
        env.update(LEAN_PATH=str(self.object_root), LEAN_SYSROOT=str(self.sysroot),
                   LEAN_NUM_THREADS='1', KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1')
        env['PATH'] = str(self.sysroot / 'bin') + ':' + env['PATH']
        lean = str(self.sysroot / 'bin/lean')
        self.run_native(label + '_compile', [lean, '-j1', '-DwarningAsError=true',
            '--root=' + str(self.object_root), '-o', str(obj), str(source)], self.object_root, env)
        self.report['proof_module_compilations'] += 1
        state['compile_status'] = 'FRESH_COMPILE_PASSED'
        require(obj.is_file() and not obj.is_symlink() and file_sha(source) == row['source_sha256'],
                'real compiler output from unchanged source')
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
        self.run_native(label + '_replay', [str(self.checker), module], self.object_root, env)
        require(file_sha(obj) == object_hash, 'same object after official kernel replay')
        state['object_sha256_after_replay'] = object_hash
        self.report['mathematical_module_replays'] += 1
        audits = self.work / 'imported_audits'
        audits.mkdir(exist_ok=True)
        audit = audits / (module.replace('.', '_') + 'ImportedAudit.lean')
        require(not audit.exists(), 'one immutable imported-audit input')
        audit.write_bytes(self.source_file(row['audit_file']).read_bytes())
        exported_audit = self.output / 'generated_imported_audits' / audit.name
        exported_audit.parent.mkdir(exist_ok=True)
        shutil.copyfile(audit, exported_audit)
        require(file_sha(audit) == row['audit_sha256'] == file_sha(exported_audit),
                'actual generated full-type audit is exported byte for byte')
        state.update(imported_audit_input_sha256=file_sha(audit),
                     imported_audit_artifact=str(exported_audit.relative_to(self.output)))
        self.save()
        log = self.run_native(label + '_imported_audit',
            [lean, '-j1', '-DwarningAsError=true', '--root=' + str(audits), str(audit)], audits, env)
        findings = parse_axioms(log.read_text())
        require(set(findings) == set(row['audited_endpoints']) and
                all(set(xs) <= set(ALLOWED) for xs in findings.values()),
                'every exact public name audited with standard axioms only')
        self.report['imported_audit_compilations'] += 1
        require(file_sha(source) == row['source_sha256'] and file_sha(obj) == object_hash and
                file_sha(audit) == row['audit_sha256'] == file_sha(exported_audit),
                'same source, compiler object and exported full-type audit throughout')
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
        require(p['schema'] == 'p196-r70-sharp-frontier-time-v1' and
                p['profile'] == 'sharp_frontier_time', 'fixed common-time-guard schema')
        require([r['module'] for r in p['modules']] == MODULES and p['module_count'] == 1 and
                [r['module'] for r in p['upstream_modules']] == R13 and
                [r['module'] for r in p['accepted_legacy_modules']] == LEGACY and
                p['accepted_clock_module']['module'] == CLOCK, 'one new target and exact accepted closure')
        require(not any(k in p for k in ['legacy_cache', 'legacy_modules', 'accepted_full92af',
                'accepted_temporal_carrier', 'accepted_generic']), 'no cache or old native recovery path')
        require(p['toolchain'] == p['runtime']['toolchain'] == 'leanprover/lean4:v4.19.0' and
                p['resource_limits'] == LIMITS, 'same official toolchain and native limits')
        require(p['allowed_axioms'] == ALLOWED and not any(p['claims'].values()),
                'only standard axioms and no broader claims')
        require(p['workflow_file'] == 'serotine70-sharp-frontier-time.yml' and
                p['workflow_ref'] == 'refs/heads/research/serotine70-middle-consumers-20261224' and
                p['gate_namespace'] == 'p196-r70-sharp-frontier-time-20261224',
                'same sole finite branch and fresh exact workflow namespace')
        require(p['scope'] == SCOPE, 'one endpoint,85 accepted imports,three new stages')
        require(len(p['shared_helpers']) == 4, 'all four reviewed helpers')
        for name, expected in p['shared_helpers'].items():
            require(name in ['reviewed_runner.py', 'accepted_objects.py', 'runtime_reuse.py', 'lean_source.py']
                    and file_sha(HELPERS / name) == expected, 'unchanged shared helper')
        for path, expected in p['prepared_files'].items():
            require(file_sha(self.source_file(path)) == expected, 'exact frozen gate input')
        row = p['modules'][0]
        raw = self.source_file(row['source_file']).read_bytes()
        require(len(raw) == row['source_bytes'] == 1154 and
                digest(raw) == row['source_sha256'] ==
                'd876b7783cfadbc86c93f9c98cb7e78911895f0c5c82c503f1e0ac9892531259',
                'unchanged author-reviewed common-guard source')
        source = raw.decode()
        code = strip_lean_comments(source)
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b', code),
                'no unchecked proof command')
        require(imports(source) == row['imports'] == [CLOCK] and
                row['allowed_axioms'] == ALLOWED and row['compile_mode'] == 'fresh_compile',
                'exact sole accepted Clock import')
        declarations = re.findall(r'(?m)^[ \t]*(?:@\[[^\n]*\][ \t]*)?'
            r'(?:noncomputable[ \t]+)?(?:theorem|lemma|def|abbrev)[ \t]+([^\s:(]+)', code)
        require(row['namespace'] == MODULES[0] and
                [row['namespace'] + '.' + n for n in declarations] ==
                row['audited_endpoints'] == ENDPOINTS, 'all and only one public endpoint')
        audit = self.source_file(row['audit_file']).read_bytes()
        require(len(audit) == 686 and digest(audit) == row['audit_sha256'] ==
                '610ca078ff0914ce2343c96424636fadd143027e6d8d3720d40290832e105af7',
                'exact reviewed complete intended-type harness')
        require(imports(audit.decode()) == MODULES and
                re.findall(r'(?m)^#print axioms ([^\s]+)$', audit.decode()) == ENDPOINTS,
                'one full-type imported check and exact public axiom audit')
        self.sources = {MODULES[0]: source}
        require(len(p['dependencies']) == p['dependency_count'] == 78 and
                len({r['module'] for r in p['dependencies']}) == 78, 'original78 accepted dependencies')
        require(Counter(r['evidence'] for r in p['dependencies']) == {
            'A6 original ledger': 26, 'Gate12 original accepted report; exact source/object key reused': 52},
            'unchanged original dependency provenance')
        require(file_sha(self.source_file('accepted-clock-closure.json')) ==
                'e73f931de5e16deee8c74325b5164b09bea45882150bced84f7e67c873283609',
                'exact85-node accepted Clock closure map')
        self.check_closure(False)
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for path in p['prepared_files']:
            target = self.output / 'frozen_packet' / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_file(path), target)
        for name in p['shared_helpers']:
            target = self.output / 'frozen_packet/shared_helpers' / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(HELPERS / name, target)
        self.report.update(candidate_module_count=1, audited_declaration_count=1,
                           preparation_hold=p['preparation_hold'])
        self.save()

    def check_closure(self, use_restored):
        rows = self.p['dependencies'] + self.p['upstream_modules'] + \
               self.p['accepted_legacy_modules'] + [self.p['accepted_clock_module']] + self.p['modules']
        graph = {r['module']: r['imports'] for r in rows}
        require(len(graph) == len(rows) == 86, 'complete86-module consumer namespace')
        accepted = json.loads(self.source_file('accepted-clock-closure.json').read_text())['nodes']
        require({n: r['imports'] for n, r in accepted.items()} ==
                {n: edges for n, edges in graph.items() if n not in MODULES},
                'exact85 accepted import edges')
        for row in self.p['dependencies']:
            require(all(accepted[row['module']][k] == row[k] for k in
                        ['accepted_kernel_key', 'evidence', 'files']),
                    'unchanged original78 accepted tuples')
        for row in self.p['accepted_R13']['components']:
            node = accepted[row['module']]
            require(all(node[k] == row[k] for k in ['source_sha256', 'object_sha256', 'object_bytes']),
                    'same separately accepted R13 objects')
        products = self.p['accepted_clock']['products']
        require(set(products) == set(LEGACY + [CLOCK]), 'only original Clock and four legacy products')
        for module, row in products.items():
            node = accepted[module]
            require(all(node[k] == row[k] for k in node if k != 'module'),
                    'exact existing accepted Clock source/object/trace products')
        todo, seen = [MODULES[0]], set()
        while todo:
            module = todo.pop()
            if module in seen:
                continue
            if module not in graph:
                require(module in ['Std', 'Lean', 'Init'] or
                        module.startswith(('Std.', 'Lean.', 'Init.')), 'only official runtime imports')
                continue
            seen.add(module)
            direct = graph[module]
            if use_restored and module not in MODULES:
                require(module in self.restored_sources, 'every accepted source restored')
                observed = imports(self.restored_sources[module])
                project = lambda n: n.startswith(('P196.', 'P196Research13.', 'P196Research70.'))
                require([n for n in observed if project(n)] == [n for n in direct if project(n)],
                        'actual accepted sources match every project edge')
                direct = observed
            todo.extend(direct)
        require(seen == set(graph), 'minimal complete transitive closure')
        self.report['exact_transitive_dependency_count'] = 85

    def release_requirements(self):
        if self.p['preparation_hold']:
            raise Hold('Common time guard remains held for coordinated review and release')
        require(re.fullmatch(r'[0-9a-f]{40}', self.p['prior_source_checkpoint']) is not None,
                'immutable source checkpoint')
        group = self.p['accepted_R13']
        require(group is not None and group['final'] is None and
                set(group['artifacts']) == {r['origin'] for r in group['components']},
                'actual required R13 component origins only')
        for name, pin in group['artifacts'].items():
            require(re.fullmatch(r'[A-Za-z0-9_]+', name) is not None and
                    pin['expected_conclusion'] in ['success', 'failure'] and pin['run_attempt'] == 1,
                    'exact original completed R13 component run')
            require(all(re.fullmatch(r'[0-9a-f]{64}', pin[k]) is not None for k in
                        ['zip_sha256', 'receipt_sha256', 'pins_sha256']),
                    'complete original R13 artifact identities')
        clock = self.p['accepted_clock']
        require(clock['artifact_id'] == 17800857807 and clock['run_id'] == 51667924997 and
                clock['run_attempt'] == 1 and clock['expected_conclusion'] == 'success' and
                clock['source_commit'] == '5c91efaa8a89c92c6259fc3d3906b508b424cdac' and
                clock['zip_bytes'] == 6962650 and clock['zip_sha256'] ==
                '1261ce1dc188936ecfc1f32ca251da10d74dd417496c2ac4be5e72662fb495c4',
                'actual accepted Clock artifact; no recovery fallback')

    def dedup(self):
        self.release_requirements()
        require(os.environ.get('GITHUB_ACTIONS') == 'true' and
                os.environ.get('GITHUB_REF') == self.p['workflow_ref'] and
                os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'one coordinated first hosted attempt')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        require(runs['total_count'] == len(runs['workflow_runs']) == 1 and
                runs['workflow_runs'][0]['id'] == current and
                runs['workflow_runs'][0]['head_sha'] == os.environ['GITHUB_SHA'],
                'fresh finite workflow; every prior run blocks repetition')
        self.report['dedup'] = {'current_run': current, 'prior_runs': 0,
                               'gate_namespace': self.p['gate_namespace']}
        self.save()

    def restore_components(self):
        self.restore_component_group('accepted_R13', self.p['upstream_modules'], None)
        self.restore_clock_imports()

    def verify_consumers(self):
        require(set(self.component_object_pins) == set(R13 + LEGACY + [CLOCK]),
                'seven accepted imports beyond original78 only')
        self.report['dependency_snapshot_before_native'] = self.dependency_snapshot()
        require(len(self.report['dependency_snapshot_before_native']) == 249,
                'all249 accepted import files before target')
        self.save()
        self.check_closure(True)
        self.verify_module(self.p['modules'][0], 'sharp_time_00')
        require(self.report['proof_module_compilations'] == self.report['mathematical_module_replays'] ==
                self.report['imported_audit_compilations'] == 1 and
                self.report['native_processes_started'] == 3, 'exact three new target stages')
        require(self.report['legacy_recovery_compilations'] == self.report['legacy_recovery_replays'] ==
                self.report['legacy_imported_audit_compilations'] == 0, 'no old native work')
        self.report['dependency_snapshot_after_native'] = self.dependency_snapshot()
        require(self.report['dependency_snapshot_after_native'] ==
                self.report['dependency_snapshot_before_native'] and
                file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                'all accepted imports and official tools unchanged')
        self.report.update(status='R70_SHARP_FRONTIER_TIME_GATE_PASSED', phase='complete',
            all_requested_module_gates_passed=True, canonical_whole_project_pass=False,
            dependency_proof_compilations=0, dependency_replays=0,
            accepted_research_objects_reused=3, accepted_legacy_objects_reused=4,
            original_accepted_objects_reused=78, p196_proved_or_disproved=False)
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
