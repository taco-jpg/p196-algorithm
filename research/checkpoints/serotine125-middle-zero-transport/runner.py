#!/usr/bin/env python3
"""Held one-module zero transport gate; accepted imports are never recompiled."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import shutil
import sys
import traceback

HELPERS = Path(__file__).resolve().parent / 'shared_helpers'
sys.path.insert(0, str(HELPERS))
from reviewed_runner import Gate as ReviewedGate, Hold, imports, parse_axioms, utc_now
from runtime_reuse import digest, file_sha, require
from lean_source import strip as strip_lean_comments
from carrier_imports import CarrierImports

MODULES = ['P196Research70.BMiddleFourZeroTransport']
ENDPOINTS = [MODULES[0] + '.middle_four_zero_current']
ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']
LIMITS = {'address_space_bytes': 8589934592, 'cpu_seconds': 600,
          'wall_seconds': 600, 'stack_bytes': 67108864, 'kernel_processes': 1}
SCOPE = {'consumer_modules': 1, 'consumer_public_theorems': 1,
         'original_accepted_dependencies': 78, 'accepted_r13_components': 3,
         'accepted_dependency_modules': 81, 'accepted_dependency_bindings': 240,
         'complete_object_namespace_modules': 82, 'native_stages_max': 3,
         'native_stages_sequential': True, 'accepted_dependency_native_stages': 0}


class Gate(CarrierImports, ReviewedGate):
    def __init__(self, args):
        super().__init__(args)
        self.carrier_root = Path(args.carrier_root) if args.carrier_root else None
        self.original_archives = {}
        self.report['reviewed_runner_sha256'] = self.report['runner_sha256']
        self.report['runner_sha256'] = file_sha(__file__)
        self.report.update(profile='middle_four_zero_transport',
            dependency_proof_compilations=0, dependency_replays=0,
            original_dependency_compilations=0, original_dependency_replays=0,
            accepted_research_dependency_compilations=0,
            accepted_research_dependency_replays=0, legacy_recovery_compilations=0,
            legacy_recovery_replays=0, dependency_snapshots_by_stage=[])
        self.save()

    def run_native(self, label, command, cwd, env):
        require(not self.p['preparation_hold'] and 'dedup' in self.report and
                self.report['native_processes_started'] < 3 and
                label in ['middle_zero_00_' + MODULES[0] + '_' + s
                          for s in ['compile', 'replay', 'imported_audit']],
                'released bounded target-only native scope')
        require(file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'] and
                file_sha(self.checker) == self.p['runtime']['checker_sha256'],
                'unchanged official tools before every stage')
        before = self.dependency_snapshot()
        require(before == self.report['dependency_snapshot_before_native'],
                'all accepted files unchanged before every target stage')
        stage = {'label': label, 'before': before}
        self.report['dependency_snapshots_by_stage'].append(stage)
        self.save()
        resource.setrlimit(resource.RLIMIT_STACK, (LIMITS['stack_bytes'],) * 2)
        try:
            return super().run_native(label, command, cwd, env)
        finally:
            stage['after'] = self.dependency_snapshot()
            stage['unchanged'] = stage['after'] == stage['before']
            self.save()
            require(stage['unchanged'], 'all accepted files unchanged after actual target stage')

    def preflight(self):
        p = self.p
        require(p['schema'] == 'p196-r125-middle-four-zero-transport-v1' and
                p['profile'] == 'middle_four_zero_transport', 'fixed one-endpoint schema')
        require(p['repository'] == 'taco-jpg/p196-algorithm' and
                p['workflow_file'] == 'serotine125-middle-zero-transport.yml' and
                p['workflow_ref'] == 'refs/heads/ci/serotine125-middle-zero-transport' and
                p['gate_namespace'] == 'p196-r125-middle-four-zero-transport-native',
                'new exact root125 workflow, branch and task namespace')
        require(p['scope'] == SCOPE and p['module_count'] == 1 and
                [r['module'] for r in p['modules']] == MODULES, 'one new module and endpoint')
        require(p['toolchain'] == p['runtime']['toolchain'] == 'leanprover/lean4:v4.19.0' and
                p['resource_limits'] == LIMITS and p['allowed_axioms'] == ALLOWED and
                not any(p['claims'].values()), 'strict limits, official toolchain, no broader claims')
        require(p['prior_source_checkpoint'] == 'bea628c9e7802c57b81e2b11b87e406625d96fab' and
                p['accepted_carrier']['source_commit'] == 'c2f4789a03824b830e861e4d882c75de8e81aa88',
                'immutable source and accepted carrier provenance')
        require(set(p['shared_helpers']) == {'reviewed_runner.py', 'runtime_reuse.py',
                'accepted_objects.py', 'lean_source.py'}, 'four unchanged reviewed helpers')
        for name, sha in p['shared_helpers'].items():
            require(file_sha(HELPERS / name) == sha, 'unchanged helper: ' + name)
        for path, sha in p['prepared_files'].items():
            require(file_sha(self.source_file(path)) == sha, 'frozen packet file: ' + path)
        require(file_sha(self.source_file('inputs/SOURCE_OBJECT_MANIFEST.json')) ==
                p['accepted_carrier']['manifest_sha256'] ==
                '1303108d608e24d4d56af5de56c7d57496f17a992d633668a3590e3d802a1b67' and
                file_sha(self.source_file('inputs/TRANSPORT_INDEX.json')) ==
                '06702cfc6036124254827cba0aa08afadcbeb96cfe34585711e56c4aeb4ca681' and
                file_sha(self.source_file('inputs/CARRIER_MEMBER_INVENTORY.json')) ==
                '8a024f0dfd759d40d693e57aa0fcae28f37b8959cfbda9b83a307b602630b8a9',
                'unchanged original accepted carrier inputs')
        row = p['modules'][0]
        raw = self.source_file(row['source_file']).read_bytes()
        require(len(raw) == row['source_bytes'] == 2088 and digest(raw) == row['source_sha256'] ==
                '618077131746b91b99733d059f551cbf9aa9a0d1415c7cc06482a1f22615c7bf',
                'exact author source; no proof edit in preparation')
        source = raw.decode()
        code = strip_lean_comments(source)
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b', code),
                'no unchecked proof command')
        require(imports(source) == row['imports'] == ['P196Research13.BMiddleActual'] and
                row['namespace'] == MODULES[0] and row['allowed_axioms'] == ALLOWED and
                row['compile_mode'] == 'fresh_compile', 'sole accepted direct import')
        names = re.findall(r'(?m)^[ \t]*(?:theorem|lemma|def|abbrev)[ \t]+([^\s:(]+)', code)
        require([row['namespace'] + '.' + n for n in names] ==
                row['audited_endpoints'] == ENDPOINTS, 'all and only one public declaration')
        audit = self.source_file(row['audit_file']).read_bytes()
        require(len(audit) == 708 and digest(audit) == row['audit_sha256'] ==
                'b1cf8ad6ab18d58d4b9f58c9fec9af5b6472d6d1a59d689b6d933fcbac2150ad' and
                imports(audit.decode()) == MODULES and
                re.findall(r'(?m)^#print axioms ([^\s]+)$', audit.decode()) == ENDPOINTS,
                'exact complete intended-type harness and imported axiom audit')
        self.sources = {MODULES[0]: source}
        self.closure_metadata()
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for path in p['prepared_files']:
            target = self.output / 'frozen_packet' / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_file(path), target)
        self.report.update(candidate_module_count=1, audited_declaration_count=1,
                           preparation_hold=p['preparation_hold'])
        self.save()

    def dedup(self):
        if self.p['preparation_hold']:
            raise Hold('One-endpoint zero transport gate remains held for independent review')
        require(os.environ.get('GITHUB_ACTIONS') == 'true' and
                os.environ.get('GITHUB_REPOSITORY') == self.p['repository'] and
                os.environ.get('GITHUB_REF') == self.p['workflow_ref'] and
                os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'one authorized first hosted attempt')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        require(runs['total_count'] == len(runs['workflow_runs']) == 1 and
                runs['workflow_runs'][0]['id'] == current and
                runs['workflow_runs'][0]['head_sha'] == os.environ['GITHUB_SHA'],
                'unique fresh workflow; any prior run blocks repetition')
        self.report['dedup'] = {'current_run': current, 'prior_runs': 0,
                               'gate_namespace': self.p['gate_namespace']}
        self.save()

    def verify_consumers(self):
        self.report['dependency_snapshot_before_native'] = self.dependency_snapshot()
        require(len(list(self.object_root.rglob('*.olean'))) == 81,
                'exact accepted namespace before fresh target')
        self.save()
        self.verify_module(self.p['modules'][0], 'middle_zero_00')
        require(self.report['proof_module_compilations'] == self.report['mathematical_module_replays'] ==
                self.report['imported_audit_compilations'] == 1 and
                self.report['native_processes_started'] == 3, 'exactly three new target stages')
        self.report['dependency_snapshot_after_native'] = self.dependency_snapshot()
        require(self.report['dependency_snapshot_after_native'] ==
                self.report['dependency_snapshot_before_native'] and
                len(list(self.object_root.rglob('*.olean'))) == 82 and
                file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                'complete namespace and official tools unchanged')
        self.report.update(status='R125_MIDDLE_FOUR_ZERO_TRANSPORT_GATE_PASSED', phase='complete',
            all_requested_module_gates_passed=True, canonical_whole_project_pass=False,
            dependency_proof_compilations=0, dependency_replays=0,
            accepted_research_objects_reused=3, original_accepted_objects_reused=78,
            p196_proved_or_disproved=False)
        self.save()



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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--carrier-root')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--validate-only', action='store_true')
    modes.add_argument('--release-check', action='store_true')
    modes.add_argument('--dependency-identity-only', action='store_true')
    args = parser.parse_args()
    args.identity_only = args.dependency_identity_only
    args.local_inputs = None
    gate = Gate(args)
    code = 0
    try:
        gate.preflight()
        if args.validate_only:
            gate.report.update(status='SOURCE_PREFLIGHT_ONLY_NO_NATIVE', phase='complete')
        elif args.dependency_identity_only:
            gate.restore_carrier()
            gate.report['dependency_snapshot_identity_only'] = gate.dependency_snapshot()
            require(gate.report['native_processes_started'] == 0, 'data-only intake has no native stage')
            gate.report.update(status='DEPENDENCY_IDENTITY_ONLY_NO_NATIVE', phase='complete')
        else:
            gate.dedup()
            if args.release_check:
                gate.report.update(status='RELEASE_PREFLIGHT_ONLY_NO_NATIVE', phase='complete')
            else:
                gate.restore_carrier()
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
        for z in gate.original_archives.values():
            z.close()
        gate.report['finished_at_utc'] = utc_now()
        gate.save()
    print(gate.report['status'])
    if code:
        print(gate.report.get('error', 'gate did not pass'), file=sys.stderr)
    return code


if __name__ == '__main__':
    raise SystemExit(main())

