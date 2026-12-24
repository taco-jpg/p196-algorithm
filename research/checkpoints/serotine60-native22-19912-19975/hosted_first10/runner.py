#!/usr/bin/env python3
"""Continue the unchanged first10 scope using three retained accepted objects.

The previous runner and runtime controller are copied byte-for-byte. This
subclass removes every completed module from the native schedule, validates
the exact two-run history, and restores the original accepted objects. Default
operation performs only source/evidence checks; a held profile cannot execute.
"""
import argparse
import fcntl
import io
import json
import os
from pathlib import Path
import re
import zipfile

from portable_common import (ALLOWED_AXIOMS, LIMITS, STRICT_FLAGS, audit_text,
    digest, file_sha, imports, pin, require, safe_member, save_json,
    source_endpoints, uncomment, verify)
from previous_runner import (Gate as OriginalGate, MODULES, DEPENDENCIES,
    STAGES, child_identity, link, now)

REUSED_MODULES = MODULES[:3]
REMAINING_MODULES = MODULES[3:]
PREVIOUS_RUN_IDS = {51655127097, 51656787785}
RECOVERY_STATUS = 'EXACT_ACTUAL_NATIVE_EVIDENCE_RECOVERED_NO_REEXECUTION'
SCHEMA = 'p196-r60-portable-first10-continuation-v1'


def bytes_pin(data):
    return {'bytes': len(data), 'sha256': digest(data)}


def write_exact(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not any(p.is_symlink() for p in [path, *path.parents]),
            'real retained-evidence directories')
    if path.exists():
        require(path.is_file() and path.read_bytes() == data, 'retained evidence changed')
    else:
        with path.open('xb') as stream:
            stream.write(data)


class Gate(OriginalGate):
    def preflight(self):
        require(self.p['schema'] == SCHEMA, 'continuation profile schema')
        require([r['module'] for r in self.p['targets']] == MODULES,
                'unchanged explicit ten-source scope')
        require(self.p['accepted_modules'] == DEPENDENCIES, 'exact five original dependencies')
        require(self.p['reused_modules'] == REUSED_MODULES and
                self.p['remaining_modules'] == REMAINING_MODULES,
                'three retained modules and seven new modules only')
        counts = [len(row['endpoints']) for row in self.p['targets']]
        require(counts == [2, 2, 24, 24, 24, 24, 21, 24, 21, 24] and
                self.p['endpoint_counts'] == {'total': 190, 'reused': 28, 'remaining': 162},
                'unchanged endpoint inventory')
        require(self.p['resource_limits'] == LIMITS and self.p['strict_flags'] == STRICT_FLAGS,
                'unchanged resource limits and strict flags')
        require(self.p['allowed_axioms'] == sorted(ALLOWED_AXIOMS), 'unchanged axiom policy')
        require(self.p['maximum_new_native_processes'] == 21 and
                self.p['prior_completed_native_processes'] == 9,
                'exact serial native process budget')
        for name, expected in self.p['prepared_files'].items():
            safe_member(name)
            verify(self.bundle / name, expected)
        verify(self.bundle / self.p['dependency_archive']['file'], self.p['dependency_archive'])
        for row in self.p['targets']:
            source = self.bundle / row['source_file']
            verify(source, row['source'])
            text = source.read_text()
            require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b|#eval|skipKernelTC',
                                  uncomment(text)), 'unchecked new source command')
            require(imports(text) == row['imports'] and source_endpoints(text) == row['endpoints'],
                    'frozen source imports and endpoints')
            audit = self.bundle / row['audit_file']
            verify(audit, row['audit'])
            require(audit.read_text() == audit_text(row['module'], row['endpoints']),
                    'unchanged imported endpoint audit source')
        self.load_prior_acceptance()
        if self.args.execute:
            require(self.args.pins_sha256 == self.pins_sha, 'explicit reviewed profile digest')
            require(not self.p['preparation_hold'], 'continuation held for independent review')
            require(bool(self.p['coordination_reference']), 'parent release coordination required')
            review_spec = self.p['independent_review']
            require(review_spec['status'] == 'PASS_CONTINUATION_STATIC_REVIEW',
                    'independent continuation review required')
            review_path = self.bundle / review_spec['file']
            verify(review_path, review_spec)
            review = json.loads(review_path.read_text())
            require(review['status'] == review_spec['status'] and
                    review['reviewed_pins_sha256'] == self.p['held_profile_sha256'] and
                    review['native_processes_started'] == 0 and review['network_requests'] == 0,
                    'exact held-profile static review')
            held_path = self.bundle / self.p['held_profile_file']
            require(file_sha(held_path) == self.p['held_profile_sha256'], 'original held profile bytes')
            held = json.loads(held_path.read_text())
            allowed_release_changes = {'preparation_hold', 'coordination_reference',
                                       'independent_review', 'held_profile_sha256', 'held_profile_file'}
            require(set(held) == set(self.p) and held['preparation_hold'] is True and
                    all(held[key] == self.p[key] for key in held if key not in allowed_release_changes),
                    'release may not alter reviewed execution or source scope')

    def load_prior_acceptance(self):
        spec = self.p['prior_hosted']
        require(spec['run_id'] == 51656787785 and spec['run_attempt'] == 1 and
                spec['artifact_id'] == 17797008510 and
                spec['source_commit'] == '16d7872e5461ef00363086f5400b3e5aeba31be7',
                'registered actual prior run')
        verify(self.bundle / spec['file'], spec)
        for key in ['recovery_receipt', 'member_manifest', 'recovery_review']:
            verify(self.bundle / spec[key]['file'], spec[key])
        recovery = json.loads((self.bundle / spec['recovery_receipt']['file']).read_text())
        require(recovery['status'] == RECOVERY_STATUS and
                recovery['run_id'] == spec['run_id'] and recovery['artifact_id'] == spec['artifact_id'] and
                recovery['run_attempt'] == 1 and recovery['source_commit'] == spec['source_commit'] and
                recovery['native_processes_in_original_run'] == 9 and
                recovery['native_processes_in_this_recovery'] == 0 and
                recovery['network_requests'] == 0 and not recovery['old_receipts_or_sources_modified'] and
                recovery['validated_module_count'] == 3 and recovery['validated_endpoint_count'] == 28,
                'exact evidence-only acceptance of three modules')
        require({k: recovery['actual_archive'][k] for k in ['bytes', 'sha256']} ==
                {k: spec[k] for k in ['bytes', 'sha256']}, 'recovery binds original actual ZIP')
        require(recovery['parser']['sha256'] == file_sha(self.bundle / 'typed_header_parser.py'),
                'independently reviewed recovered parser')
        independent = json.loads((self.bundle / spec['recovery_review']['file']).read_text())
        require(independent['status'] == 'PASS_STATIC_AND_ACTUAL_RETAINED_EVIDENCE_REVIEW_NO_NATIVE' and
                independent['recovery_receipt']['sha256'] == spec['recovery_receipt']['sha256'] and
                independent['parser']['sha256'] == recovery['parser']['sha256'] and
                independent['actual_archive']['sha256'] == spec['sha256'] and
                independent['reviewed_endpoints'] == 28 and independent['reviewed_native_stage_count'] == 9 and
                independent['new_native_processes'] == 0 and independent['network_calls'] == 0 and
                not independent['original_receipts_modified'],
                'independent review binds exact recovery receipt')
        require([row['module'] for row in recovery['modules']] == REUSED_MODULES,
                'exact prior accepted object list')
        manifest = json.loads((self.bundle / spec['member_manifest']['file']).read_text())
        wanted = {row['member']: row for row in manifest['members']}
        require(len(wanted) == len(manifest['members']), 'unique original ZIP members')
        with self.open_zip(self.bundle / spec['file']) as archive:
            require(set(archive.namelist()) == set(wanted), 'exact original ZIP member inventory')
            for name, expected in wanted.items():
                safe_member(name)
                require(not archive.getinfo(name).is_dir() and
                        bytes_pin(archive.read(name)) == {k: expected[k] for k in ['bytes', 'sha256']},
                        'original evidence member changed: ' + name)
            original_raw = archive.read('pins.json')
            require(digest(original_raw) == spec['pins_sha256'], 'actual executed profile')
            original = json.loads(original_raw)
            require(original_raw == (self.bundle / 'prior_hosted/origin-pins.json').read_bytes(),
                    'retained prior profile identical')
            outcome = json.loads(archive.read('run.json'))
            require(outcome['native_processes_started'] == 9 and
                    outcome['pins_sha256'] == spec['pins_sha256'] and
                    outcome['status'] == 'STOPPED_FIRST_FAILURE_OR_BOUND' and
                    [row['module'] for row in outcome['modules']] == REUSED_MODULES[:2],
                    'unchanged original partial-run report')
            zero = self.p['zero_native_predecessor']
            require({key: value for key, value in zero.items() if key != 'zip_member'} ==
                    original['zero_native_predecessor'], 'exact originally registered zero-native predecessor')
            require(bytes_pin(archive.read(zero['zip_member'])) ==
                    {k: zero[k] for k in ['bytes', 'sha256']}, 'original zero-native ZIP')
            with zipfile.ZipFile(io.BytesIO(archive.read(zero['zip_member']))) as earlier:
                require(set(earlier.namelist()) == {'pins.json', 'run.json', 'native.lock'},
                        'zero-stage predecessor only')
                require(digest(earlier.read('pins.json')) == zero['pins_sha256'], 'zero-native profile')
                zero_outcome = json.loads(earlier.read('run.json'))
                require(zero_outcome['native_processes_started'] == 0 and
                        zero_outcome['modules'] == [] and zero_outcome['artifacts'] == {} and
                        zero_outcome['phase'] == 'exact_runtime_restore' and
                        zero_outcome['status'] == 'STOPPED_FIRST_FAILURE_OR_BOUND' and
                        zero_outcome['error'] == "TimeoutError('The read operation timed out')",
                        'actual zero-native predecessor')
        for key in ['targets', 'accepted_modules', 'dependency_archive', 'runtime', 'strict_flags',
                    'resource_limits', 'allowed_axioms', 'excluded_modules', 'repository', 'toolchain']:
            require(self.p[key] == original[key], 'unchanged original proof scope: ' + key)
        for name in ['runner.py', 'runtime_reuse.py']:
            current_name = 'previous_runner.py' if name == 'runner.py' else name
            require(pin(self.bundle / current_name) == original['prepared_files'][name],
                    'byte-exact inherited execution controls')
        for row, target in zip(recovery['modules'], self.p['targets'][:3]):
            require(row['source'] == target['source'] and row['audit'] == target['audit'] and
                    row['endpoints'] == target['endpoints'] and
                    [entry['stage'] for entry in row['stages']] == list(STAGES),
                    'reviewed prior acceptance matches current target')
        self.prior_recovery = recovery
        self.prior_manifest = manifest
        self.original_pins = original

    def first_hosted_run_only(self):
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'workflow rerun attempts excluded')
        current = int(os.environ['GITHUB_RUN_ID'])
        require(current not in PREVIOUS_RUN_IDS, 'continuation needs a fresh registered run')
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        require(runs['total_count'] <= 100 and len(runs['workflow_runs']) == runs['total_count'],
                'complete bounded workflow-run inventory')
        previous = [row for row in runs['workflow_runs'] if row['id'] != current]
        require({row['id'] for row in previous} == PREVIOUS_RUN_IDS and len(previous) == 2,
                'unregistered prior run; inspect its artifacts before any native execution')
        saved = self.output / 'predecessor_metadata'
        saved.mkdir(exist_ok=True)
        for spec in [self.p['zero_native_predecessor'], self.p['prior_hosted']]:
            run = self.api('/actions/runs/' + str(spec['run_id']))
            require(run['id'] == spec['run_id'] and run['run_attempt'] == 1 and
                    run['head_sha'] == spec['source_commit'] and run['status'] == 'completed' and
                    run['conclusion'] == 'failure', 'registered failed original workflow')
            metadata = self.api('/actions/artifacts/' + str(spec['artifact_id']))
            require(metadata['id'] == spec['artifact_id'] and not metadata['expired'] and
                    metadata['digest'] == 'sha256:' + spec['sha256'] and
                    metadata['size_in_bytes'] == spec['bytes'] and
                    metadata['workflow_run']['id'] == spec['run_id'] and
                    metadata['workflow_run']['head_sha'] == spec['source_commit'],
                    'original immutable artifact identity')
            save_json(saved / (str(spec['run_id']) + '.run.json'), run)
            save_json(saved / (str(spec['artifact_id']) + '.artifact.json'), metadata)
        self.report['registered_prior_runs'] = sorted(PREVIOUS_RUN_IDS)
        self.report['prior_native_processes'] = 9
        self.report['prior_completed_stages_reexecuted'] = 0
        self.save()

    def restore_prior_accepted(self):
        spec = self.p['prior_hosted']
        retained = self.output / 'prior_hosted'
        retained.mkdir(parents=True, exist_ok=True)
        for name in ['artifact.zip', 'origin-pins.json', 'actual_audit_recovery.json',
                     'recovery_independent_review.json', 'member_manifest.json']:
            write_exact(retained / name, (self.bundle / 'prior_hosted' / name).read_bytes())
        write_exact(retained / 'typed_header_parser.py', (self.bundle / 'typed_header_parser.py').read_bytes())
        extracted = self.work / 'prior_hosted_evidence'
        with self.open_zip(self.bundle / spec['file']) as archive:
            for row in self.prior_manifest['members']:
                target = extracted / str(safe_member(row['member']))
                write_exact(target, archive.read(row['member']))
                verify(target, row)
        for old, target in zip(self.prior_recovery['modules'], self.p['targets'][:3]):
            module = target['module']
            require(module not in self.known, 'prior object restored only once')
            original_source = extracted / old['source_member']
            verify(original_source, target['source'])
            require(original_source.read_bytes() == (self.bundle / target['source_file']).read_bytes(),
                    'original source snapshot identical')
            original_object = extracted / old['object']['member']
            verify(original_object, old['object'])
            stem = self.object_root / module.replace('.', '/')
            link(original_source, stem.with_suffix('.lean'))
            current = self.context(target)
            for step in old['stages']:
                path = extracted / step['receipt']['member']
                verify(path, step['receipt'])
                original = json.loads(path.read_text())
                require(original['input_pins'] == original['after_pins'] == current,
                        'prior runtime/import/source identity differs from current restore')
                require(original['module'] == module and original['stage'] == step['stage'] and
                        original['returncode'] == 0 and step['new_native_processes'] == 0,
                        'reviewed original native-stage identity')
            link(original_object, stem.with_suffix('.olean'))
            self.known[module] = {'source': old['source'],
                                  'object': {key: old['object'][key] for key in ['bytes', 'sha256']}}
            self.report['modules'].append({'module': module,
                'status': 'REUSED_ACTUAL_PRIOR_ACCEPTANCE', 'source': old['source'],
                'object': self.known[module]['object'], 'endpoints': old['endpoints'],
                'new_native_processes': 0, 'prior_run_id': spec['run_id'],
                'audit_false_negative_recovered': old['audit_recovery_required'],
                'recovery_receipt': spec['recovery_receipt'],
                'original_receipt_members': [row['receipt']['member'] for row in old['stages']]})
            self.save()

    def command(self, stage, row, owned):
        require(row['module'] in REMAINING_MODULES and stage in STAGES,
                'native command restricted to seven unfinished modules')
        return super().command(stage, row, owned)

    def stage(self, row, stage, owned=None):
        require(row['module'] in REMAINING_MODULES and row['module'] not in REUSED_MODULES,
                'completed original stage must never run again')
        require(stage in STAGES, 'only compile, replay and audit')
        base = self.output / 'stages' / row['module'].split('.')[-1] / stage
        attempts = list(base.glob('attempt_*'))
        require(len(attempts) <= 1 and all(path.name == 'attempt_0001' for path in attempts),
                'additional native stage attempts excluded')
        if attempts:
            receipt = attempts[0] / 'receipt.json'
            require(receipt.is_file() and json.loads(receipt.read_text())['status'] == 'PASSED',
                    'incomplete or failed stage retained; explicit future recovery required')
        else:
            require(self.report['native_processes_started'] < 21, 'exact continuation process bound')
        return super().stage(row, stage, owned)

    def execute(self):
        self.work.mkdir(parents=True, exist_ok=True)
        self.output.mkdir(parents=True, exist_ok=True)
        require(self.work.stat().st_dev == self.output.stat().st_dev,
                'work/output require the same hardlink device')
        with (self.output / 'native.lock').open('a+') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            for path in self.output.glob('stages/*/*/attempt_*/receipt.json'):
                old = json.loads(path.read_text())
                if old.get('status') == 'RUNNING' and old.get('boot_id') == self.boot and old.get('native_pid'):
                    identity = child_identity(old['native_pid'])
                    require(identity is None or (old.get('native_pid_start_ticks') is not None and
                            identity != old['native_pid_start_ticks']), 'earlier native child still live')
            self.report['schema'] = 'p196-r60-first10-continuation-result-v1'
            self.report['endpoint_counts'] = self.p['endpoint_counts']
            self.report['reused_module_count'] = 3
            self.report['remaining_module_count'] = 7
            self.save()
            save_json(self.output / 'pins.json', self.p)
            self.first_hosted_run_only()
            self.restore_or_reuse_runtime()
            self.restore_dependencies()
            self.restore_prior_accepted()
            for row in self.p['targets'][3:]:
                require(row['module'] in REMAINING_MODULES and row['module'] not in self.known,
                        'accepted module must never be recompiled')
                target = self.object_root / Path(row['module'].replace('.', '/')).with_suffix('.lean')
                write_exact(target, (self.bundle / row['source_file']).read_bytes())
                owned, steps = None, []
                for stage in STAGES:
                    owned, step = self.stage(row, stage, owned)
                    steps.append(step)
                    if stage == 'compile':
                        link(owned, target.with_suffix('.olean'))
                self.known[row['module']] = {'source': row['source'], 'object': pin(owned)}
                self.report['modules'].append({'module': row['module'], 'status': 'THREE_STAGES_PASSED',
                    'source': row['source'], 'object': pin(owned), 'endpoints': row['endpoints'],
                    'stages': steps})
                self.save()
            require([row['module'] for row in self.report['modules']] == MODULES,
                    'all ten original modules accounted for')
            self.report['status'] = 'PASS_EXPLICIT_FIRST10_SCOPE_WITH_THREE_PRIOR_OBJECTS'
            self.report['finished_at'] = now()
            self.save()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', default='./native22-continuation-work')
    parser.add_argument('--output', default='./native22-continuation-result')
    parser.add_argument('--execute', action='store_true')
    parser.add_argument('--pins-sha256')
    args = parser.parse_args()
    gate = Gate(args)
    try:
        gate.preflight()
        if not args.execute:
            print(json.dumps({'status': 'SOURCE_EVIDENCE_PREFLIGHT_ONLY_NO_NATIVE_OR_NETWORK',
                'pins_sha256': gate.pins_sha, 'preparation_hold': gate.p['preparation_hold'],
                'source_count': 10, 'original_accepted_dependencies': 5,
                'reused_modules': 3, 'reused_endpoints': 28,
                'remaining_modules': 7, 'remaining_endpoints': 162,
                'native_processes_started': 0, 'network_requests': 0}, indent=2))
            return
        gate.execute()
    except BaseException as error:
        gate.report['status'] = 'STOPPED_FIRST_FAILURE_OR_BOUND'
        gate.report['error'] = repr(error)
        gate.report['finished_at'] = now()
        if args.execute:
            gate.output.mkdir(parents=True, exist_ok=True)
            gate.save()
        raise


if __name__ == '__main__':
    main()
