"""Reuse only the two genuine passed stages of run51691883935.

The original aggregate and imported audit remain FAILED. This helper performs
byte/provenance checks only; it never invokes a compiler or checker.
"""
import json
from pathlib import Path

from runtime_reuse import digest, file_sha, require


PARTIAL_MODULE = 'P196Research13.BDeltaOneFourteenthProfiles'
PARTIAL_OBJECT = '8be391d63910d1472edf568bda54e6c8789487f71a8739b009505b560a8f4053'
ALPHA_FILES = {
    'audits/P196Research13.BDeltaOneFourteenthProfiles.ImportedAudit.lean.txt':
        (['ha', 'hL', 'hp'], 'observed_unused_binder_error'),
    'audits/P196Research13.BDeltaOneFourteenthClock.ImportedAudit.lean.txt':
        (['ht', 'hcan', 'hp'], 'preventive_same_pattern_unrun'),
}


class PriorCompileReplay:
    def check_prior_compile_replay(self):
        reuse = self.p['prior_compile_replay']
        pin = reuse['artifact_pin']
        require(pin['run_id'] == 51691883935 and pin['artifact_id'] == 17811735655 and
                pin['source_commit'] == '1268a53b5c781a4727255ad7fc3e87cf37d551cd' and
                pin['run_attempt'] == 1 and pin['expected_conclusion'] == 'failure' and
                pin['aggregate_status'] == 'FAILED', 'one exact original failed audit run')
        raw = {}
        for name, identity in reuse['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original partial-stage input: ' + name)
            raw[name] = data
        require(digest(raw['receipt.json']) == pin['receipt_sha256'] and
                digest(raw['pins.json']) == pin['pins_sha256'] and
                digest(raw['frozen_packet/runner.py']) == pin['runner_sha256'],
                'original executed receipt, pins and runner')
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        self.prior_audit_pins = original
        require(report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                report['pins_sha256'] == pin['pins_sha256'] and
                report['runner_sha256'] == pin['runner_sha256'], 'actual original execution binding')
        prefix = '00_' + PARTIAL_MODULE
        require(report['status'] == 'FAILED' and
                report['phase'] == prefix + '_imported_audit' and
                report['error'] == 'ValueError: ' + prefix + '_imported_audit: actual native process did not pass' and
                report['all_requested_module_gates_passed'] is False and
                report['native_processes_started'] == 3 and
                report['proof_module_compilations'] == report['mathematical_module_replays'] == 1 and
                report['imported_audit_compilations'] == 0 and len(report['modules']) == 1,
                'preserve original failed aggregate and exact partial counts')
        state = report['modules'][0]
        require(state['module'] == PARTIAL_MODULE and state['status'] == 'STARTING' and
                state['compile_mode'] == 'fresh_compile' and
                state['compile_status'] == 'FRESH_COMPILE_PASSED' and
                state['object_sha256_before_replay'] == state['object_sha256_after_replay'] == PARTIAL_OBJECT and
                'object_sha256_after_audit' not in state and 'same_object' not in state,
                'actual same replay object, with missing post-failed-audit hash retained')
        unchanged = ['module_count', 'dependencies', 'dependency_count',
            'accepted_research_modules', 'accepted_research_artifacts', 'accepted_phase_modules',
            'accepted_phase_artifact', 'accepted_phase_temporal_carrier', 'accepted_sharp_guard_module',
            'accepted_sharp_guard_artifact', 'accepted_A6', 'accepted_Gate12', 'accepted_Gate5',
            'runtime', 'toolchain', 'resource_limits', 'allowed_axioms', 'claims',
            'original_job_provenance_only_dependencies', 'original_job_provenance_compatibility',
            'prior_restoration_failure', 'object_helper_repair']
        for key in unchanged:
            require(self.p[key] == original[key], 'unchanged original checked prerequisite/control: ' + key)
        expected_scope = dict(original['scope'], fresh_mathematical_compilations=20,
            fresh_official_replays=20, fresh_imported_audits=21, fresh_native_processes=61,
            prior_compilations_reused=1, prior_replays_reused=1)
        require(self.p['scope'] == expected_scope, 'only two completed native stages are omitted')
        require(len(self.p['modules']) == len(original['modules']) == 21,
                'exact original mathematical module inventory')
        for index, (row, old) in enumerate(zip(self.p['modules'], original['modules'])):
            expected = dict(old)
            if index == 0:
                expected['compile_mode'] = 'reuse_prior_compile_replay'
            if old['audit_file'] in ALPHA_FILES:
                audit_name = 'frozen_packet/' + old['audit_file']
                before = raw[audit_name]
                require(len(before) == old['audit_bytes'] and digest(before) == old['audit_sha256'],
                        'exact original complete-type audit')
                after = before.decode()
                names, classification = ALPHA_FILES[old['audit_file']]
                for name in names:
                    token = '(' + name + ' :'
                    require(after.count(token) == 1, 'one exact unused Pi binder label')
                    after = after.replace(token, '(_' + name + ' :', 1)
                changed = after.encode()
                require(self.source_file(old['audit_file']).read_bytes() == changed,
                        'only exact reviewed alpha-renames in the complete type')
                expected.update(audit_bytes=len(changed), audit_sha256=digest(changed))
                require(reuse['audit_repairs'][old['audit_file']] == dict(
                    classification=classification, original_sha256=digest(before),
                    repaired_sha256=digest(changed), binder_names=names),
                    'observed versus preventive audit-only repair binding')
            require(row == expected, 'no other mathematical target or endpoint modification')
        for name, identity in original['prepared_files'].items():
            if name not in ['runner.py', *ALPHA_FILES]:
                require(self.p['prepared_files'].get(name) == identity,
                        'unchanged original frozen prerequisite/source/helper: ' + name)
        target = original['modules'][0]
        source = raw['frozen_packet/' + target['source_file']]
        require(target['module'] == PARTIAL_MODULE and
                source == self.source_file(target['source_file']).read_bytes() and
                len(source) == target['source_bytes'] == reuse['source_bytes'] and
                digest(source) == target['source_sha256'] == state['source_sha256'] == reuse['source_sha256'] and
                reuse['object_sha256'] == PARTIAL_OBJECT and reuse['object_bytes'] == 203224 and
                reuse['object_file_in_artifact'] == 'candidate_objects/' + PARTIAL_MODULE.replace('.', '/') + '.olean',
                'exact unchanged source and saved original compiler object')
        steps = report['steps']
        require([step['label'] for step in steps] == [prefix + '_' + phase for phase in
                ['compile', 'replay', 'imported_audit']], 'exact original three native process records')
        root = steps[0]['cwd']
        sysroot = steps[0]['environment']['LEAN_SYSROOT']
        source_path = root + '/' + PARTIAL_MODULE.replace('.', '/') + '.lean'
        object_path = source_path[:-5] + '.olean'
        commands = [
            [sysroot + '/bin/lean', '-j1', '-DwarningAsError=true', '--root=' + root,
             '-o', object_path, source_path],
            [str(Path(sysroot).parent / 'lean4checker'), PARTIAL_MODULE],
            [sysroot + '/bin/lean', '-j1', '-DwarningAsError=true', '--root=' + steps[2]['cwd'],
             steps[2]['cwd'] + '/' + PARTIAL_MODULE.replace('.', '_') + 'ImportedAudit.lean'],
        ]
        for index, step in enumerate(steps):
            passed = index < 2
            name = 'logs/' + step['label'] + '.log'
            require(step['command'] == commands[index] and step['limits'] == self.p['resource_limits'] and
                    step['status'] == ('PASSED' if passed else 'FAILED') and
                    step['exit'] == (0 if passed else 1) and step['wall_timeout'] is False and
                    digest(raw[name]) == step['log_sha256'], 'genuine original command/status/log identity')
            require(step['environment'] == dict(LEAN_PATH=root, LEAN_SYSROOT=sysroot,
                    LEAN_NUM_THREADS='1', KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1') and
                    step['pid'] > 0 and all(step[k] for k in
                    ['requested_at_utc', 'started_at_utc', 'finished_at_utc', 'cwd']),
                    'original recorded environment, timestamps and process provenance')
        failed_log = raw['logs/' + prefix + '_imported_audit.log'].decode()
        require(failed_log.count(': error: unused variable') == 3 and
                all("unused variable `" + name + "`" in failed_log for name in ['ha', 'hL', 'hp']),
                'observed failed audit diagnostic retained, not relabeled as passed')
        runtime = report['runtime_reuse']
        require(all(runtime[key] == self.p['runtime'][key] for key in
                ['compiler_sha256', 'checker_sha256', 'checker_source_commit']) and
                runtime['checker_rebuilt'] is False and runtime['runtime_rebuilt'] is False,
                'original official compiler/checker identity')
        require(reuse['original_post_failed_audit_hash_recorded'] is False and
                reuse['fully_accepted_module'] is False and reuse['original_successful_native_steps'] == steps[:2],
                'partial evidence does not claim an unrecorded third success')
        self.prior_partial_report = report
        self.prior_partial_raw = raw
        self.report['prior_compile_replay_binding'] = dict(module=PARTIAL_MODULE,
            artifact_pin=pin, original_aggregate_status='FAILED', original_module_status='STARTING',
            source_sha256=reuse['source_sha256'], object_sha256=PARTIAL_OBJECT,
            original_post_failed_audit_hash_recorded=False, imported_audit_still_required=True)
        self.save()

    def restore_prior_compile_replay(self):
        reuse = self.p['prior_compile_replay']
        self.report['phase'] = 'prior_compile_replay_identity'
        self.save()
        with self.open_zip(self.artifact_path('prior_compile_replay', reuse['artifact_pin'])) as archive:
            saved = self.output / 'original_candidate_evidence'
            saved.mkdir(exist_ok=False)
            for name, data in self.prior_partial_raw.items():
                require(archive.read(name) == data, 'packet evidence equals original immutable artifact: ' + name)
                target = saved / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
            obj = archive.read(reuse['object_file_in_artifact'])
            require(len(obj) == reuse['object_bytes'] and digest(obj) == PARTIAL_OBJECT,
                    'exact saved object from original passed compilation and replay')
            destination = self.work / 'prior_partial_object' / 'BDeltaOneFourteenthProfiles.olean'
            destination.parent.mkdir(exist_ok=False)
            destination.write_bytes(obj)
            require(destination.is_file() and not destination.is_symlink() and
                    file_sha(destination) == PARTIAL_OBJECT, 'regular byte-identical prior object')
            self.prior_partial_object = destination
        self.report['prior_partial_native_stage_evidence'] = dict(
            self.report['prior_compile_replay_binding'],
            original_successful_native_steps=self.prior_partial_report['steps'][:2],
            original_failed_imported_audit_step=self.prior_partial_report['steps'][2],
            restored_object_sha256=PARTIAL_OBJECT, current_native_processes=0)
        self.report['partial_compilations_reused'] = 1
        self.report['partial_replays_reused'] = 1
        self.save()
