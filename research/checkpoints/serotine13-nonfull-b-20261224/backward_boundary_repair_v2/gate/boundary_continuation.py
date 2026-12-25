"""Bind the genuine failed first compilation; reuse no failed theorem or object."""
import json
from pathlib import PurePosixPath

from runtime_reuse import digest, require


class BoundaryContinuation:
    def check_prior_boundary_failure(self):
        failure = self.p['prior_boundary_failure']
        pin = failure['artifact_pin']
        original = {}
        for name, identity in failure['files'].items():
            raw = self.source_file(identity['path']).read_bytes()
            require(len(raw) == identity['bytes'] and digest(raw) == identity['sha256'],
                    'exact original first-module failure input: ' + name)
            original[name] = raw
        report = json.loads(original['receipt.json'])
        reference = json.loads(original['pins.json'])
        run = json.loads(original['run_metadata.json'])
        jobs = json.loads(original['jobs_metadata.json'])
        artifacts = json.loads(original['artifact_metadata.json'])
        module = 'P196Research13.BThirteenthBackwardBoundarySpec'
        label = '00_' + module + '_compile'
        require(pin['run_id'] == 51712209722 and pin['artifact_id'] == 17820040548 and
                pin['source_commit'] == '436036cf7ecb76f486b6ed2bd5b2d44a3453c2cb' and
                pin['zip_sha256'] == 'ff282309aea4b870c09c4a11ae60308021cb49cdda0ea43e540ab89794a13686' and
                pin['run_attempt'] == 1 and pin['expected_conclusion'] == 'failure',
                'one exact genuine original failed backward run')
        require(digest(original['receipt.json']) == pin['receipt_sha256'] ==
                    '1a04d49eaa0c7112874db374fd93948bd27f7615e0ce28baf69dcf4d8e17be11' and
                digest(original['pins.json']) == pin['pins_sha256'] ==
                    'd5f36cb8c5718e6cc72d8bebc9a5c8f2b3e87d14e354a92c59f394202a30a13e' and
                digest(original['frozen_packet/runner.py']) == pin['runner_sha256'] ==
                    '249c8d899903d5bbdd88c564f6a811835550f8611f138449ed513cb31db1e0c0',
                'exact raw failed receipt, original pins, and original exercised runner')
        require(run['id'] == pin['run_id'] and run['head_sha'] == pin['source_commit'] and
                run['status'] == 'completed' and run['conclusion'] == 'failure' and
                run['run_attempt'] == pin['run_attempt'], 'original completed run metadata')
        require(len(jobs) == 1 and jobs[0]['id'] == 159858795040 and
                jobs[0]['run_id'] == pin['run_id'] and jobs[0]['status'] == 'completed' and
                jobs[0]['conclusion'] == 'failure', 'original failed job metadata')
        matching = [row for row in artifacts if row['id'] == pin['artifact_id']]
        require(len(matching) == 1 and matching[0]['digest'] == 'sha256:' + pin['zip_sha256'] and
                matching[0]['size_in_bytes'] == 8772605 and
                matching[0]['workflow_run']['id'] == pin['run_id'] and
                matching[0]['workflow_run']['head_sha'] == pin['source_commit'],
                'original immutable failed artifact metadata')
        require(report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                report['status'] == pin['aggregate_status'] == 'FAILED' and
                report['phase'] == label and not report['all_requested_module_gates_passed'],
                'preserve the exact failed aggregate and first compile phase')
        require(report['native_processes_started'] == 1 and len(report['steps']) == 1 and
                len(report['modules']) == 1 and
                all(report[key] == 0 for key in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']),
                'one failed compile, zero successful new native stages')
        target = reference['modules'][0]
        state = report['modules'][0]
        require(state == {'module': module, 'source_sha256': target['source_sha256'],
                         'compile_mode': 'fresh_compile', 'status': 'STARTING'} and
                target['source_sha256'] == '2e895ecd1e919ad23a1ff4fd2d63ef0844663d080a72d34eb496b2357525ad6d',
                'failed source has no accepted object or successful proof attribution')
        step = report['steps'][0]
        log = original['logs/' + label + '.log']
        require(step['label'] == label and step['exit'] == 1 and step['status'] == 'FAILED' and
                not step['wall_timeout'] and step['limits'] == self.p['resource_limits'] and
                digest(log) == step['log_sha256'] ==
                    '97bc4b1056c1e5cb7b7733ded80283714e9494c85040109514bb47cd5e902180',
                'preserve original failed command status, limits, and diagnostic bytes')
        command = step['command']
        require(PurePosixPath(command[0]).name == 'lean' and command[1:3] ==
                    ['-j1', '-DwarningAsError=true'] and '-o' in command and
                command[-1].endswith('/P196Research13/BThirteenthBackwardBoundarySpec.lean') and
                command[command.index('-o') + 1].endswith('/P196Research13/BThirteenthBackwardBoundarySpec.olean'),
                'actual strict single-process original compiler invocation')
        require(all(step.get(key) for key in ['pid', 'cwd', 'environment',
                    'requested_at_utc', 'started_at_utc', 'finished_at_utc']) and
                b':71:6: error: omega could not prove the goal:' in log and
                b':110:2: error: unsolved goals' in log and
                b'(if True then some (norm s, x) else none) = some (norm s, x)' in log,
                'actual two observed proof errors and original process provenance')
        require(failure['accepted_new_modules'] == [] and
                failure['original_native_processes'] == 1 and
                failure['new_native_stages_reused'] == 0,
                'no failed theorem, compiler object, replay, or imported audit is reused')
        for key in ['dependencies', 'dependency_count', 'accepted_research_modules',
                    'accepted_research_artifacts', 'accepted_phase_modules',
                    'accepted_phase_artifact', 'accepted_phase_temporal_carrier',
                    'accepted_sharp_guard_module', 'accepted_sharp_guard_artifact',
                    'accepted_fourteenth_prefix_modules', 'accepted_fourteenth_prefix_artifact',
                    'accepted_A6', 'accepted_Gate12', 'accepted_Gate5', 'runtime', 'toolchain',
                    'resource_limits', 'allowed_axioms', 'claims', 'module_count',
                    'original_job_provenance_only_dependencies',
                    'original_job_provenance_compatibility']:
            require(self.p[key] == reference[key], 'unchanged original proof prerequisite: ' + key)
        require(len(reference['modules']) == len(self.p['modules']) == 15 and
                sum(len(row['audited_endpoints']) for row in self.p['modules']) == 35,
                'same fifteen targets and thirty-five full-type endpoints')
        source_path = 'frozen_packet/' + target['source_file']
        audit_path = 'frozen_packet/' + target['audit_file']
        source = original[source_path]
        require(len(source) == target['source_bytes'] and digest(source) == target['source_sha256'] and
                original[audit_path] == self.source_file(target['audit_file']).read_bytes() and
                digest(original[audit_path]) == target['audit_sha256'],
                'original failed source and unchanged complete seven-type audit')
        repair = self.p['boundary_source_repair']
        require(repair['original_source_sha256'] == target['source_sha256'] and
                repair['repaired_source_sha256'] == self.p['modules'][0]['source_sha256'] and
                len(repair['replacements']) == 2, 'exact independently reviewed two-fragment repair')
        for fragment in repair['replacements']:
            before, after = fragment['before'].encode(), fragment['after'].encode()
            require(before != after and source.count(before) == 1, 'one exact original proof fragment')
            source = source.replace(before, after, 1)
        require(source == self.source_file(target['source_file']).read_bytes(),
                'only the two reviewed proof fragments change')
        for index, (old, current) in enumerate(zip(reference['modules'], self.p['modules'])):
            expected = dict(old)
            if index == 0:
                expected.update(source_bytes=len(source), source_sha256=digest(source))
            require(current == expected, 'unchanged full public target inventory and audit metadata')
        for name, identity in reference['prepared_files'].items():
            if name not in ['runner.py', target['source_file']]:
                require(self.p['prepared_files'].get(name) == identity,
                        'unchanged original mathematical, audit, or helper input: ' + name)
        self.report.update(prior_boundary_failure=failure, prior_boundary_failure_preserved=True,
            original_boundary_failed_modules_reused=0, original_boundary_native_stages_reused=0)
        self.save()
