"""Preserve actual From100 acceptance and the failed Time113 compilation."""
import json
from runtime_reuse import digest, require

ACCEPTED_FROM100 = 'P196Research13.BOriginalFrom100WidthBounds'
FAILED_TIME113 = 'P196Research13.BOriginalTime113'
PREDICTIVE_TIME119 = 'P196Research13.BOriginalTime119'


class SharpContinuation:
    def check_prior_sharp_failure(self):
        reference = self.backward_original_pins
        prior = reference['prior_sharp_failure']
        pin = prior['artifact_pin']
        require(pin == dict(artifact_id=17817165879, run_id=51705308456, run_attempt=1,
            source_commit='be7afc82b3140a1742ed58f67edf11231b4c1ec1',
            expected_conclusion='failure', aggregate_status='FAILED',
            zip_sha256='9463cdf64c04d1df06e38b463d6a517649c0ef4221909ded56e35243e4145402',
            pins_sha256='a32448fc4e967ddf003d4cc7dc5956fd1ffe7f9765f595fdb0947ca84d9fc0dc',
            receipt_sha256='2c36a2f94fd8500589e54f887a1ffae8dd1d672f021382b42c881c99b74ce46d',
            runner_sha256='a0b5f257b2586b78ca509fd133b2be64e0c8566eda8199a74e9043c1cc02774c'),
            'exact original sharp-control failed artifact and executed inputs')
        raw = {}
        for name, identity in prior['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original sharp failure context: ' + name)
            raw[name] = data
        require(digest(raw['receipt.json']) == pin['receipt_sha256'] and
                digest(raw['pins.json']) == pin['pins_sha256'] and
                digest(raw['frozen_packet/runner.py']) == pin['runner_sha256'],
                'original receipt, pins and actual executed controller')
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        tuples = json.loads(raw['accepted_tuples.json'])
        require(tuples['artifact_pin'] == pin and
                report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                report['pins_sha256'] == pin['pins_sha256'] and
                report['runner_sha256'] == pin['runner_sha256'],
                'actual original source/run/attempt and published accepted tuple')
        failed_label = '01_' + FAILED_TIME113 + '_compile'
        require(report['status'] == 'FAILED' and report['phase'] == failed_label and
                report['error'] == 'ValueError: ' + failed_label + ': actual native process did not pass' and
                report['all_requested_module_gates_passed'] is False and
                report['native_processes_started'] == 4 and
                all(report[key] == 1 for key in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']) and
                report['accepted_research_native_stages_repeated'] == 0,
                'genuine one-module pass followed by the unreplayed failed compilation')
        require(original['schema'] == 'p196-r13-sharp-controls-v1' and
                original['module_count'] == len(original['modules']) == 12 and
                sum(len(row['audited_endpoints']) for row in original['modules']) == 50 and
                original['modules'][0]['module'] == ACCEPTED_FROM100 and
                original['modules'][1]['module'] == FAILED_TIME113 and
                [row['module'] for row in report['modules']] == [ACCEPTED_FROM100, FAILED_TIME113] and
                report['modules'][1]['status'] == 'STARTING',
                'preserve original complete scope and the exact accepted subset')
        labels = ['00_' + ACCEPTED_FROM100 + '_' + phase
                  for phase in ['compile', 'replay', 'imported_audit']] + [failed_label]
        require([step['label'] for step in report['steps']] == labels and
                [step['exit'] for step in report['steps']] == [0, 0, 0, 1],
                'exact four genuine original processes')
        failed_step = report['steps'][-1]
        failed_log = raw['logs/' + failed_label + '.log']
        require(digest(failed_log) == failed_step['log_sha256'] ==
                    '627170a8c1b60be3953f0a10efd836e84190273624c96c09acedc21653962120' and
                failed_step['status'] == 'FAILED' and failed_step['wall_timeout'] is False and
                failed_step['limits'] == reference['resource_limits'] and
                failed_log.count(b'error:') == 3 and b'sorryAx' in failed_log,
                'original three errors and failed diagnostic placeholders remain failure-only evidence')
        require(len(tuples['modules']) == 1, 'only the genuinely accepted From100 module')
        hand, target, state = tuples['modules'][0], original['modules'][0], report['modules'][0]
        require(hand['module'] == target['module'] == state['module'] == ACCEPTED_FROM100 and
                state['status'] == hand['module_status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                state['same_object'] is True and
                target['source_sha256'] == state['source_sha256'] == hand['source_sha256'] ==
                    '1014a6c13e5f356cd05bb7e772de8fe8f810fee9900f915c399389805d2c6d4f' and
                hand['object_bytes'] == 1013688 and
                hand['object_sha256'] == state['object_sha256_before_replay'] ==
                    state['object_sha256_after_replay'] == state['object_sha256_after_audit'] ==
                    '8dc74fba4e28f8bfb4750f571ff7b068417c2f39f2c2ec756019ebb6c22d5039',
                'same genuine accepted From100 source and object through all three gates')
        source = self.source_file(target['source_file']).read_bytes()
        audit = self.source_file(target['audit_file']).read_bytes()
        require(digest(source) == target['source_sha256'] and
                len(source) == target['source_bytes'] == hand['source_bytes'] and
                digest(audit) == target['audit_sha256'] == hand['audit_sha256'] ==
                    'ea03c602833ef7539039de50f75af6a7fe013ab7a629e0e21f9b3be73f258d51' and
                len(audit) == target['audit_bytes'] == hand['audit_bytes'] and
                target['typed_examples'] == len(target['audited_endpoints']) == 2 and
                target['audited_endpoints'] == hand['audited_endpoints'],
                'original accepted complete two-type audit and source retained byte-for-byte')
        require(hand['original_steps'] == report['steps'][:3], 'exact published original stage records')
        for phase, step in zip(['compile', 'replay', 'imported_audit'], report['steps'][:3]):
            log = raw['logs/' + step['label'] + '.log']
            self.check_fourteenth_passed_stage(step, phase, ACCEPTED_FROM100, log)
            if phase == 'imported_audit':
                findings = self.parse_axioms_text(log.decode())
                require(findings == state['axioms'] == hand['axioms'] and
                        set(findings) == set(target['audited_endpoints']) and
                        all(set(xs) <= set(reference['allowed_axioms']) for xs in findings.values()),
                        'actual original imported axiom stdout for both complete types')

        replacements = {
            FAILED_TIME113: (
                '[List.mem_cons,List.mem_singleton]',
                '[List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]', 3,
                '1e391289bb7a23ee8064eab7402d6d7703b5ab41ddfa46b828e0a887752d0e58'),
            PREDICTIVE_TIME119: (
                'simpa only [List.mem_cons,List.mem_singleton] using h\n',
                'simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using h\n', 1,
                '16c3afb940098fd55077b52e114a71dea402e3190ac943a69ae83c1655042d67'),
        }
        require(reference['module_count'] == len(reference['modules']) == 11 and
                sum(len(row['audited_endpoints']) for row in reference['modules']) == 48 and
                [row['module'] for row in reference['modules']] ==
                    [row['module'] for row in original['modules'][1:]],
                'only the exact eleven still-pending modules and forty-eight endpoints')
        changed = {'runner.py', 'accepted_research.py', 'sharp_context.py'}
        for old, new in zip(original['modules'][1:], reference['modules']):
            module = old['module']
            require(all(new[key] == value for key, value in old.items()
                        if key not in ['source_sha256', 'source_bytes']),
                    'unchanged statements, imported full types, endpoints and target metadata: ' + module)
            if module in replacements:
                before, after, count, expected = replacements[module]
                old_source = raw['frozen_packet/' + old['source_file']]
                candidate = self.source_file(new['source_file']).read_bytes()
                require(len(old_source) == old['source_bytes'] and digest(old_source) == old['source_sha256'] and
                        old_source.decode().count(before) == count and
                        old_source.decode().replace(before, after).encode() == candidate and
                        digest(candidate) == new['source_sha256'] == expected and
                        len(candidate) == new['source_bytes'],
                        'only the exact reviewed proof-local membership normalization: ' + module)
                changed.add(old['source_file'])
            else:
                require(old == new, 'all nine other pending module records unchanged')
        for key in ['dependencies', 'dependency_count', 'accepted_phase_modules',
                'accepted_phase_artifact', 'accepted_phase_temporal_carrier',
                'accepted_sharp_guard_module', 'accepted_sharp_guard_artifact',
                'accepted_fourteenth_prefix_modules', 'accepted_fourteenth_prefix_artifact',
                'accepted_A6', 'accepted_Gate12', 'accepted_Gate5', 'runtime', 'toolchain',
                'resource_limits', 'allowed_axioms', 'claims', 'prior_restoration_failure',
                'object_helper_repair', 'prior_compile_replay', 'prior_control_failure',
                'prior_memory_failure', 'prior_center_failure', 'prior_history_acceptance',
                'original_job_provenance_only_dependencies', 'original_job_provenance_compatibility']:
            require(reference[key] == original[key], 'unchanged accepted prerequisite/safeguard: ' + key)
        expected = dict(module=ACCEPTED_FROM100, artifact_label='accepted_from100_width',
            audited_endpoints=hand['audited_endpoints'], module_status=hand['module_status'],
            source_file='accepted_research_sources/' + ACCEPTED_FROM100.replace('.', '/') + '.lean.txt',
            source_file_in_artifact=hand['source_file_in_artifact'], source_bytes=hand['source_bytes'],
            source_sha256=hand['source_sha256'], object_bytes=hand['object_bytes'],
            object_sha256=hand['object_sha256'], object_file_in_artifact=hand['object_file_in_artifact'],
            full_type_audit=dict(schema='original-full-type-audit-v1',
                file='accepted_research_audits/' + ACCEPTED_FROM100 + '.ImportedAudit.lean.txt',
                bytes=hand['audit_bytes'], sha256=hand['audit_sha256'], typed_examples=2))
        require(reference['accepted_research_modules'] == original['accepted_research_modules'] + [expected] and
                len(reference['accepted_research_modules']) == 80 and
                reference['accepted_research_artifacts'] ==
                    dict(original['accepted_research_artifacts'], accepted_from100_width=pin),
                'exact old seventy-nine tuples plus the genuine accepted From100 pair')
        for name, identity in original['prepared_files'].items():
            if name not in changed:
                require(reference['prepared_files'].get(name) == identity,
                        'unchanged historical evidence, audits and mathematical bytes: ' + name)
        require(prior['observed_failed_module'] == FAILED_TIME113 and
                prior['predictive_unattempted_module'] == PREDICTIVE_TIME119 and
                prior['accepted_native_stages_repeated'] == 0,
                'observed Time113 failure remains distinct from the unattempted Time119 correction')
        self.sharp_continuation_original_pins = original
        self.report['prior_sharp_failure'] = prior
        self.report['original_sharp_aggregate_failure_preserved'] = True
        self.report['accepted_from100_native_stages_repeated'] = 0
        self.save()
