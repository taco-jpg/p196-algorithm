"""Bind the new fixed consumer scope to genuine completed history and control inputs."""
import json
from runtime_reuse import digest, require

HISTORY_REUSED = [
    'P196Research13.BOriginalTerminalWidthBounds',
    'P196Research13.BDeltaOneFourteenthHistory',
]
REVIVED_RESEARCH = [
    'P196Research13.BThirteenthCenterSearchSpec',
    'P196Research13.BThirteenthPrefixDefs',
]
ADDITIONAL_CONTROLS = [
    'P196Research13.BTwelfthGrowthLargeControl',
    'P196Research13.BThirteenthFixedWordObstruction',
    'P196Research13.BNineClockControl',
]


def declaration_source(source):
    """Blank Lean comments while preserving line boundaries and quoted strings."""
    out, index, depth, quoted = [], 0, 0, False
    while index < len(source):
        pair = source[index:index + 2]
        char = source[index]
        if depth:
            if pair == '/-':
                depth += 1
                out.extend('  ')
                index += 2
            elif pair == '-/':
                depth -= 1
                out.extend('  ')
                index += 2
            else:
                out.append('\n' if char == '\n' else ' ')
                index += 1
        elif quoted:
            out.append(char)
            index += 1
            if char == '\\' and index < len(source):
                out.append(source[index])
                index += 1
            elif char == '"':
                quoted = False
        elif pair == '/-':
            depth = 1
            out.extend('  ')
            index += 2
        elif pair == '--':
            end = source.find('\n', index)
            end = len(source) if end < 0 else end
            out.extend(' ' * (end - index))
            index = end
        else:
            out.append(char)
            quoted = char == '"'
            index += 1
    require(depth == 0 and not quoted, 'closed source comments and strings')
    return ''.join(out)


class SharpContext:
    def check_prior_history_acceptance(self):
        reference = self.sharp_continuation_original_pins
        prior = reference['prior_history_acceptance']
        pin = prior['artifact_pin']
        require(pin == dict(artifact_id=17815821404, run_id=51702638104, run_attempt=1,
            source_commit='876b663906f0ab14dd58dfbcb8008b61224f7669', expected_conclusion='success',
            aggregate_status='FOURTEENTH_HISTORY_FILTER_AND_GUARD_GATES_PASSED',
            zip_sha256='f4fd259dae152ebfa5cf19b3925d3eaed80410f74e9525456d334a19b8a2f085',
            pins_sha256='d7817f2b21232a80aab1d680ec357f8e3dbe96ea36aa9af328c24e25545b6856',
            receipt_sha256='4fa3d1c1d00ffe770ed155d8a4d7b54a14c1c5c56ece0d2ad28c0ad3c884d3c4',
            runner_sha256='3ca4c3399bcafd13eae1ee3ba020e9674eb572783888576df012fc4c3765bdef'),
            'exact completed seven-module history artifact and original executed inputs')
        raw = {}
        for name, identity in prior['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact completed-history context file: ' + name)
            raw[name] = data
        require(digest(raw['receipt.json']) == pin['receipt_sha256'] and
                digest(raw['pins.json']) == pin['pins_sha256'] and
                digest(raw['frozen_packet/runner.py']) == pin['runner_sha256'],
                'actual original history receipt, pins and controller')
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        tuples = json.loads(raw['accepted_tuples.json'])
        require(tuples['artifact_pin'] == pin and
                report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                report['pins_sha256'] == pin['pins_sha256'] and
                report['runner_sha256'] == pin['runner_sha256'], 'original actual history provenance')
        require(report['status'] == pin['aggregate_status'] and report['phase'] == 'complete' and
                report['all_requested_module_gates_passed'] is True and
                report['native_processes_started'] == 21 and
                all(report[key] == 7 for key in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']) and
                report['accepted_research_native_stages_repeated'] == 0 and
                report['p196_proved_or_disproved'] is False,
                'genuine seven-module success, with no stronger conjecture claim or old native rerun')
        require(original['schema'] == 'p196-r13-fourteenth-center-continuation-v6' and
                original['module_count'] == len(original['modules']) == 7 and
                sum(len(row['audited_endpoints']) for row in original['modules']) == 13 and
                [row['module'] for row in report['modules']] ==
                    [row['module'] for row in original['modules']] ==
                    [row['module'] for row in tuples['modules']],
                'complete original seven-module thirteen-endpoint scope')
        labels = [str(index).zfill(2) + '_' + target['module'] + '_' + phase
                  for index, target in enumerate(original['modules'])
                  for phase in ['compile', 'replay', 'imported_audit']]
        require([step['label'] for step in report['steps']] == labels and
                [step['exit'] for step in report['steps']] == [0] * 21,
                'exact original twenty-one completed native stages')
        for index, (target, state, accepted) in enumerate(zip(
                original['modules'], report['modules'], tuples['modules'])):
            module = target['module']
            require(state['status'] == accepted['module_status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                    target['source_sha256'] == state['source_sha256'] == accepted['source_sha256'] and
                    state['same_object'] is True and
                    accepted['object_sha256'] == state['object_sha256_before_replay'] ==
                        state['object_sha256_after_replay'] == state['object_sha256_after_audit'],
                    'same original accepted history object across all three real gates')
            source = self.source_file(target['source_file']).read_bytes()
            audit = self.source_file(target['audit_file']).read_bytes()
            require(len(source) == target['source_bytes'] == accepted['source_bytes'] and
                    digest(source) == target['source_sha256'] and
                    len(audit) == target['audit_bytes'] == accepted['audit_bytes'] and
                    digest(audit) == target['audit_sha256'] == accepted['audit_sha256'] and
                    target['audited_endpoints'] == accepted['audited_endpoints'],
                    'exact preserved original source and full-type imported audit')
            stages = report['steps'][3 * index:3 * index + 3]
            require(stages == accepted['original_steps'], 'original published stage records are exact')
            for phase, stage in zip(['compile', 'replay', 'imported_audit'], stages):
                log = raw['logs/' + stage['label'] + '.log']
                self.check_fourteenth_passed_stage(stage, phase, module, log)
                if phase == 'imported_audit':
                    findings = self.parse_axioms_text(log.decode())
                    require(findings == state['axioms'] == accepted['axioms'] and
                            set(findings) == set(target['audited_endpoints']) and
                            all(set(xs) <= set(reference['allowed_axioms']) for xs in findings.values()),
                            'actual imported axiom stdout for every original full-type endpoint')

        for key in ['dependencies', 'dependency_count', 'accepted_phase_modules',
                'accepted_phase_artifact', 'accepted_phase_temporal_carrier',
                'accepted_sharp_guard_module', 'accepted_sharp_guard_artifact',
                'accepted_fourteenth_prefix_modules', 'accepted_fourteenth_prefix_artifact',
                'accepted_A6', 'accepted_Gate12', 'accepted_Gate5', 'runtime', 'toolchain',
                'resource_limits', 'allowed_axioms', 'claims', 'prior_restoration_failure',
                'object_helper_repair', 'prior_compile_replay', 'prior_control_failure',
                'prior_memory_failure', 'prior_center_failure',
                'original_job_provenance_only_dependencies', 'original_job_provenance_compatibility']:
            require(reference[key] == original[key], 'unchanged accepted prerequisite/safeguard: ' + key)
        expected = [row for row in original['accepted_research_modules']
                    if row['module'] != 'P196Research13.BDeltaOneWidthPhase']
        require(len(expected) == 72, 'omit only the actually unused old WidthPhase object')
        old_path = original['prior_center_failure']['files']['pins.json']['path']
        old_raw = self.source_file(old_path).read_bytes()
        require(digest(old_raw) == original['prior_center_failure']['artifact_pin']['pins_sha256'],
                'revived inputs come from the exact earlier accepted dependency tuples')
        old = json.loads(old_raw)
        revived = [row for row in old['accepted_research_modules'] if row['module'] in REVIVED_RESEARCH]
        revived.sort(key=lambda row: row['module'])
        require([row['module'] for row in revived] == REVIVED_RESEARCH, 'exact two already accepted revived inputs')
        expected.extend(revived)
        control = json.loads(raw['additional_controls_handoff.json'])
        require(digest(raw['additional_controls_handoff.json']) ==
                    '255db4da6632e631df62738b06d53f0ee2c7174a7c520ae02859f98a033b53fd' and
                [row['module'] for row in control['modules']] == ADDITIONAL_CONTROLS,
                'three genuine previously published additional control inputs')
        artifacts = dict(original['accepted_research_artifacts'])
        for hand in control['modules']:
            module = hand['module']
            label = 'accepted_nine_control' if module.endswith('.BNineClockControl') else 'accepted_thirteenth_interfaces'
            if label in artifacts:
                require(artifacts[label] == hand['artifact_pin'], 'unchanged original additional-control carrier')
            else:
                artifacts[label] = hand['artifact_pin']
            row = dict(module=module, artifact_label=label, audited_endpoints=hand['audited_endpoints'],
                module_status=hand['module_status'], source_file='accepted_research_sources/' + module.replace('.', '/') + '.lean.txt',
                source_file_in_artifact=hand['source']['original_artifact_member'],
                source_bytes=hand['source']['bytes'], source_sha256=hand['source']['sha256'],
                object_file_in_artifact=hand['object']['original_artifact_member'],
                object_bytes=hand['object']['bytes'], object_sha256=hand['object']['sha256'])
            if hand['audit_format'] == 'complete_typed_examples_and_print_axioms':
                row['full_type_audit'] = dict(schema='original-full-type-audit-v1',
                    file='accepted_research_audits/' + module + '.ImportedAudit.lean.txt',
                    bytes=hand['audit']['bytes'], sha256=hand['audit']['sha256'],
                    typed_examples=len(hand['audited_endpoints']))
            else:
                require(module.endswith('.BNineClockControl') and
                        hand['audit_format'] == 'LEGACY_IMPORT_ONLY_PRINT_AXIOMS_NO_FULL_TYPED_EXAMPLES',
                        'preserve the genuine legacy BNine audit without invented typed examples')
            expected.append(row)
        history = [row for row in tuples['modules'] if row['module'] in HISTORY_REUSED]
        require([row['module'] for row in history] == HISTORY_REUSED, 'only two needed newly accepted history inputs')
        for hand in history:
            module = hand['module']
            expected.append(dict(module=module, artifact_label='accepted_fourteenth_history',
                audited_endpoints=hand['audited_endpoints'], module_status=hand['module_status'],
                source_file='accepted_research_sources/' + module.replace('.', '/') + '.lean.txt',
                source_file_in_artifact=hand['source_file_in_artifact'], source_bytes=hand['source_bytes'],
                source_sha256=hand['source_sha256'], object_bytes=hand['object_bytes'],
                object_sha256=hand['object_sha256'], object_file_in_artifact=hand['object_file_in_artifact'],
                full_type_audit=dict(schema='original-full-type-audit-v1',
                    file='accepted_research_audits/' + module + '.ImportedAudit.lean.txt',
                    bytes=hand['audit_bytes'], sha256=hand['audit_sha256'],
                    typed_examples=len(hand['audited_endpoints']))))
        artifacts['accepted_fourteenth_history'] = pin
        require(reference['accepted_research_modules'] == expected and len(expected) == 79 and
                reference['accepted_research_artifacts'] == artifacts,
                'exact seventy-nine genuine reusable research tuples and original carrier bindings')
        changed = {'runner.py', 'accepted_research.py', 'center_continuation.py'}
        for name, identity in original['prepared_files'].items():
            if name not in changed:
                require(reference['prepared_files'].get(name) == identity,
                        'unchanged historical evidence and mathematical bytes: ' + name)
        self.sharp_original_pins = original
        self.report['prior_history_acceptance'] = prior
        self.report['completed_history_native_stages_repeated'] = 0
        self.report['completed_history_inputs_selected'] = HISTORY_REUSED
        self.report['completed_history_unused_objects_restored'] = 0
        self.save()
