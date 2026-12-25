"""Bind the accepted eleven-module sharp gate without repeating native stages."""
import json
import re
from runtime_reuse import digest, require

CURRENT_ARTIFACT_PIN = json.loads("{\"artifact_id\":17818100721,\"run_id\":51707712817,\"run_attempt\":1,\"source_commit\":\"566eb2ce67ea13abf7ea44ae3e85b4ab123c75ad\",\"expected_conclusion\":\"success\",\"aggregate_status\":\"SHARP_REMAINING_WIDTH_CONTROL_GATES_PASSED\",\"zip_sha256\":\"614641354e77ff0db202984a6ba78fc2ac95c4e2f58bba3a875b6745c8beb1ac\",\"pins_sha256\":\"4e79b100b4b809bed4a65899e4446b53fb18422202bcbd89c84da4e49fa385ad\",\"receipt_sha256\":\"656b668d51b3d89d96ed2057cd24b66829bd7f3281a73c9c9de55a52d963a0c5\",\"runner_sha256\":\"15e31a272b91867be3cab838e41dd32145d4ef05cb99e035784da98f03fcaf63\"}")
CANONICAL_ROW = json.loads("{\"module\":\"P196Research13.BTwelfthCanonicalResidue\",\"artifact_label\":\"accepted_thirteenth_interfaces\",\"audited_endpoints\":[\"P196Research13.BTwelfthCanonicalResidue.odd_paired_value_mod_eleven\",\"P196Research13.BTwelfthCanonicalResidue.half_residue_value_mod_eleven\",\"P196Research13.BTwelfthCanonicalResidue.canonical_odd_zero_iff\",\"P196Research13.BTwelfthCanonicalResidue.actual_late_odd_center\",\"P196Research13.BTwelfthCanonicalResidue.actual_twelfth_growth_source_residue\"],\"module_status\":\"COMPILE_REPLAY_IMPORTED_AUDIT_PASSED\",\"source_file\":\"accepted_research_sources/P196Research13/BTwelfthCanonicalResidue.lean.txt\",\"source_file_in_artifact\":\"frozen_packet/sources/P196Research13/BTwelfthCanonicalResidue.lean.txt\",\"source_bytes\":7721,\"source_sha256\":\"35e84af11a29a781463765549794d6ec1e54c6575c1403cdb2bd3e42faf9bbde\",\"object_bytes\":572168,\"object_sha256\":\"2ed4786236a1d6f121c1e4b7b9a806002304c3f1542f2058486632ed1fee8a48\",\"object_file_in_artifact\":\"candidate_objects/P196Research13/BTwelfthCanonicalResidue.olean\",\"full_type_audit\":{\"schema\":\"original-full-type-audit-v1\",\"file\":\"accepted_research_audits/P196Research13.BTwelfthCanonicalResidue.ImportedAudit.lean.txt\",\"bytes\":1629,\"sha256\":\"27d22cd708dc9ca8661a1faeb5b5fbcc50e2f90154af34506b40941a6731a0b8\",\"typed_examples\":5}}")
SELECTED_SHARP = [
    'P196Research13.BOriginalTime113',
    'P196Research13.BOriginalFrom100FourteenthWindow',
    'P196Research13.BOriginalTime119',
    'P196Research13.BThirteenthLargeWidthSearchSpec',
]
UNNEEDED_OLD_INPUTS = {
    'P196Research13.BNineClockControl',
    'P196Research13.BThirteenthFixedWordObstruction',
    'P196Research13.BTwelfthGrowthLargeControl',
}


class BackwardContext:
    def check_prior_sharp_acceptance(self):
        prior = self.p['prior_sharp_acceptance']
        pin = prior['artifact_pin']
        require(pin == CURRENT_ARTIFACT_PIN, 'exact original sharp success artifact')
        raw = {}
        for name, identity in prior['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original sharp evidence: ' + name)
            raw[name] = data
        require(digest(raw['receipt.json']) == pin['receipt_sha256'] and
                digest(raw['pins.json']) == pin['pins_sha256'] and
                digest(raw['frozen_packet/runner.py']) == pin['runner_sha256'],
                'actual executed receipt, pins and controller')
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        handoff = json.loads(raw['accepted_tuples.json'])
        require(handoff['artifact_pin'] == pin and
                report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                report['pins_sha256'] == pin['pins_sha256'] and
                report['runner_sha256'] == pin['runner_sha256'],
                'genuine original source/run/attempt and accepted tuple carrier')
        require(original['schema'] == 'p196-r13-sharp-continuation-v2' and
                original['module_count'] == len(original['modules']) == 11 and
                sum(len(row['audited_endpoints']) for row in original['modules']) == 48 and
                report['status'] == pin['aggregate_status'] and report['phase'] == 'complete' and
                report['all_requested_module_gates_passed'] is True and
                report['canonical_whole_project_pass'] is False and
                report['p196_proved_or_disproved'] is False and
                report['native_processes_started'] == 33 and
                all(report[key] == 11 for key in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']) and
                report['exact_transitive_dependency_count'] == 184,
                'original eleven full gates and forty-eight intended-type audits')
        require(all(report[key] == 0 for key in [
                    'accepted_research_native_stages_repeated',
                    'accepted_phase_native_stages_repeated',
                    'accepted_sharp_guard_native_stages_repeated',
                    'accepted_fourteenth_prefix_native_stages_repeated',
                    'accepted_from100_native_stages_repeated',
                    'dependency_proof_compilations', 'dependency_replays']) and
                report['original_sharp_aggregate_failure_preserved'] is True,
                'From100 and other accepted inputs were not rerun; old failure retained')
        original_names = [row['module'] for row in original['modules']]
        require([row['module'] for row in report['modules']] == original_names and
                [row['module'] for row in handoff['modules']] == original_names,
                'all eleven accepted outputs in original order')
        labels = [str(index).zfill(2) + '_' + module + '_' + phase
                  for index, module in enumerate(original_names)
                  for phase in ['compile', 'replay', 'imported_audit']]
        require([step['label'] for step in report['steps']] == labels and
                [step['exit'] for step in report['steps']] == [0] * 33 and
                set(raw) == {'receipt.json', 'pins.json', 'frozen_packet/runner.py',
                             'accepted_tuples.json'} | {'logs/' + label + '.log' for label in labels},
                'exact thirty-three processes and complete raw evidence context')
        for index, (target, state, hand) in enumerate(zip(
                original['modules'], report['modules'], handoff['modules'])):
            module = target['module']
            require(state['status'] == hand['module_status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                    state['same_object'] is True and
                    target['source_sha256'] == state['source_sha256'] == hand['source_sha256'] and
                    hand['object_bytes'] > 0 and
                    all(state[key] == hand['object_sha256'] for key in [
                        'object_sha256_before_replay', 'object_sha256_after_replay',
                        'object_sha256_after_audit']),
                    'same genuine source/object through three original stages: ' + module)
            source = self.source_file(target['source_file']).read_bytes()
            audit = self.source_file(target['audit_file']).read_bytes()
            require(digest(source) == target['source_sha256'] and
                    len(source) == target['source_bytes'] == hand['source_bytes'] and
                    digest(audit) == target['audit_sha256'] == hand['audit_sha256'] and
                    len(audit) == target['audit_bytes'] == hand['audit_bytes'] and
                    target['typed_examples'] == len(target['audited_endpoints']) and
                    target['audited_endpoints'] == hand['audited_endpoints'],
                    'original source and complete intended-type audit')
            audit_text = audit.decode()
            require(re.findall(r'^import[ \t]+([^\r\n]+)', audit_text, re.M) == [module] and
                    re.findall(r'^\s*#print\s+axioms\s+([^\s]+)\s*$', audit_text, re.M) ==
                        target['audited_endpoints'] and
                    len(re.findall(r'^\s*example\b', audit_text, re.M)) == target['typed_examples'],
                    'original typed examples and exact axiom targets')
            stages = report['steps'][3 * index:3 * index + 3]
            require(hand['original_steps'] == stages and hand['current_native_stages'] == 0,
                    'original successful stage attribution')
            for phase, stage in zip(['compile', 'replay', 'imported_audit'], stages):
                log = raw['logs/' + stage['label'] + '.log']
                self.check_fourteenth_passed_stage(stage, phase, module, log)
                if phase == 'imported_audit':
                    findings = self.parse_axioms_text(log.decode())
                    require(findings == state['axioms'] == hand['axioms'] and
                            set(findings) == set(target['audited_endpoints']) and
                            all(set(xs) <= set(self.p['allowed_axioms']) for xs in findings.values()),
                            'genuine original axiom stdout for all complete intended types')

        for key in ['dependencies', 'dependency_count', 'accepted_phase_modules',
                'accepted_phase_artifact', 'accepted_phase_temporal_carrier',
                'accepted_sharp_guard_module', 'accepted_sharp_guard_artifact',
                'accepted_fourteenth_prefix_modules', 'accepted_fourteenth_prefix_artifact',
                'accepted_A6', 'accepted_Gate12', 'accepted_Gate5', 'runtime', 'toolchain',
                'resource_limits', 'allowed_axioms', 'claims', 'prior_restoration_failure',
                'object_helper_repair', 'prior_compile_replay', 'prior_control_failure',
                'prior_memory_failure', 'prior_center_failure', 'prior_history_acceptance',
                'prior_sharp_failure', 'original_job_provenance_only_dependencies',
                'original_job_provenance_compatibility']:
            require(self.p[key] == original[key], 'unchanged prerequisite or historical evidence: ' + key)
        retained = [row for row in original['accepted_research_modules']
                    if row['module'] not in UNNEEDED_OLD_INPUTS]
        require(len(retained) == 77 and
                {row['module'] for row in original['accepted_research_modules']
                 if row['module'] not in {r['module'] for r in retained}} == UNNEEDED_OLD_INPUTS,
                'only three source-closure-unneeded old control objects omitted')
        expected = retained + [CANONICAL_ROW]
        original_by_name = {row['module']: row for row in handoff['modules']}
        for module in SELECTED_SHARP:
            hand = original_by_name[module]
            expected.append(dict(module=module, artifact_label='accepted_sharp_interfaces',
                audited_endpoints=hand['audited_endpoints'], module_status=hand['module_status'],
                source_file='accepted_research_sources/' + module.replace('.', '/') + '.lean.txt',
                source_file_in_artifact=hand['source_file_in_artifact'],
                source_bytes=hand['source_bytes'], source_sha256=hand['source_sha256'],
                object_bytes=hand['object_bytes'], object_sha256=hand['object_sha256'],
                object_file_in_artifact=hand['object_file_in_artifact'],
                full_type_audit=dict(schema='original-full-type-audit-v1',
                    file='accepted_research_audits/' + module + '.ImportedAudit.lean.txt',
                    bytes=hand['audit_bytes'], sha256=hand['audit_sha256'],
                    typed_examples=len(hand['audited_endpoints']))))
        require(self.p['accepted_research_modules'] == expected and len(expected) == 82 and
                self.p['accepted_research_artifacts'] ==
                    dict(original['accepted_research_artifacts'], accepted_sharp_interfaces=pin),
                'exact retained77, old CanonicalResidue and four genuine sharp outputs')
        require(original['accepted_research_artifacts']['accepted_thirteenth_interfaces'][
                    'receipt_sha256'] ==
                    'eba14df2e4f039b6b99945b5d1a298829d54d14a60566054020148922e32b0be',
                'CanonicalResidue retains its genuine original acceptance carrier')
        canonical_handoff = json.loads(self.source_file('accepted_canonical_residue_handoff.json').read_bytes())
        require(canonical_handoff['module'] == CANONICAL_ROW['module'] and
                canonical_handoff['files']['source']['sha256'] == CANONICAL_ROW['source_sha256'] and
                canonical_handoff['files']['object']['sha256'] == CANONICAL_ROW['object_sha256'] and
                canonical_handoff['files']['audit']['sha256'] == CANONICAL_ROW['full_type_audit']['sha256'] and
                canonical_handoff['audited_endpoints'] == CANONICAL_ROW['audited_endpoints'],
                'original CanonicalResidue source/object/full-type handoff')
        for name, identity in original['prepared_files'].items():
            if name not in ['runner.py', 'accepted_research.py', 'sharp_continuation.py']:
                require(self.p['prepared_files'].get(name) == identity,
                        'unchanged previous sources, audits and historical helper input: ' + name)
        old_helper = self.source_file('prior_sharp_acceptance/sharp_continuation.py').read_text()
        new_helper = self.source_file('sharp_continuation.py').read_text()
        require(digest(old_helper.encode()) == original['prepared_files']['sharp_continuation.py'] and
                old_helper.count('    def check_prior_sharp_failure(self):\n') == 1 and
                old_helper.replace('self.p[', 'reference[').replace(
                    '    def check_prior_sharp_failure(self):\n',
                    '    def check_prior_sharp_failure(self):\n        reference = self.backward_original_pins\n',
                    1) == new_helper,
                'previous sharp validator changes only its bound historical reference')
        require(prior['original_requested_modules'] == 11 and
                prior['original_requested_endpoints'] == 48 and
                prior['original_native_processes'] == 33 and
                prior['selected_accepted_modules'] == 4 and
                prior['selected_accepted_endpoints'] == 9 and
                prior['accepted_native_stages_repeated'] == 0,
                'exact source-closure selection with all accepted native stages reused')
        self.backward_original_pins = original
        self.report['prior_sharp_acceptance'] = prior
        self.report['completed_sharp_inputs_selected'] = SELECTED_SHARP
        self.report['completed_sharp_native_stages_repeated'] = 0
        self.report['completed_sharp_unused_objects_restored'] = 0
        self.report['completed_sharp_unneeded_modules'] = [
            module for module in original_names if module not in SELECTED_SHARP]
        self.save()
