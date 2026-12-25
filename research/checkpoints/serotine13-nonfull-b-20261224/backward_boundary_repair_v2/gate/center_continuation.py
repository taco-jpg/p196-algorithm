"""Preserve the actual failed center-spec job and its completed, unused interfaces."""
import json
import re
from runtime_reuse import digest, require

FAILED_CENTER = 'P196Research13.BThirteenthComplementaryCenterSpec'
COMPLETED_UNUSED = [
    'P196Research13.BFourteenthComplementaryGrowthPrefix',
    'P196Research13.BThirteenthCorrelatedHistoryFilter',
    'P196Research13.BThirteenthCorrelatedHistoryFilterCert',
]
UNUSED_PRIOR_RESEARCH = [
    'P196Research13.BThirteenthCenterSearchSpec',
    'P196Research13.BThirteenthPrefixDefs',
]


class CenterContinuation:
    def check_prior_center_failure(self):
        reference = self.sharp_original_pins
        prior = reference['prior_center_failure']
        pin = prior['artifact_pin']
        require(pin['run_id'] == 51700223923 and pin['artifact_id'] == 17814282946 and
                pin['source_commit'] == 'de0d6c209a2d0682ab293bf6ca00e8ac6af96a93' and
                pin['run_attempt'] == 1 and pin['aggregate_status'] == 'FAILED' and
                pin['expected_conclusion'] == 'failure' and
                pin['zip_sha256'] == '11954560e0584aaaed52bf03d3b25b9421121244661dc69b45743baef579791f',
                'exact original failed center-spec artifact')
        raw = {}
        for name, identity in prior['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original center failure input: ' + name)
            raw[name] = data
        require(digest(raw['receipt.json']) == pin['receipt_sha256'] and
                digest(raw['pins.json']) == pin['pins_sha256'] and
                digest(raw['frozen_packet/runner.py']) == pin['runner_sha256'],
                'genuine original center receipt, pins and executed controller')
        original, report = json.loads(raw['pins.json']), json.loads(raw['receipt.json'])
        require(report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                report['pins_sha256'] == pin['pins_sha256'] and
                report['runner_sha256'] == pin['runner_sha256'], 'actual center run identity')
        failed = '03_' + FAILED_CENTER + '_compile'
        require(report['status'] == 'FAILED' and report['phase'] == failed and
                report['error'] == 'ValueError: ' + failed + ': actual native process did not pass' and
                report['all_requested_module_gates_passed'] is False and
                report['native_processes_started'] == 10 and
                all(report[k] == 3 for k in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']),
                'three genuinely completed interfaces followed by one failed compilation')
        require(original['schema'] == 'p196-r13-fourteenth-remaining-v5' and
                original['module_count'] == len(original['modules']) == 10 and
                sum(len(row['audited_endpoints']) for row in original['modules']) == 21,
                'exact original ten-module scope')
        require([row['module'] for row in report['modules']] ==
                    [row['module'] for row in original['modules'][:4]] and
                [row['module'] for row in original['modules'][:3]] == COMPLETED_UNUSED and
                all(row['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
                    for row in report['modules'][:3]) and
                report['modules'][3]['status'] == 'STARTING' and
                original['modules'][3]['module'] == FAILED_CENTER,
                'preserve the exact passed subset and failed center module')
        labels = [str(i).zfill(2) + '_' + original['modules'][i]['module'] + '_' + phase
                  for i in range(3) for phase in ['compile', 'replay', 'imported_audit']]
        require([step['label'] for step in report['steps']] == labels + [failed] and
                [step['exit'] for step in report['steps']] == [0] * 9 + [1],
                'exact original ten native processes')
        log, step = raw['logs/' + failed + '.log'], report['steps'][-1]
        require(digest(log) == step['log_sha256'] ==
                    'd2f0da13bdd02733f10f9e4db415f7fe0f5aa17460ad0d12b0f892f684e2d3a1' and
                step['status'] == 'FAILED' and step['wall_timeout'] is False and
                step['limits'] == reference['resource_limits'] and
                b"error: 'change' tactic failed" in log and
                b'decide (canCloseOddResidue12 (normalize s.node) s.residue = true)' in log,
                'unchanged actual Bool-precedence diagnostic and resource limits')
        for i, (target, state) in enumerate(zip(original['modules'][:3], report['modules'][:3])):
            require(target['source_sha256'] == state['source_sha256'] and state['same_object'] is True and
                    state['object_sha256_before_replay'] == state['object_sha256_after_replay'] ==
                    state['object_sha256_after_audit'], 'original completed same-object receipt')
            source = self.source_file(target['source_file']).read_bytes()
            audit = self.source_file(target['audit_file']).read_bytes()
            require(len(source) == target['source_bytes'] and digest(source) == target['source_sha256'] and
                    len(audit) == target['audit_bytes'] and digest(audit) == target['audit_sha256'],
                    'preserved original completed source and complete-type audit')
            for phase in ['compile', 'replay', 'imported_audit']:
                label = str(i).zfill(2) + '_' + target['module'] + '_' + phase
                successful = next(st for st in report['steps'] if st['label'] == label)
                evidence = raw['logs/' + label + '.log']
                self.check_fourteenth_passed_stage(successful, phase, target['module'], evidence)
                if phase == 'imported_audit':
                    findings = self.parse_axioms_text(evidence.decode())
                    require(findings == state['axioms'] and
                            set(findings) == set(target['audited_endpoints']) and
                            all(set(xs) <= set(reference['allowed_axioms']) for xs in findings.values()),
                            'genuine original imported type/axiom audit outputs')
        for key in ['dependencies', 'dependency_count', 'accepted_research_artifacts',
            'accepted_phase_modules', 'accepted_phase_artifact', 'accepted_phase_temporal_carrier',
            'accepted_sharp_guard_module', 'accepted_sharp_guard_artifact',
            'accepted_fourteenth_prefix_modules', 'accepted_fourteenth_prefix_artifact',
            'accepted_A6', 'accepted_Gate12', 'accepted_Gate5', 'runtime', 'toolchain',
            'resource_limits', 'allowed_axioms', 'claims', 'prior_restoration_failure',
            'object_helper_repair', 'prior_compile_replay', 'prior_control_failure',
            'prior_memory_failure', 'original_job_provenance_only_dependencies',
            'original_job_provenance_compatibility']:
            require(reference[key] == original[key], 'unchanged original prerequisite/safeguard: ' + key)
        retained = [row for row in original['accepted_research_modules']
                    if row['module'] not in UNUSED_PRIOR_RESEARCH]
        unused = [row for row in original['accepted_research_modules']
                  if row['module'] in UNUSED_PRIOR_RESEARCH]
        require(reference['accepted_research_modules'] == retained and len(retained) == 73 and
                sorted(row['module'] for row in unused) == UNUSED_PRIOR_RESEARCH and
                prior['unused_prior_research_tuples'] == unused,
                'only two actual unused research inputs omitted; all required tuples unchanged')
        require(len(reference['modules']) == reference['module_count'] == 7 and
                sum(len(row['audited_endpoints']) for row in reference['modules']) == 13,
                'only seven remaining modules and thirteen complete-type audits')
        repair = prior['source_repair']
        old_target = original['modules'][3]
        before = raw['frozen_packet/' + old_target['source_file']]
        after = self.source_file(old_target['source_file']).read_bytes()
        require(digest(before) == old_target['source_sha256'] == repair['original_source_sha256'] and
                len(before) == old_target['source_bytes'] and
                digest(after) == repair['repaired_source_sha256'] and len(after) == repair['repaired_source_bytes'],
                'exact original failed source and reviewed parentheses-only replacement')
        old_text = ('  change decide (s.node.grammar = 6 ∧ s.depthCap = 14) &&\n'
                    '    canCloseOddResidue12 (normalize s.node) s.residue = true\n')
        new_text = ('  change (decide (s.node.grammar = 6 ∧ s.depthCap = 14) &&\n'
                    '    canCloseOddResidue12 (normalize s.node) s.residue) = true\n')
        require(before.decode().count(old_text) == 1 and
                before.decode().replace(old_text, new_text, 1).encode() == after,
                'only the two explicit Bool-conjunction parentheses change')
        public_types = lambda text: re.findall(r'^theorem\s+[^\s:(]+[\s\S]*?(?=:=)', text, re.M)
        require(public_types(before.decode()) == public_types(after.decode()) and
                len(public_types(before.decode())) == 3, 'all three public statements byte-identical')
        for row, old in zip(reference['modules'], original['modules'][3:]):
            expected = dict(old)
            if old['module'] == FAILED_CENTER:
                expected.update(source_sha256=digest(after), source_bytes=len(after))
            require(row == expected, 'six other sources and all thirteen full audits unchanged')
        changed = {'runner.py', 'accepted_research.py', 'memory_continuation.py', old_target['source_file']}
        for name, identity in original['prepared_files'].items():
            if name not in changed:
                require(reference['prepared_files'].get(name) == identity,
                        'unchanged historical packet input: ' + name)
        self.center_original_pins = original
        self.center_failure_raw = raw
        self.center_original_source_file = old_target['source_file']
        self.report['prior_center_failure'] = prior
        self.report['prior_center_failure_preserved'] = True
        self.report['newly_completed_unused_interfaces'] = COMPLETED_UNUSED
        self.report['newly_completed_unused_native_stages'] = 0
        self.report['newly_completed_unused_objects_restored'] = 0
        self.save()

    def center_reference_source(self, relative):
        if relative == self.center_original_source_file:
            raw = self.center_failure_raw['frozen_packet/' + relative]
        else:
            raw = self.source_file(relative).read_bytes()
        require(digest(raw) == self.center_original_pins['prepared_files'][relative],
                'exact historical v5 source context for earlier failure validation')
        return raw
