"""Bind failed run51696656971 and reuse its exact completed subset without replay."""
import json
import re
from runtime_reuse import digest, require

FAILED_MODULE = 'P196Research13.BFourteenthComplementaryGrowthPrefix'
ACCEPTED_MEMORY_MODULES = [
    'P196Research13.BFourteenthGrowthPrefixActual',
    'P196Research13.BDeltaOneFourteenthNongrowth',
    'P196Research13.BFourteenthZeroPrefixDefs',
    'P196Research13.BFourteenthZeroPrefixActual',
    'P196Research13.BDeltaOneFourteenthRefined',
    'P196Research13.BDeltaOneFourteenthGrowthProfiles',
    'P196Research13.BDeltaOneFourteenthGrowthClock',
]


class MemoryContinuation:
    def check_prior_memory_failure(self):
        reference = self.center_original_pins
        prior = reference['prior_memory_failure']
        pin = reference['accepted_research_artifacts']['accepted_fourteenth_completed']
        require(pin['run_id'] == 51696656971 and pin['artifact_id'] == 17813333648 and
                pin['source_commit'] == 'ea9dd1b9815c350adf361067cbbb084b3aa4b789' and
                pin['run_attempt'] == 1 and pin['aggregate_status'] == 'FAILED' and
                pin['expected_conclusion'] == 'failure', 'exact original memory-failure carrier')
        raw = {}
        for name, identity in prior['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original memory-failure input: ' + name)
            raw[name] = data
        require(digest(raw['receipt.json']) == pin['receipt_sha256'] and
                digest(raw['pins.json']) == pin['pins_sha256'] and
                digest(raw['frozen_packet/runner.py']) == pin['runner_sha256'],
                'genuine original receipt, pins and controller')
        original, report = json.loads(raw['pins.json']), json.loads(raw['receipt.json'])
        require(report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                report['pins_sha256'] == pin['pins_sha256'] and
                report['runner_sha256'] == pin['runner_sha256'], 'actual source/run/attempt')
        failed = '08_' + FAILED_MODULE + '_compile'
        require(report['status'] == 'FAILED' and report['phase'] == failed and
                report['error'] == 'ValueError: ' + failed + ': actual native process did not pass' and
                report['all_requested_module_gates_passed'] is False and
                report['native_processes_started'] == 25 and
                all(report[k] == 8 for k in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']),
                'preserve eight genuinely completed modules and the subsequent failure')
        require(original['schema'] == 'p196-r13-fourteenth-control-continuation-v4' and
                original['module_count'] == len(original['modules']) == 18 and
                sum(len(row['audited_endpoints']) for row in original['modules']) == 35,
                'exact original eighteen-module scope')
        require([row['module'] for row in report['modules']] ==
                    [row['module'] for row in original['modules'][:9]] and
                all(row['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED'
                    for row in report['modules'][:8]) and
                report['modules'][8]['status'] == 'STARTING' and
                original['modules'][8]['module'] == FAILED_MODULE,
                'actual ordered accepted subset and unreplayed failed module')
        labels = [str(i).zfill(2) + '_' + original['modules'][i]['module'] + '_' + phase
                  for i in range(8) for phase in ['compile', 'replay', 'imported_audit']]
        require([step['label'] for step in report['steps']] == labels + [failed] and
                [step['exit'] for step in report['steps']] == [0] * 24 + [1],
                'exact original twenty-five native processes')
        log, step = raw['logs/' + failed + '.log'], report['steps'][-1]
        require(log == b'INTERNAL PANIC: out of memory\n' and
                digest(log) == step['log_sha256'] and step['status'] == 'FAILED' and
                step['wall_timeout'] is False and step['limits'] == reference['resource_limits'],
                'actual memory diagnostic with unchanged resource caps')
        for key in ['dependencies', 'dependency_count', 'accepted_phase_modules',
            'accepted_phase_artifact', 'accepted_phase_temporal_carrier',
            'accepted_sharp_guard_module', 'accepted_sharp_guard_artifact',
            'accepted_fourteenth_prefix_modules', 'accepted_fourteenth_prefix_artifact',
            'accepted_A6', 'accepted_Gate12', 'accepted_Gate5', 'runtime', 'toolchain',
            'resource_limits', 'allowed_axioms', 'claims', 'prior_restoration_failure',
            'object_helper_repair', 'prior_compile_replay', 'prior_control_failure',
            'original_job_provenance_only_dependencies', 'original_job_provenance_compatibility']:
            require(reference[key] == original[key], 'unchanged original prerequisites/safeguards: ' + key)
        selected = [row for row in reference['accepted_research_modules']
                    if row['artifact_label'] == 'accepted_fourteenth_completed']
        retained = [row for row in reference['accepted_research_modules']
                    if row['artifact_label'] != 'accepted_fourteenth_completed']
        require(retained == original['accepted_research_modules'] and len(retained) == 68 and
                [row['module'] for row in selected] == ACCEPTED_MEMORY_MODULES,
                'exact old68 plus seven required newly completed interfaces')
        require({key: value for key, value in reference['accepted_research_artifacts'].items()
                 if key != 'accepted_fourteenth_completed'} == original['accepted_research_artifacts'],
                'all original accepted artifact identities retained')
        for row, target, state in zip(selected, original['modules'][1:8], report['modules'][1:8]):
            require(row['module'] == target['module'] == state['module'] and
                    row['module_status'] == state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                    row['source_sha256'] == target['source_sha256'] == state['source_sha256'] and
                    row['source_bytes'] == target['source_bytes'] and
                    row['audited_endpoints'] == target['audited_endpoints'] and
                    state['same_object'] is True and
                    all(state[key] == row['object_sha256'] for key in ['object_sha256_before_replay',
                        'object_sha256_after_replay', 'object_sha256_after_audit']),
                    'genuine newly completed same-object tuple')
            binding = row['full_type_audit']
            require(binding['schema'] == 'original-full-type-audit-v1' and
                    binding['bytes'] == target['audit_bytes'] and
                    binding['sha256'] == target['audit_sha256'] and
                    binding['typed_examples'] == target['typed_examples'],
                    'exact original complete imported type audit')
        require(len(reference['modules']) == reference['module_count'] == 10 and
                sum(len(row['audited_endpoints']) for row in reference['modules']) == 21,
                'only ten remaining modules and21 complete-type audits')
        repair = prior['source_repair']
        old_target = original['modules'][8]
        before = raw['frozen_packet/' + old_target['source_file']]
        after = self.center_reference_source(old_target['source_file'])
        require(digest(before) == old_target['source_sha256'] == repair['original_source_sha256'] and
                len(before) == old_target['source_bytes'] and
                digest(after) == repair['repaired_source_sha256'] and len(after) == repair['repaired_source_bytes'],
                'exact old memory-failing source and independently reviewed replacement')
        public_types = lambda text: re.findall(r'^theorem\s+[^\s:(]+[\s\S]*?(?=:=)', text, re.M)
        require(public_types(before.decode()) == public_types(after.decode()) and
                len(public_types(before.decode())) == 4,
                'all four public theorem statements byte-identical')
        for row, old in zip(reference['modules'], original['modules'][8:]):
            expected = dict(old)
            if old['module'] == FAILED_MODULE:
                expected.update(source_sha256=digest(after), source_bytes=len(after))
            require(row == expected, 'all other target metadata and full-type audits unchanged')
        changed = {'runner.py', 'accepted_research.py', 'accepted_fourteenth_prefixes.py',
                   old_target['source_file']}
        for name, identity in original['prepared_files'].items():
            if name not in changed:
                require(reference['prepared_files'].get(name) == identity,
                        'unchanged original frozen input: ' + name)
        self.memory_original_pins = original
        self.memory_failure_raw = raw
        self.memory_original_source_file = old_target['source_file']
        self.report['prior_memory_failure'] = prior
        self.report['prior_memory_failure_preserved'] = True
        self.report['accepted_completed_but_unneeded_modules'] = [original['modules'][0]['module']]
        self.save()

    def control_reference_source(self, relative):
        if relative == self.memory_original_source_file:
            raw = self.memory_failure_raw['frozen_packet/' + relative]
        else:
            raw = self.center_reference_source(relative)
        require(digest(raw) == self.memory_original_pins['prepared_files'][relative],
                'exact historical v4 source context for earlier failure validation')
        return raw
