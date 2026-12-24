#!/usr/bin/env python3
"""Verify only the twelve remaining original thirteenth-boundary, residue, and control modules.

Accepted P196 and research dependencies are restored by exact identity only.
The original failed aggregates remain unchanged; only explicitly passed
module subresults are reused. Each new target receives
strict compilation, same-object official replay, and a separate imported audit.
Preparation/identity modes start no compiler, checker, or network request.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import subprocess
import sys
import time
import urllib.request

from accepted_objects import AcceptedObjects
from accepted_research import AcceptedResearch
from accepted_phase import AcceptedPhase
from runtime_reuse import ArtifactRuntime, SafeRedirect, digest, file_sha, require, save_json


MODULES = ['P196Research13.BTwelfthCanonicalResidue', 'P196Research13.BTwelfthResidueZeroControl', 'P196Research13.BTwelfthGrowthLargeControl', 'P196Research13.BDeltaOneThirteenthProfiles', 'P196Research13.BDeltaOneThirteenthClock', 'P196Research13.BThirteenthPrefixDefs', 'P196Research13.BThirteenthFixedWordObstruction', 'P196Research13.BThirteenthFixedWordActual', 'P196Research13.BDeltaOneThirteenthNongrowthProfiles', 'P196Research13.BDeltaOneThirteenthNongrowthClock', 'P196Research13.BDeltaOneThirteenthHistory', 'P196Research13.BThirteenthCenterSearchSpec']
NAMESPACES = {'P196Research13.BTwelfthCanonicalResidue': 'P196Research13.BTwelfthCanonicalResidue', 'P196Research13.BTwelfthResidueZeroControl': 'P196Research13.BTwelfthResidueZeroControl', 'P196Research13.BTwelfthGrowthLargeControl': 'P196Research13.BTwelfthGrowthLargeControl', 'P196Research13.BDeltaOneThirteenthProfiles': 'P196Research13.BDeltaOneThirteenthProfiles', 'P196Research13.BDeltaOneThirteenthClock': 'P196Research13.BDeltaOneThirteenthClock', 'P196Research13.BThirteenthPrefixDefs': 'P196Research13.BThirteenthPrefix', 'P196Research13.BThirteenthFixedWordObstruction': 'P196Research13.BThirteenthFixedWordObstruction', 'P196Research13.BThirteenthFixedWordActual': 'P196Research13.BThirteenthFixedWordActual', 'P196Research13.BDeltaOneThirteenthNongrowthProfiles': 'P196Research13.BDeltaOneThirteenthNongrowthProfiles', 'P196Research13.BDeltaOneThirteenthNongrowthClock': 'P196Research13.BDeltaOneThirteenthNongrowthClock', 'P196Research13.BDeltaOneThirteenthHistory': 'P196Research13.BDeltaOneThirteenthHistory', 'P196Research13.BThirteenthCenterSearchSpec': 'P196Research13.BThirteenthCenterSearch'}
ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']
LIMITS = {'address_space_bytes': 8589934592, 'cpu_seconds': 1200,
          'wall_seconds': 1200, 'kernel_processes': 1}


def utc_now():
    return datetime.now(timezone.utc).isoformat(timespec='milliseconds')


def imports(source):
    return re.findall(r'^import\s+([^\s]+)', source, re.M)


def parse_axioms(text):
    # Both outputs are produced by Lean 4.19; the bracket list may wrap.
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|"
                         r"does not depend on any axioms)")
    require(not pattern.sub('', text).strip(), 'unrecognized imported axiom audit output')
    findings = {}
    for match in pattern.finditer(text):
        require(match[1] not in findings, 'exactly one result per audited declaration')
        findings[match[1]] = [name.strip() for name in (match[2] or '').split(',')
                            if name.strip()]
    return findings


class Hold(RuntimeError):
    pass


class Gate(ArtifactRuntime, AcceptedObjects, AcceptedResearch, AcceptedPhase):
    def __init__(self, args):
        self.pins_path = Path(args.pins).resolve()
        self.source_root = self.pins_path.parent
        self.p = json.loads(self.pins_path.read_text())
        self.work, self.output = Path(args.work).resolve(), Path(args.output).resolve()
        require(self.work != self.output and self.source_root not in [self.work, self.output],
                'source, work, and evidence directories are distinct')
        self.work.mkdir(parents=True, exist_ok=True)
        self.output.mkdir(parents=True, exist_ok=True)
        require(not (self.output / 'receipt.json').exists(), 'do not overwrite prior gate evidence')
        self.identity_only = args.identity_only
        self.local = json.loads(Path(args.local_inputs).read_text()) if args.local_inputs else {}
        require(not self.local or self.identity_only, 'local archive inputs only for identity checks')
        self.opener = urllib.request.build_opener(SafeRedirect())
        self.base = 'https://api.github.com/repos/' + self.p['repository']
        self.report = {
            'schema': self.p['schema'], 'status': 'PREPARING', 'phase': 'source_preflight',
            'started_at_utc': utc_now(), 'workflow_commit': os.environ.get('GITHUB_SHA'),
            'workflow_run': os.environ.get('GITHUB_RUN_ID'),
            'workflow_attempt': os.environ.get('GITHUB_RUN_ATTEMPT'),
            'runner_sha256': file_sha(__file__), 'pins_sha256': file_sha(self.pins_path),
            'prior_source_checkpoint': self.p['prior_source_checkpoint'],
            'claims': self.p['claims'], 'artifacts': {}, 'steps': [], 'modules': [],
            'native_processes_started': 0, 'canonical_whole_project_pass': False,
            'proof_module_compilations': 0, 'prior_compilations_reused': 0,
            'mathematical_module_replays': 0, 'imported_audit_compilations': 0,
            'complete_certificate_verified': False, 'all_requested_module_gates_passed': False,
            'scope': self.p['scope']}
        self.save()

    def save(self):
        save_json(self.output / 'receipt.json', self.report)

    def source_file(self, relative):
        path = PurePosixPath(relative)
        require(not path.is_absolute() and '..' not in path.parts and '\\' not in relative,
                'regular packet-relative file')
        local = self.source_root / Path(*path.parts)
        require(local.is_file() and not local.is_symlink(), 'regular frozen input: ' + relative)
        return local

    def preflight(self):
        require(self.p['schema'] == 'p196-r13-thirteenth-controls-canonical-residue-v4', 'fixed selective twelve-module source-reviewed schema')
        require([r['module'] for r in self.p['modules']] == MODULES and self.p['module_count'] == 12,
                'exact twelve remaining modules in dependency order')
        require(self.p['resource_limits'] == LIMITS, 'original 8GiB/1200s single-process caps')
        require(self.p['toolchain'] == self.p['runtime']['toolchain'] == 'leanprover/lean4:v4.19.0',
                'exact Lean toolchain')
        require(self.p['allowed_axioms'] == ALLOWED and not any(self.p['claims'].values()),
                'only standard axioms and no premature wider acceptance claim')
        require(self.p['workflow_file'] == 'serotine13-thirteenth-controls-canonical-residue.yml' and
                self.p['workflow_ref'] == 'refs/heads/research/serotine13-nonfull-b-verify-20261224',
                'same coordinated ref and distinct consumer workflow')
        for relative, expected in self.p['prepared_files'].items():
            require(file_sha(self.source_file(relative)) == expected, 'frozen packet input: ' + relative)
        self.check_latest_partial_failure()
        self.check_prior_restoration_failure()
        self.check_prior_native_failure()
        provenance = self.p['original_job_provenance_only_dependencies']
        require([row['module'] for row in provenance] == [
            'P196.Direct196Overflow.ZeroGapBValue', 'P196.Foundations.IncomingCarry'],
            'fixed two unused original-job provenance records')
        rules = self.p['original_job_provenance_compatibility']
        require(set(rules) == {'accepted_twelfth_control', 'accepted_twelfth_profiles',
                              'accepted_twelfth_prefix_interfaces'},
                'only the three observed original93-module carriers')
        for label, rule in rules.items():
            require(rule['original_pin'] == self.p['accepted_research_artifacts'][label] and
                    rule['unused_original_dependencies'] == provenance,
                    'per-original-pin exact provenance whitelist')
        self.sources = {}
        earlier, audited = set(), set()
        for row in self.p['modules']:
            module = row['module']
            raw = self.source_file(row['source_file']).read_bytes()
            require(len(raw) == row['source_bytes'] and digest(raw) == row['source_sha256'],
                    'exact frozen consumer source')
            source = raw.decode()
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b', source),
                    'no unchecked proof command')
            require(imports(source) == row['imports'] and
                    all(x in earlier for x in row['imports'] if x in MODULES), 'exact ordered consumer imports')
            require(row['namespace'] == NAMESPACES[module] and row['allowed_axioms'] == ALLOWED,
                    'exact namespace and permitted axiom scope')
            names = [NAMESPACES[module] + '.' + name for name in
                     re.findall(r'^theorem\s+([^\s:(]+)', source, re.M)]
            require(names == row['audited_endpoints'] and names and not audited.intersection(names),
                    'audit every public consumer theorem exactly once')
            require(row['compile_mode'] == 'fresh_compile', 'only twelve remaining mathematical targets')
            audit_raw = self.source_file(row['audit_file']).read_bytes()
            require(len(audit_raw) == row['audit_bytes'] and digest(audit_raw) == row['audit_sha256'],
                    'exact frozen full-type imported audit')
            audit_source = audit_raw.decode()
            require(imports(audit_source) == [module], 'typed audit imports only its exact target')
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b', audit_source),
                    'no unchecked command in typed imported audit')
            printed = re.findall(r'^\s*#print\s+axioms\s+([^\s]+)\s*$', audit_source, re.M)
            require(printed == names and
                    len(re.findall(r'^\s*example\b', audit_source, re.M)) == len(names),
                    'one complete typed example and one exact axiom query per public endpoint')
            self.sources[module] = source
            earlier.add(module)
            audited.update(names)
        require(len(audited) == 50, 'exact50 public endpoints across twelve remaining modules')
        deps = self.p['dependencies']
        require(len(deps) == self.p['dependency_count'] == len({r['module'] for r in deps}) == 91,
                'exact91 accepted P196 dependencies')
        require(Counter(r['evidence'] for r in deps) == {'A6 original ledger': 28,
            'Gate12 original accepted report; exact source/object key reused': 61,
            'Gate5 original fresh replay report and exact official ledger': 2}, 'original accepted P196 scope')
        research = self.p['accepted_research_modules']
        require(len(research) == len({r['module'] for r in research}) == 62,
                'exact62 accepted research dependencies')
        require(Counter(r['artifact_label'] for r in research) == {
            'accepted_history_core': 39, 'accepted_prefix_core': 4, 'accepted_earlier_history': 1,
            'accepted_ninth_history': 3, 'accepted_tenth_profiles': 1,
            'accepted_tenth_growth_defs': 1, 'accepted_tenth_nongrowth': 2,
            'accepted_eleventh_history': 4, 'accepted_nine_control': 1, 'accepted_twelfth_profiles': 2, 'accepted_twelfth_prefix_interfaces': 2,
            'accepted_twelfth_control': 1, 'accepted_twelfth_residue_signature': 1},
                'exact accepted research closure; unused tenth and eleventh wrapper modules excluded')
        phase = self.p['accepted_phase_modules']
        require(phase == [], 'no phase objects in this exact source import closure')
        require(not set(r['module'] for r in phase).intersection(r['module'] for r in deps + research),
                'disjoint original dependency paths')
        self.accepted_research_sources = {}
        for row in research + phase:
            raw = self.source_file(row['source_file']).read_bytes()
            require(len(raw) == row['source_bytes'] and digest(raw) == row['source_sha256'],
                    'frozen accepted research source: ' + row['module'])
            self.accepted_research_sources[row['module']] = raw.decode()
        self.check_closure(use_restored=False)
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for relative in self.p['prepared_files']:
            target = self.output / 'frozen_packet' / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_file(relative), target)
        self.report.update(candidate_module_count=12, audited_declaration_count=50,
            accepted_research_dependency_count=62, accepted_phase_dependency_count=0, preparation_hold=self.p['preparation_hold'])
        self.save()


    def check_latest_partial_failure(self):
        pin = self.p['latest_failed_native_execution']
        artifact = pin['artifact_pin']
        raw = {}
        for name, identity in pin['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact latest partial-success and failed-continuation evidence')
            raw[name] = data
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        self.original_full_scope_pins = original
        require(report['workflow_commit'] == artifact['source_commit'] and
                str(report['workflow_run']) == str(artifact['run_id']) and
                str(report['workflow_attempt']) == str(artifact['run_attempt']),
                'original partial-success workflow identity')
        require(report['status'] == artifact['aggregate_status'] == 'FAILED' and
                artifact['expected_conclusion'] == 'failure' and
                report['phase'] == pin['failed_phase'] == '01_P196Research13.BTwelfthCanonicalResidue_compile' and
                report['error'] == pin['error'], 'preserve the actual failed aggregate and phase')
        require(report['pins_sha256'] == digest(raw['pins.json']) == artifact['pins_sha256'] and
                report['runner_sha256'] == digest(raw['runner.py']) == artifact['runner_sha256'],
                'exact actually executed parent inputs')
        require(report['native_processes_started'] == pin['original_native_processes'] == 4 and
                len(report['steps']) == 4 and len(report['modules']) == 2 and
                all(report[key] == 1 for key in ['proof_module_compilations',
                    'mathematical_module_replays', 'imported_audit_compilations']),
                'only three Signature gates passed before the second-target failure')
        signature = 'P196Research13.BTwelfthResidueSignature'
        canonical = 'P196Research13.BTwelfthCanonicalResidue'
        require(pin['accepted_modules'] == [signature] and pin['failed_module'] == canonical and
                report['modules'][0]['module'] == signature and
                report['modules'][0]['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                report['modules'][1]['module'] == canonical and
                report['modules'][1]['status'] == 'STARTING', 'exact accepted and failed module distinction')
        selected = [row for row in self.p['accepted_research_modules'] if row['module'] == signature]
        require(len(selected) == 1 and selected[0]['artifact_label'] == 'accepted_twelfth_residue_signature' and
                self.p['accepted_research_artifacts']['accepted_twelfth_residue_signature'] == artifact,
                'restore Signature from the genuine original carrier only')
        accepted, state = selected[0], report['modules'][0]
        require(state['same_object'] is True and state['source_sha256'] == accepted['source_sha256'] and
                all(state[key] == accepted['object_sha256'] for key in [
                    'object_sha256_before_replay', 'object_sha256_after_replay', 'object_sha256_after_audit']),
                'one original accepted Signature object through its three successful gates')
        require(self.source_file(accepted['source_file']).read_bytes() == raw['BTwelfthResidueSignature.lean.txt'] and
                digest(raw['BTwelfthResidueSignature.lean.txt']) == accepted['source_sha256'],
                'byte-identical accepted Signature source')
        self.check_original_full_type_audit(accepted, original['modules'][0],
                                           raw['BTwelfthResidueSignature.ImportedAudit.lean.txt'])
        for index, phase in enumerate(['compile', 'replay', 'imported_audit']):
            step = report['steps'][index]
            log = raw['signature_' + phase + '.log']
            require(step['label'] == '00_' + signature + '_' + phase and step['exit'] == 0 and
                    step['status'] == 'PASSED' and not step['wall_timeout'] and
                    step['limits'] == self.p['resource_limits'] and digest(log) == step['log_sha256'],
                    'genuine successful Signature stage and exact raw log')
            command = step['command']
            if phase == 'replay':
                require(len(command) == 2 and Path(command[0]).name == 'lean4checker' and
                        command[1] == signature, 'original sole explicit Signature checker target')
            else:
                require(Path(command[0]).name == 'lean' and '-j1' in command and
                        '-DwarningAsError=true' in command, 'original strict Signature Lean command')
                require(('-o' in command) == (phase == 'compile'), 'distinct compile and imported audit stages')
                if phase == 'imported_audit':
                    require(self.parse_axioms_text(log.decode()) == state['axioms'] and
                            set(state['axioms']) == set(accepted['audited_endpoints']) and
                            all(set(xs) <= set(ALLOWED) for xs in state['axioms'].values()),
                            'actual full-type Signature audit with only standard axioms')
        failed = report['steps'][3]
        require(failed['label'] == pin['failed_phase'] and failed['status'] == 'FAILED' and
                failed['exit'] == 1 and not failed['wall_timeout'] and
                failed['limits'] == self.p['resource_limits'] and
                failed['log_sha256'] == digest(raw['failed_compile.log']) and
                'no goals to be solved' in raw['failed_compile.log'].decode() and
                'omega could not prove the goal' in raw['failed_compile.log'].decode(),
                'actual redundant-tactic and arithmetic failures remain failure evidence')
        require([r['module'] for r in original['modules']] == [signature] + MODULES and
                [r['module'] for r in self.p['modules']] == MODULES,
                'remove only the accepted first module from the fresh stage list')
        for key in ['dependencies', 'accepted_phase_modules', 'runtime', 'toolchain',
                    'resource_limits', 'allowed_axioms', 'original_job_provenance_only_dependencies',
                    'original_job_provenance_compatibility', 'prior_restoration_failure', 'proof_body_repairs']:
            require(self.p[key] == original[key], 'unchanged accepted/native historical binding: ' + key)
        require(self.p['prior_failed_native_execution'] == original['latest_failed_native_execution'],
                'earlier Bool API failure retained exactly')
        require(self.p['accepted_research_modules'][:-1] == original['accepted_research_modules'] and
                self.p['accepted_research_modules'][-1] == accepted and
                {k: v for k, v in self.p['accepted_research_artifacts'].items()
                 if k != 'accepted_twelfth_residue_signature'} == original['accepted_research_artifacts'],
                'all old accepted research tuples unchanged; only genuine Signature added')
        require([r['module'] for r in self.p['accepted_research_modules'] if 'full_type_audit' in r] == [signature],
                'strict opt-in full-type restoration only for this accepted Signature')
        fix = self.p['canonical_residue_repair']
        require(fix['module'] == canonical and fix['status'] == 'OBSERVED_COMPILER_ERROR_REPAIR_NATIVE_PENDING',
                'only the reviewed CanonicalResidue proof repair')
        for current, old in zip(self.p['modules'], original['modules'][1:]):
            if current['module'] != canonical:
                require(current == old, 'unchanged pending source and full audit: ' + current['module'])
                continue
            old_source = raw['BTwelfthCanonicalResidue.lean.txt']
            new_source = self.source_file(current['source_file']).read_bytes()
            require(len(old_source) == fix['original_source_bytes'] == old['source_bytes'] and
                    digest(old_source) == fix['original_source_sha256'] == old['source_sha256'] and
                    len(new_source) == fix['repaired_source_bytes'] == current['source_bytes'] and
                    digest(new_source) == fix['repaired_source_sha256'] == current['source_sha256'],
                    'exact observed original and reviewed arithmetic repair')
            restored = dict(current)
            restored.update(source_sha256=old['source_sha256'], source_bytes=old['source_bytes'])
            require(restored == old and current['audit_sha256'] == fix['unchanged_audit_sha256'],
                    'all imports, endpoints and complete typed audit unchanged')
            def headers(data):
                text = data.decode()
                return [text[m.start():text.index(':= by', m.start())]
                        for m in re.finditer(r'^theorem\s+', text, re.M)]
            require(headers(old_source) == headers(new_source) and len(headers(new_source)) == 5,
                    'all five complete public theorem statements unchanged')
            marker = b'theorem canonical_odd_zero_iff'
            require(old_source[old_source.index(marker):] == new_source[new_source.index(marker):],
                    'last three public proofs unchanged')
        self.report['latest_failed_native_execution'] = pin
        self.report['latest_failed_native_execution_preserved'] = True
        self.report['accepted_signature_native_stages_repeated'] = 0
        self.save()

    def check_prior_restoration_failure(self):
        pin = self.p['prior_restoration_failure']
        raw = {}
        for name, identity in pin['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original zero-native restoration failure input')
            raw[name] = data
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        require(report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']),
                'original failed workflow identity')
        require(report['status'] == pin['aggregate_status'] == 'FAILED' and
                report['phase'] == pin['failed_phase'] == 'accepted_research_identity' and
                report['error'] == pin['error'], 'preserve the exact original restoration error')
        require(report['native_processes_started'] == pin['new_native_processes'] == 0 and
                report['steps'] == report['modules'] == pin['accepted_modules'] == [],
                'original run accepted no new module and started no native process')
        require(report['pins_sha256'] == digest(raw['pins.json']) and
                report['runner_sha256'] == digest(raw['runner.py']), 'original executed controller identity')
        self.check_original_module_rows(original)
        for key in ['dependencies', 'accepted_research_modules',
                    'accepted_research_artifacts', 'accepted_phase_modules',
                    'runtime', 'toolchain', 'resource_limits', 'allowed_axioms', 'scope']:
            require(self.original_full_scope_pins[key] == original[key],
                    'unchanged mathematical/native scope after provenance-only repair: ' + key)
        self.report['prior_restoration_failure'] = pin
        self.report['prior_restoration_failure_preserved'] = True

    def check_original_module_rows(self, original):
        repairs = self.p['proof_body_repairs']
        require(set(repairs) == {'P196Research13.BTwelfthResidueSignature',
                                'P196Research13.BThirteenthCenterSearchSpec'},
                'only the two reviewed proof-local Bool API repairs')
        require(len(original['modules']) == len(self.original_full_scope_pins['modules']) == 13,
                'same thirteen original targets')
        for current, prior in zip(self.original_full_scope_pins['modules'], original['modules']):
            module = current['module']
            if module not in repairs:
                require(current == prior, 'unchanged other mathematical target: ' + module)
                continue
            fix = repairs[module]
            old_source = self.source_file(fix['original_source_file']).read_bytes()
            new_path = (self.p['latest_failed_native_execution']['files']['BTwelfthResidueSignature.lean.txt']['path']
                        if module == 'P196Research13.BTwelfthResidueSignature' else current['source_file'])
            new_source = self.source_file(new_path).read_bytes()
            require(len(old_source) == fix['original_source_bytes'] == prior['source_bytes'] and
                    digest(old_source) == fix['original_source_sha256'] == prior['source_sha256'],
                    'exact original failed or unrun mathematical source')
            require(len(new_source) == fix['repaired_source_bytes'] == current['source_bytes'] and
                    digest(new_source) == fix['repaired_source_sha256'] == current['source_sha256'],
                    'exact reviewed proof-local replacement source')
            require(old_source.decode().count(fix['before']) == 1 and
                    old_source.decode().replace(fix['before'], fix['after'], 1).encode() == new_source,
                    'only the exact reviewed proof fragment changes')
            restored = dict(current)
            restored.update(source_sha256=fix['original_source_sha256'],
                            source_bytes=fix['original_source_bytes'])
            require(restored == prior and current['audit_sha256'] == fix['audit_sha256'],
                    'unchanged imports, theorem inventory and full typed audit')
        require(repairs['P196Research13.BTwelfthResidueSignature']['status'] ==
                'OBSERVED_COMPILER_ERROR_REPAIR' and
                repairs['P196Research13.BThirteenthCenterSearchSpec']['status'] ==
                'PREVENTIVE_SAME_API_REPAIR_UNRUN',
                'observed failure and predictive unrun repair remain distinct')

    def check_prior_native_failure(self):
        pin = self.p['prior_failed_native_execution']
        raw = {}
        for name, identity in pin['files'].items():
            data = self.source_file(identity['path']).read_bytes()
            require(len(data) == identity['bytes'] and digest(data) == identity['sha256'],
                    'exact original one-process compiler failure input')
            raw[name] = data
        report, original = json.loads(raw['receipt.json']), json.loads(raw['pins.json'])
        require(report['workflow_commit'] == pin['source_commit'] and
                str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']),
                'genuine original failed native run/source/attempt')
        require(report['status'] == pin['aggregate_status'] == 'FAILED' and
                report['phase'] == pin['failed_phase'] and report['error'] == pin['error'],
                'preserve actual original compiler failure')
        require(report['pins_sha256'] == digest(raw['pins.json']) and
                report['runner_sha256'] == digest(raw['runner.py']), 'original executed controller')
        require(report['native_processes_started'] == pin['original_native_processes'] == 1 and
                len(report['steps']) == len(report['modules']) == 1 and pin['accepted_modules'] == [],
                'one actual failed compilation and no accepted new module')
        state, step = report['modules'][0], report['steps'][0]
        require(state['module'] == pin['failed_module'] ==
                'P196Research13.BTwelfthResidueSignature' and state['status'] == 'STARTING',
                'only the first target started before failure')
        require(step['label'] == pin['failed_phase'] and step['status'] == 'FAILED' and
                step['exit'] == 1 and not step['wall_timeout'] and
                step['limits'] == self.p['resource_limits'] and
                step['log_sha256'] == digest(raw['compile.log']), 'genuine failed command/log/limits')
        require(all(report[key] == 0 for key in ['proof_module_compilations',
                'mathematical_module_replays', 'imported_audit_compilations']),
                'no completed original module gate is repeated')
        command = step['command']
        require(Path(command[0]).name == 'lean' and '-j1' in command and
                '-DwarningAsError=true' in command and '-o' in command and
                command[-1].endswith('P196Research13/BTwelfthResidueSignature.lean'),
                'original strict compilation of the exact failed target')
        require("unknown constant 'Bool.and_eq_true.mpr'" in raw['compile.log'].decode(),
                'observed API error remains original failed evidence')
        self.check_original_module_rows(original)
        for key in ['dependencies', 'accepted_research_modules', 'accepted_research_artifacts',
                    'accepted_phase_modules', 'runtime', 'toolchain', 'resource_limits',
                    'allowed_axioms', 'scope', 'original_job_provenance_only_dependencies',
                    'original_job_provenance_compatibility', 'prior_restoration_failure']:
            require(self.original_full_scope_pins[key] == original[key], 'unchanged accepted input/native control: ' + key)
        self.report['prior_failed_native_execution'] = pin
        self.report['prior_failed_native_execution_preserved'] = True

    def restore_accepted_phase(self):
        require(self.p['accepted_phase_modules'] == [], 'no phase object restoration outside the exact closure')
        self.report.update(accepted_phase_objects=[], accepted_phase_native_stages_repeated=0)
        self.save()

    def check_closure(self, use_restored):
        dependencies = {row['module']: row for row in self.p['dependencies']}
        remaining, external, internal, research = list(MODULES), set(), set(), set()
        while remaining:
            module = remaining.pop()
            if module in self.sources:
                if module in internal:
                    continue
                internal.add(module)
                remaining.extend(imports(self.sources[module]))
            elif module in self.accepted_research_sources:
                if module in research:
                    continue
                research.add(module)
                remaining.extend(imports(self.accepted_research_sources[module]))
            elif module.startswith('P196.'):
                if module in external:
                    continue
                external.add(module)
                require(module in dependencies, 'complete accepted closure: ' + module)
                if use_restored:
                    require(module in self.restored_sources, 'accepted source restored')
                    require([name for name in imports(self.restored_sources[module])
                             if name.startswith('P196.')] == dependencies[module]['imports'],
                            'restored project imports equal accepted metadata: ' + module)
                    remaining.extend(imports(self.restored_sources[module]))
                else:
                    remaining.extend(dependencies[module]['imports'])
            else:
                require(module in ['Std', 'Lean', 'Init'] or
                        module.startswith(('Std.', 'Lean.', 'Init.')), 'no unknown proof dependency')
        require(internal == set(MODULES) and external == set(dependencies) and research == set(self.accepted_research_sources),
                'exact complete closure: twelve remaining,91 accepted P196,62 research,zero phase imports')
        self.report['exact_transitive_dependency_count'] = len(external) + len(research)



    @staticmethod
    def parse_axioms_text(text):
        return parse_axioms(text)

    def dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Frozen independent packet held for coordinated review and release')
        require(os.environ.get('GITHUB_REF') == self.p['workflow_ref'], 'exact coordinated existing ref')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'no automatic repeated workflow attempts')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        previous = [run for run in runs['workflow_runs'] if run['id'] != current]
        if previous:
            raise Hold('Prior execution exists; preserve and reuse any passed stages in an explicitly reviewed continuation')

    def artifact_path(self, label, pin):
        if self.identity_only:
            require(label in self.local, 'explicit local archive for identity-only mode')
            path = Path(self.local[label]).resolve()
            require(file_sha(path) == pin['zip_sha256'], 'local exact archive identity: ' + label)
            self.report['artifacts'][label] = {'mode': 'LOCAL_BYTE_IDENTITY_ONLY',
                'artifact_id': pin['artifact_id'], 'run_id': pin['run_id'],
                'zip_sha256': pin['zip_sha256'], 'bytes': path.stat().st_size}
            self.save()
            return path
        return self.download(label, pin)

    def run_native(self, label, command, cwd, env):
        limits = self.p['resource_limits']
        def set_limits():
            resource.setrlimit(resource.RLIMIT_AS, (limits['address_space_bytes'],) * 2)
            resource.setrlimit(resource.RLIMIT_CPU, (limits['cpu_seconds'],) * 2)
        step = {'label': label, 'command': command, 'status': 'STARTING', 'limits': limits,
            'requested_at_utc': utc_now(), 'cwd': str(Path(cwd).resolve()),
            'environment': {key: env[key] for key in ['LEAN_PATH', 'LEAN_SYSROOT',
                'LEAN_NUM_THREADS', 'KERNEL_REPLAY_JOBS', 'KERNEL_REPLAY_BATCH_SIZE']}}
        self.report['steps'].append(step)
        self.report.update(status='RUNNING', phase=label)
        self.save()
        log = self.output / 'logs' / (label + '.log')
        log.parent.mkdir(exist_ok=True)
        require(not log.exists(), 'never overwrite a native verification log')
        started = last_save = time.monotonic()
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        peak, timeout = 0, False
        with log.open('w') as output:
            process = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                stderr=subprocess.STDOUT, preexec_fn=set_limits)
            step.update(status='RUNNING', started_at_utc=utc_now(), pid=process.pid)
            self.report['native_processes_started'] += 1
            self.save()
            while process.poll() is None:
                try:
                    status = Path('/proc/' + str(process.pid) + '/status').read_text()
                    rss = re.search(r'^VmRSS:\s+(\d+)\s+kB$', status, re.M)
                    if rss:
                        peak = max(peak, int(rss[1]))
                except FileNotFoundError:
                    pass
                now = time.monotonic()
                if now - started > limits['wall_seconds']:
                    timeout = True
                    process.kill()
                    break
                if now - last_save >= 5:
                    step.update(elapsed_seconds=now - started, sampled_peak_rss_kib=peak)
                    self.save()
                    last_save = now
                time.sleep(0.25)
            code = process.wait()
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        step.update(status='PASSED' if code == 0 and not timeout else 'FAILED', exit=code,
            finished_at_utc=utc_now(), wall_timeout=timeout, seconds=time.monotonic() - started,
            sampled_peak_rss_kib=peak, log_sha256=file_sha(log),
            cpu_user_seconds=after.ru_utime-before.ru_utime,
            cpu_system_seconds=after.ru_stime-before.ru_stime)
        self.save()
        if code != 0 or timeout:
            print(log.read_text(), file=sys.stderr, flush=True)
        require(code == 0 and not timeout, label + ': actual native process did not pass')
        return log

    def verify_candidates(self):
        # New modules and all accepted imports share one complete directory tree.
        # There is no second partial P196/P196Research13 namespace in LEAN_PATH.
        self.new_root = self.object_root
        audits = self.work / 'imported_audits'
        audits.mkdir()
        saved = self.output / 'candidate_objects'
        saved.mkdir()
        env = os.environ.copy()
        env.pop('GITHUB_TOKEN', None)
        env.update(LEAN_PATH=str(self.object_root), LEAN_SYSROOT=str(self.sysroot),
                   LEAN_NUM_THREADS='1', KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1')
        env['PATH'] = str(self.sysroot / 'bin') + ':' + env['PATH']
        lean = str(self.sysroot / 'bin/lean')
        for index, row in enumerate(self.p['modules']):
            module = row['module']
            source = (self.new_root / Path(*module.split('.'))).with_suffix('.lean')
            source.parent.mkdir(parents=True, exist_ok=True)
            require(not source.exists(), 'no overwrite of any accepted source')
            source.write_text(self.sources[module])
            obj = source.with_suffix('.olean')
            require(not obj.exists(), 'one new object per target')
            state = {'module': module, 'source_sha256': row['source_sha256'],
                     'compile_mode': 'fresh_compile', 'status': 'STARTING'}
            self.report['modules'].append(state)
            self.save()
            label = str(index).zfill(2) + '_' + module
            self.run_native(label + '_compile', [lean, '-j1', '-DwarningAsError=true',
                '--root=' + str(self.new_root), '-o', str(obj), str(source)], self.new_root, env)
            self.report['proof_module_compilations'] += 1
            state['compile_status'] = 'FRESH_COMPILE_PASSED'
            require(obj.is_file() and not obj.is_symlink(), 'regular actual compiler output')
            require(file_sha(source) == row['source_sha256'], 'frozen source after compilation')
            object_hash = file_sha(obj)
            state['object_sha256_before_replay'] = object_hash
            saved_object = saved / obj.relative_to(self.new_root)
            saved_object.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(obj, saved_object)
            self.save()
            matches = [candidate for candidate in self.new_root.rglob('*.olean') if
                '.'.join(candidate.relative_to(self.new_root).with_suffix('').parts) == module or
                '.'.join(candidate.relative_to(self.new_root).with_suffix('').parts).startswith(module + '.')]
            require(matches == [obj], 'one explicit nonempty official checker target')
            command = [str(self.checker), module]
            require(len(command) == 2 and command[1] == module, 'exact sole-argument replay command')
            self.run_native(label + '_replay', command, self.new_root, env)
            require(file_sha(obj) == object_hash, 'same object after official replay')
            state['object_sha256_after_replay'] = object_hash
            self.report['mathematical_module_replays'] += 1
            audit = audits / (module.replace('.', '_') + 'ImportedAudit.lean')
            audit.write_bytes(self.source_file(row['audit_file']).read_bytes())
            log = self.run_native(label + '_imported_audit',
                [lean, '-j1', '-DwarningAsError=true', '--root=' + str(audits), str(audit)], audits, env)
            findings = parse_axioms(log.read_text())
            require(set(findings) == set(row['audited_endpoints']), 'all exact public endpoints audited')
            require(all(set(xs) <= set(ALLOWED) for xs in findings.values()), 'only standard axioms')
            self.report['imported_audit_compilations'] += 1
            require(file_sha(source) == row['source_sha256'] and file_sha(obj) == object_hash,
                    'same source/object through all three required stages')
            state.update(status='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED',
                         object_sha256_after_audit=object_hash, axioms=findings, same_object=True)
            self.save()
        require(self.report['proof_module_compilations'] == 12 and
                self.report['mathematical_module_replays'] == 12 and
                self.report['imported_audit_compilations'] == 12 and
                self.report['native_processes_started'] == 36, 'all36 remaining native stages completed')
        require(all(file_sha((self.object_root / Path(*r['module'].split('.'))).with_suffix('.olean')) ==
                r['object_sha256'] for r in self.p['accepted_research_modules'] + self.p['accepted_phase_modules']),
                'all62 accepted research objects unchanged')
        require(file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                'unchanged official compiler and checker')
        self.report.update(status='THIRTEENTH_PROFILES_RESIDUE_AND_CONTROL_GATES_PASSED', phase='complete',
            complete_certificate_verified=False, thirteenth_requested_interfaces_verified=True,
            finite_different_seed_control_verified=True, twelfth_exclusion_claimed=False,
            all_requested_module_gates_passed=True, canonical_whole_project_pass=False,
            dependency_replays=0, dependency_proof_compilations=0,
            dependent_actual196_history_verified=False, original_twelfth_profiles_reused=True, p196_proved_or_disproved=False)
        self.save()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--pins', required=True)
    parser.add_argument('--work', required=True)
    parser.add_argument('--output', required=True)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--validate-only', action='store_true')
    modes.add_argument('--identity-only', action='store_true')
    parser.add_argument('--local-inputs')
    args = parser.parse_args()
    gate = Gate(args)
    try:
        gate.preflight()
        if args.validate_only:
            gate.report.update(status='SOURCE_PREFLIGHT_ONLY_NO_NATIVE', phase='complete')
        else:
            if not args.identity_only:
                gate.dedup()
            gate.restore_p196()
            gate.restore_accepted_research()
            gate.restore_accepted_phase()
            gate.check_closure(use_restored=True)
            if args.identity_only:
                gate.report.update(status='LOCAL_BYTE_IDENTITY_ONLY_NO_NATIVE', phase='complete')
            else:
                gate.restore_runtime()
                gate.verify_candidates()
        gate.report['finished_at_utc'] = utc_now()
        gate.save()
        print(gate.report['status'])
        return 0
    except Hold as exc:
        gate.report.update(status='HELD_NO_NATIVE', error=str(exc), finished_at_utc=utc_now())
        gate.save()
        print(str(exc), file=sys.stderr)
        return 2
    except Exception as exc:
        gate.report.update(status='FAILED', error=type(exc).__name__ + ': ' + str(exc),
                          finished_at_utc=utc_now())
        gate.save()
        print(gate.report['error'], file=sys.stderr)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
