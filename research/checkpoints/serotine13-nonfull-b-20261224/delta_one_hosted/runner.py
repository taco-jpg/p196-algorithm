#!/usr/bin/env python3
"""Verify the frozen six-row delta-one certificate in one isolated hosted job.

Preparation and identity-only modes execute no Lean compiler or checker.
The completed Defs and Weights native stages are reused with their original
receipts under the reviewed standard-axiom policy. The remaining 37 modules
are compiled, replayed from that exact object, and independently imported/audited.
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
from prior_candidates import PriorCandidates
from runtime_reuse import ArtifactRuntime, SafeRedirect, digest, file_sha, require, save_json


MODULES = ['DeltaOneTripleOverflow' + suffix for suffix in
           ['Defs', 'Weights', 'Fused', 'Data'] +
           ['Part' + str(i) for i in range(32)] + ['Cert', 'Actual']] + [
    'P196Research13.BDeltaOneActualClock']
NAMESPACE = 'Direct196Overflow.DeltaOneTripleOverflow'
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


def data_tree_codes(source):
    """Read only the fixed .empty/.node/reference syntax of the frozen data file."""
    definitions = dict(re.findall(r'^def\s+(\w+)\s*:\s*CodeTree\s*:=\s*(.+)$', source, re.M))
    require(len(definitions) == 289, '256 mini trees, 32 part trees, one final tree')
    memo, visiting = {}, set()

    def expand(name):
        require(name in definitions, 'known certificate tree reference: ' + name)
        if name in memo:
            return memo[name]
        require(name not in visiting, 'acyclic certificate tree definitions')
        visiting.add(name)
        raw = definitions[name]
        token_pattern = re.compile(r'\(|\)|\.node|\.empty|\d+|[A-Za-z_]\w*')
        require(not token_pattern.sub('', raw).strip(), 'fixed certificate tree syntax')
        tokens = token_pattern.findall(raw)

        def parse(index):
            require(index < len(tokens), 'complete tree expression')
            token = tokens[index]
            if token == '(':
                codes, end = parse(index + 1)
                require(end < len(tokens) and tokens[end] == ')', 'balanced tree expression')
                return codes, end + 1
            if token == '.empty':
                return [], index + 1
            if token == '.node':
                require(index + 2 < len(tokens) and tokens[index + 1].isdigit()
                        and tokens[index + 2] == '0', 'ordinary zero-rank tree node')
                left, end = parse(index + 3)
                right, end = parse(end)
                return left + [int(tokens[index + 1])] + right, end
            require(token in definitions, 'tree reference, not an executable expression')
            return expand(token), index + 1

        result, end = parse(0)
        require(end == len(tokens), 'no unparsed tree expression')
        visiting.remove(name)
        memo[name] = result
        return result

    result = expand('fset')
    require(len(memo) == len(definitions), 'all frozen tree definitions belong to final fset')
    return result


class Hold(RuntimeError):
    pass


class Gate(ArtifactRuntime, AcceptedObjects, PriorCandidates):
    parse_axioms_text = staticmethod(parse_axioms)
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
            'prior_native_replays_reused': 0, 'prior_imported_audits_reused': 0,
            'complete_certificate_verified': False, 'scope': self.p['scope']}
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
        require(self.p['schema'] == 'p196-r13-delta-one-111000-hosted-continuation-v3', 'expected packet schema')
        require([row['module'] for row in self.p['modules']] == MODULES and
                self.p['module_count'] == 39, 'all 39 modules in fixed dependency order')
        require(self.p['namespace'] == NAMESPACE, 'fixed public namespace')
        require(self.p['resource_limits'] == LIMITS, 'unchanged 8GiB/1200s single-process caps')
        require(self.p['toolchain'] == self.p['runtime']['toolchain'] ==
                'leanprover/lean4:v4.19.0', 'exact Lean toolchain')
        require(self.p['allowed_axioms'] == ['propext', 'Quot.sound'], 'fixed standard-axiom scope')
        require(not any(self.p['claims'].values()), 'no broader theorem or repeated dependency claim')
        require(self.p['scope']['clock'] == [1, 1, 1, 0, 0, 0] and
                self.p['scope']['centre'] == 0 and self.p['scope']['minimum_m'] == 4,
                'original six-row clock and explicit centre-zero scope')
        for relative, expected in self.p['prepared_files'].items():
            require(file_sha(self.source_file(relative)) == expected, 'frozen packet bytes: ' + relative)
        self.sources = {}
        earlier, endpoint_count = set(), 0
        for row in self.p['modules']:
            module = row['module']
            data = self.source_file(row['source_file']).read_bytes()
            require(len(data) == row['source_bytes'] and digest(data) == row['source_sha256'],
                    'frozen candidate source: ' + module)
            source = data.decode()
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b',
                                  source), 'no unchecked proof commands: ' + module)
            require(imports(source) == row['imports'], 'exact candidate imports: ' + module)
            require(all(name in earlier for name in row['imports'] if name in MODULES),
                    'new-module dependencies precede consumer: ' + module)
            expected_names = re.findall(r'^theorem\s+([^\s:(]+)', source, re.M)
            if module == 'DeltaOneTripleOverflowData':
                expected_names = ['fset']
            expected_namespace = module if module == MODULES[-1] else NAMESPACE
            require(row['namespace'] == expected_namespace, 'fixed namespace per public module')
            allowed = ['propext', 'Quot.sound'] + ([] if module in
                ['DeltaOneTripleOverflowDefs', 'DeltaOneTripleOverflowData'] else ['Classical.choice'])
            require(row['allowed_axioms'] == allowed, 'fixed separate axiom scope for each module')
            expected_names = [expected_namespace + '.' + name for name in expected_names]
            require(row['audited_endpoints'] == expected_names and expected_names,
                    'audit every exported theorem, or the data definition')
            audit = 'import ' + module + '\n' + ''.join('#print axioms ' + name + '\n'
                                                       for name in expected_names)
            require(self.source_file(row['audit_file']).read_text() == audit,
                    'separate import-only audit: ' + module)
            require(row['compile_mode'] == ('reuse_completed_gates' if module in MODULES[:2]
                                            else 'fresh_compile'), 'reuse only completed unchanged Defs/Weights gates')
            self.sources[module] = source
            earlier.add(module)
            endpoint_count += len(expected_names)
        require(endpoint_count == 73, 'exactly 73 public declaration audits')
        require(len(self.p['dependencies']) == self.p['dependency_count'] == 91 and
                len({row['module'] for row in self.p['dependencies']}) == 91,
                '91 nonduplicated exact dependency identities')
        evidence = Counter(row['evidence'] for row in self.p['dependencies'])
        require(evidence == {'A6 original ledger': 28,
                'Gate12 original accepted report; exact source/object key reused': 61,
                'Gate5 original fresh replay report and exact official ledger': 2},
                'only original A6/Gate12/Gate5 proof evidence is reused')
        self.check_closure(use_restored=False)
        self.check_graph_scope()
        self.check_prior_defs()
        shutil.copyfile(self.pins_path, self.output / 'pins.json')
        for relative in self.p['prepared_files']:
            destination = self.output / 'frozen_packet' / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source_file(relative), destination)
        self.report.update(candidate_module_count=39, audited_declaration_count=endpoint_count,
                           preparation_hold=self.p['preparation_hold'])
        self.save()

    def check_closure(self, use_restored):
        dependencies = {row['module']: row for row in self.p['dependencies']}
        remaining, external, internal = [MODULES[-1]], set(), set()
        while remaining:
            module = remaining.pop()
            if module in self.sources:
                if module in internal:
                    continue
                internal.add(module)
                remaining.extend(imports(self.sources[module]))
            elif module.startswith('P196.'):
                if module in external:
                    continue
                external.add(module)
                require(module in dependencies, 'complete pinned dependency closure: ' + module)
                if use_restored:
                    require(module in self.restored_sources, 'accepted source restored: ' + module)
                    remaining.extend(imports(self.restored_sources[module]))
                else:
                    remaining.extend(dependencies[module]['imports'])
            else:
                require(module in ['Std', 'Lean', 'Init'] or
                        module.startswith(('Std.', 'Lean.', 'Init.')), 'no unknown proof dependency')
        require(internal == set(MODULES) and external == set(dependencies),
                'exact complete closure, with no omitted or unrelated proof modules')
        self.report['exact_transitive_dependency_count'] = len(external)

    def check_graph_scope(self):
        scope = self.p['scope']
        graph = json.loads(self.source_file(scope['graph_file']).read_text())
        require(len(graph) == scope['state_count'] == 2069, 'complete original 2069-state graph')
        codes, counts = [], Counter()
        for ports, grammar in graph:
            require(len(ports) == 6 and [port[3] for port in ports] == scope['clock'],
                    'every state retains the same six overflow choices')
            counts[str(grammar)] += 1
            code = grammar
            for low, high, delay, overflow in reversed(ports):
                require(low in [0, 1] and high in [0, 1] and 0 <= delay <= 9,
                        'bounded original port coordinates')
                code = low + 2 * high + 4 * delay + 40 * code
            codes.append(code)
        require(dict(counts) == scope['grammar_counts'], 'all original grammar-state counts')
        tree_codes = data_tree_codes(self.sources['DeltaOneTripleOverflowData'])
        require(len(codes) == len(set(codes)) == len(tree_codes) == len(set(tree_codes)) == 2069
                and set(codes) == set(tree_codes), 'Lean fset contains exactly the complete frozen state set')
        self.report['scope_preflight'] = {'state_count': 2069, 'grammar_counts': dict(counts),
            'clock': scope['clock'], 'matching_data_tree': True,
            'mathematical_certificate_verified_by_python': False}

    def check_prior_defs(self):
        prior = self.p['original_defs']
        row = self.p['modules'][0]
        obj = self.source_file(prior['object_file'])
        receipt = json.loads(self.source_file(prior['compile_receipt_file']).read_text())
        log = self.source_file(prior['compile_log_file'])
        require(obj.stat().st_size == prior['object_bytes'] and
                file_sha(obj) == prior['object_sha256'], 'frozen existing Defs object')
        require(receipt['exit_code'] == 0 and receipt['source_sha256'] == row['source_sha256']
                and receipt['log_sha256'] == file_sha(log), 'unchanged original Defs compile evidence')
        require(log.read_bytes() == b'', 'original Defs compile emitted no warnings or errors')
        command = receipt['command']
        require(Path(command[0]).name == 'lean' and Path(command[-1]).name == MODULES[0] + '.lean'
                and '-o' in command and
                Path(command[command.index('-o') + 1]).name == MODULES[0] + '.olean',
                'original compiler command names this source and object')
        require(prior['receipt_did_not_record_object_hash'] is True,
                'do not invent a historical object hash in the original receipt')
        self.report['prior_defs_compile'] = {'source_sha256': row['source_sha256'],
            'object_sha256_frozen_now': prior['object_sha256'], 'original_receipt': receipt,
            'original_receipt_sha256': file_sha(self.source_file(prior['compile_receipt_file'])),
            'object_hash_recorded_at_original_compile': False,
            'original_compilation_repeated': False,
            'replay_and_imported_audit_still_required': True}

    def dedup(self):
        if self.p['preparation_hold']:
            raise Hold('Frozen candidate is held for root review and coordinated existing-ref handoff')
        require(os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'no automatic repeated workflow attempts')
        current = int(os.environ['GITHUB_RUN_ID'])
        runs = self.api('/actions/workflows/' + self.p['workflow_file'] + '/runs?per_page=100')
        previous = [run for run in runs['workflow_runs'] if run['id'] != current]
        if any(run['status'] != 'completed' or run['conclusion'] == 'success' for run in previous):
            raise Hold('An active or successful gate already exists; reuse or review its exact evidence')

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
        self.new_root = self.work / 'candidate_modules'
        self.new_root.mkdir()
        audits = self.work / 'imported_audits'
        audits.mkdir()
        saved = self.output / 'candidate_objects'
        saved.mkdir()
        env = os.environ.copy()
        env.pop('GITHUB_TOKEN', None)
        env.update(LEAN_PATH=str(self.new_root) + ':' + str(self.object_root),
                   LEAN_SYSROOT=str(self.sysroot), LEAN_NUM_THREADS='1',
                   KERNEL_REPLAY_JOBS='1', KERNEL_REPLAY_BATCH_SIZE='1')
        env['PATH'] = str(self.sysroot / 'bin') + ':' + env['PATH']
        lean = str(self.sysroot / 'bin/lean')
        for index, row in enumerate(self.p['modules']):
            module = row['module']
            source = (self.new_root / Path(*module.split('.'))).with_suffix('.lean')
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text(self.sources[module])
            obj = source.with_suffix('.olean')
            require(not obj.exists(), 'one candidate object per new module')
            state = {'module': module, 'source_sha256': row['source_sha256'],
                     'compile_mode': row['compile_mode'], 'status': 'STARTING'}
            self.report['modules'].append(state)
            self.save()
            label = str(index).zfill(2) + '_' + module
            if row['compile_mode'] == 'reuse_completed_gates':
                prior = self.completed_candidates[module]
                shutil.copyfile(self.prior_objects / (module + '.olean'), obj)
                object_hash = file_sha(obj)
                require(object_hash == prior['object_sha256'] and
                        file_sha(source) == row['source_sha256'], 'unchanged accepted candidate source/object')
                saved_object = saved / obj.relative_to(self.new_root)
                saved_object.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(obj, saved_object)
                state.update(status='PRIOR_COMPILE_REPLAY_IMPORTED_AUDIT_REUSED',
                    compile_status='ORIGINAL_SUCCESSFUL_COMPILE_REUSED',
                    restored_object_sha256=object_hash, axioms=prior['axioms'],
                    prior_native_stage_evidence=prior, new_native_stages=0)
                self.report['prior_compilations_reused'] += 1
                self.report['prior_native_replays_reused'] += 1
                self.report['prior_imported_audits_reused'] += 1
                self.save()
                continue
            self.run_native(label + '_compile', [lean, '-j1', '-DwarningAsError=true',
                '--root=' + str(self.new_root), '-o', str(obj), str(source)], self.new_root, env)
            self.report['proof_module_compilations'] += 1
            state['compile_status'] = 'FRESH_COMPILE_PASSED'
            require(obj.is_file() and not obj.is_symlink(), 'actual regular compiler output: ' + module)
            require(file_sha(source) == row['source_sha256'], 'same frozen source after compilation')
            object_hash = file_sha(obj)
            state['object_sha256_before_replay'] = object_hash
            saved_object = saved / obj.relative_to(self.new_root)
            saved_object.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(obj, saved_object)
            self.save()
            matches = [candidate for candidate in self.new_root.rglob('*.olean') if
                '.'.join(candidate.relative_to(self.new_root).with_suffix('').parts) == module or
                '.'.join(candidate.relative_to(self.new_root).with_suffix('').parts).startswith(module + '.')]
            require(matches == [obj], 'exactly one explicit nonempty official checker target')
            # The official CLI receives this exact module as its sole argument.
            command = [str(self.checker), module]
            require(len(command) == 2 and command[1] == module, 'one explicit replay target')
            self.run_native(label + '_replay', command, self.new_root, env)
            require(file_sha(obj) == object_hash, 'same object after official kernel replay')
            state['object_sha256_after_replay'] = object_hash
            self.report['mathematical_module_replays'] += 1
            audit = audits / (module.replace('.', '_') + 'ImportedAudit.lean')
            audit.write_bytes(self.source_file(row['audit_file']).read_bytes())
            log = self.run_native(label + '_imported_audit',
                [lean, '-j1', '-DwarningAsError=true', '--root=' + str(audits), str(audit)], audits, env)
            findings = parse_axioms(log.read_text())
            require(set(findings) == set(row['audited_endpoints']), 'all public declarations independently audited')
            require(all(set(names) <= set(row['allowed_axioms']) for names in findings.values()),
                    'only the fixed standard axioms in imported declarations')
            self.report['imported_audit_compilations'] += 1
            require(file_sha(source) == row['source_sha256'] and file_sha(obj) == object_hash,
                    'same frozen source and same object after all required gates')
            state.update(status='COMPILE_REPLAY_IMPORTED_AUDIT_PASSED',
                         object_sha256_after_audit=object_hash, axioms=findings, same_object=True)
            self.save()
        require(self.report['proof_module_compilations'] == 37 and
                self.report['prior_compilations_reused'] == 2 and
                self.report['mathematical_module_replays'] == 37 and
                self.report['imported_audit_compilations'] == 37 and
                self.report['prior_native_replays_reused'] == 2 and
                self.report['prior_imported_audits_reused'] == 2, 'all requested gates actually completed')
        require(file_sha(self.checker) == self.p['runtime']['checker_sha256'] and
                file_sha(self.sysroot / 'bin/lean') == self.p['runtime']['compiler_sha256'],
                'unchanged official compiler and checker')
        self.report.update(status='ACTUAL196_DELTA_ONE_SIXTH_PREDECESSOR_GATES_PASSED', phase='complete',
            complete_certificate_verified=True, canonical_whole_project_pass=False,
            dependency_replays=0, dependency_proof_compilations=0,
            actual196_consumer_verified=True, p196_proved_or_disproved=False)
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
            gate.check_closure(use_restored=True)
            gate.restore_prior_candidates()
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
