#!/usr/bin/env python3
"""Copy-only continuation intake; no Lean, checker, network, or ref writes.

The caller supplies externally checked GitHub provenance. This program checks
the bytes bound by that provenance; local status strings alone are insufficient.
"""
from pathlib import Path, PurePosixPath
import argparse, base64, copy, gzip, hashlib, importlib.util, json, math, re, stat, sys, zipfile

SOURCE_COMMIT = '833e1d3a3f10f6cb52065bc5ea9ddedc739331f1'
PINS_SHA = '9c307c90f3f7570f061b6c8caf1457aed0a4c71a9a120a06ca87799bdbbc1b9e'
CONTROLLER_SHA = 'fd81d910ea3572a2c408a3ffa12e1f1806f3dc1242e12449c3924a79e2f23516'
UTILITY_SHA = '3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
BRANCH = 'research/serotine5-rank-certificate'
WORKFLOW = '.github/workflows/research-serotine5-rank-certificate.yml'
PHASES = [('build', 'strict-build-0'), ('replay', 'official-same-object-replay-0'),
          ('endpoint_audit', 'audit-imported-endpoints-0')]

class IntakeError(ValueError):
    pass

def require(condition, message):
    if not condition: raise IntakeError(message)

def sha(raw): return hashlib.sha256(raw).hexdigest()
def gitblob(raw): return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
def identity(raw): return {'sha256': sha(raw), 'git_blob': gitblob(raw), 'bytes': len(raw)}
def json_bytes(value): return (json.dumps(value, indent=2) + '\n').encode()

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'Duplicate JSON key: ' + key)
        result[key] = value
    return result

def decode_json(raw): return json.loads(raw, object_pairs_hook=unique_object)

def relative(name):
    require(isinstance(name, str) and name, 'Invalid relative path')
    p = PurePosixPath(name)
    require(not p.is_absolute() and '..' not in p.parts and p.as_posix() == name,
            'Unsafe relative path: ' + name)
    return p

class Bundle:
    """Read extracted bytes against a trusted ZIP digest or Git blob map."""
    def __init__(self, root, origin, archive=None):
        self.root = Path(root).resolve(); self.origin = origin; self.kind = origin['kind']
        self.used = {}; self.snapshot_files = None; self.snapshot_objects = {}; self.latest_checkpoint = None
        if self.kind == 'artifact':
            require(archive is not None, 'Artifact input requires the original ZIP')
            require(sha(Path(archive).read_bytes()) == origin['artifact_sha256'], 'Artifact ZIP digest mismatch')
            self.archive = zipfile.ZipFile(archive); entries = self.archive.infolist()
            require(len(entries) == len({e.filename for e in entries}), 'Duplicate ZIP members')
            self.members = {e.filename: e for e in entries}
            self.archive_prefix = origin.get('archive_prefix', '')
            if self.archive_prefix:
                relative(self.archive_prefix.rstrip('/'))
                require(self.archive_prefix.endswith('/'), 'archive_prefix must end with /')
            for e in entries:
                relative(e.filename.rstrip('/'))
                require(stat.S_IFMT(e.external_attr >> 16) in (0, stat.S_IFREG, stat.S_IFDIR), 'Nonregular ZIP member')
        elif self.kind == 'checkpoint':
            require(re.fullmatch(r'[0-9a-f]{40}', origin['checkpoint_commit']) is not None, 'Invalid checkpoint commit')
            self.report_prefix = 'reports/research/Serotine5RankCertificate/' + origin['workflow_run'] + '_1/'
            require(origin['report_prefix'].rstrip('/') + '/' == self.report_prefix, 'Checkpoint prefix mismatch')
            require(isinstance(origin['files'], dict) and origin['files'], 'Missing trusted checkpoint blob map')
            for name, item in origin['files'].items():
                relative(name)
                require(re.fullmatch(r'[0-9a-f]{40}', item['git_blob']) is not None, 'Invalid Git blob pin')
                require(type(item['bytes']) is int and item['bytes'] >= 0, 'Invalid Git blob byte length')
            self.bind_snapshots()
        else: raise IntakeError('Expected artifact or checkpoint input')

    def exists(self, name):
        relative(name)
        return self.archive_prefix + name in self.members if self.kind == 'artifact' else name in self.origin['files']

    def read(self, name):
        path = self.root
        for part in relative(name).parts:
            path = path / part
            require(not path.is_symlink(), 'Symlink in extracted input: ' + name)
        require(path.is_file(), 'Missing extracted input: ' + name)
        raw = path.read_bytes()
        if self.kind == 'artifact':
            member = self.archive_prefix + name
            require(member in self.members and not self.members[member].is_dir(), 'Missing ZIP member: ' + name)
            require(self.archive.read(member) == raw, 'Extracted bytes differ from pinned ZIP: ' + name)
        else:
            require(name in self.origin['files'], 'Unpinned checkpoint input: ' + name)
            pin = self.origin['files'][name]
            require(gitblob(raw) == pin['git_blob'] and len(raw) == pin['bytes'], 'Checkpoint blob mismatch: ' + name)
            if self.snapshot_files is not None and not name.startswith('checkpoints/'):
                require(name in self.snapshot_files and identity(raw) == self.snapshot_files[name],
                        'Latest snapshot file pin mismatch: ' + name)
        self.used[name] = identity(raw)
        return raw

    def bind_snapshots(self):
        names = sorted(n for n in self.origin['files'] if re.fullmatch(r'checkpoints/[0-9]{6}\.json', n))
        require(names, 'No checkpoint manifests')
        require([int(PurePosixPath(n).stem) for n in names] == list(range(1, len(names) + 1)), 'Incomplete checkpoint sequence')
        pins = {}
        for name in names:
            record = decode_json(self.read(name))
            require(record['source_commit'] == SOURCE_COMMIT, 'Checkpoint source commit mismatch')
            for full, pin in record['files'].items():
                require(full.startswith(self.report_prefix), 'Checkpoint file escapes run prefix')
                rel = full[len(self.report_prefix):]; relative(rel)
                require(set(pin) == {'sha256', 'git_blob', 'bytes'}, 'Unexpected snapshot pin schema')
                pins[rel] = pin
            self.snapshot_objects.update(record['new_objects']); self.latest_checkpoint = record
        self.snapshot_files = pins

    def state(self, name): return ('state/' if self.kind == 'checkpoint' else '') + name

    def module_files(self, name, index):
        if self.kind == 'artifact':
            base = 'targets/' + str(index).zfill(3) + '_' + name.replace('.', '_')
            return base, lambda leaf: base + '/' + leaf
        base = 'modules/' + name.replace('.', '/')
        return base, lambda leaf: base + '/evidence/' + leaf + ('.txt' if leaf.endswith('.lean') else '')

def load_utility(path):
    require(sha(Path(path).read_bytes()) == UTILITY_SHA, 'Unchanged utility digest mismatch')
    spec = importlib.util.spec_from_file_location('receipt_axiom_parser_only', path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module

def validate_origin(origin):
    require(origin['schema'] == 'p196-ci-continuation-origin-v1', 'Origin schema mismatch')
    require(origin['repository'] == 'taco-jpg/p196-algorithm', 'Repository mismatch')
    require(origin['source_commit'] == SOURCE_COMMIT, 'Frozen source commit mismatch')
    require(origin['branch'] == BRANCH and origin['workflow_path'] == WORKFLOW, 'Workflow identity mismatch')
    require(type(origin['workflow_attempt']) is int and origin['workflow_attempt'] == 1, 'Unexpected run attempt')
    require(isinstance(origin['workflow_run'], str) and origin['workflow_run'].isdigit(), 'Invalid run ID')
    require(origin.get('synthetic_fixture_only') is not True, 'Synthetic provenance cannot authorize intake')
    require(origin['run_metadata_evidence'], 'Missing caller-verified GitHub run metadata reference')
    if origin['kind'] == 'artifact':
        require(str(origin['artifact_id']).isdigit(), 'Invalid artifact ID')
        require(re.fullmatch(r'[0-9a-f]{64}', origin['artifact_sha256']) is not None, 'Invalid artifact digest')

def validate_state(bundle, plan, pins_raw):
    require(bundle.read(bundle.state('source_pins.json')) == pins_raw, 'Run source pins differ from frozen pins')
    intake = decode_json(bundle.read(bundle.state('intake.json')))
    require(intake['status'] == 'passed' and intake['source_pins_sha256'] == PINS_SHA, 'Copy-only intake did not pass')
    require(intake['accepted_modules'] == plan['accepted_modules'] and intake['accepted_pairs'] == len(plan['accepted_modules'])
            and intake['pending_targets'] == plan['target_order'], 'Prior accepted-input binding mismatch')
    require(all(type(intake[k]) is int and intake[k] == 0 for k in ('compilers_invoked', 'checkers_invoked', 'graph_queries_invoked')),
            'Unexpected intake execution')
    master = decode_json(bundle.read(bundle.state('execution.json')))
    require(master.get('synthetic_fixture_only') is not True, 'Synthetic master cannot authorize intake')
    require(master['source_commit'] == SOURCE_COMMIT and master['source_pins_sha256'] == PINS_SHA, 'Master source identity mismatch')
    require(master['workflow_run'] == bundle.origin['workflow_run'] and master['workflow_attempt'] == 1, 'Master run identity mismatch')
    require(master['accepted_input_pairs'] == len(plan['accepted_modules']), 'Accepted-input count mismatch')
    require(all(master[k] is False for k in ('existing_pairs_compilation', 'existing_pairs_replay', 'graph_generation',
                'canonical_main_acceptance')) and master['p196_status'] == 'UNDECIDED', 'Unexpected gate scope')
    require(master['status'] in ('running', 'failed', 'passed', 'paused_at_module_boundary'), 'Unknown run status')
    completed = master['completed_targets']
    require(isinstance(completed, list) and completed == plan['target_order'][:len(completed)], 'Completed targets are not the frozen prefix')
    require(master['queued_targets'] == plan['target_order'][len(completed):], 'Queued target order mismatch')
    require(set(master['targets']) <= set(plan['targets']), 'Unexpected target identity')
    require({m for m, r in master['targets'].items() if r['status'] == 'passed'} == set(completed), 'Passed summaries disagree with prefix')
    if master['status'] == 'passed': require(completed == plan['target_order'], 'Run claims success with incomplete targets')
    ready_path = bundle.state('accepted_modules.json')
    if bundle.exists(ready_path):
        ready = decode_json(bundle.read(ready_path)); expected = copy.deepcopy(plan['accepted_modules'])
        for name in completed: expected[name] = dict(plan['targets'][name], object_sha256=master['targets'][name]['object_sha256'])
        require(ready == expected, 'Accepted-module state binding mismatch')
    else: require(not completed, 'Completed prefix lacks accepted-module state')
    runtime = None
    if bundle.kind == 'artifact':
        require(sha(bundle.read('controller.py')) == CONTROLLER_SHA, 'Copied controller mismatch')
        require(sha(bundle.read('gate_utility.py')) == UTILITY_SHA, 'Copied utility mismatch')
        if completed:
            runtime = decode_json(bundle.read('runtime.json'))
            require(runtime['status'] == 'passed', 'Runtime binding did not pass')
            for field in ('compiler_sha256', 'checker_sha256'): require(runtime[field] == plan['runtime'][field], 'Runtime binary pin mismatch')
    else: require(bundle.latest_checkpoint['completed_targets'] == completed, 'Checkpoint/master prefix mismatch')
    return master, runtime

def validate_target(bundle, plan, master, runtime, index, audit_axioms):
    name = plan['target_order'][index]; binding = plan['targets'][name]; summary = master['targets'][name]
    require(summary['status'] == 'passed', 'Target summary is not passed')
    expected_receipt = 'targets/' + str(index).zfill(3) + '_' + name.replace('.', '_') + '/execution.json'
    require(summary['receipt'] == expected_receipt, 'Receipt points to another module/index')
    for field in ('source_sha256', 'kind', 'new_mathematical_credit'):
        require(summary[field] == binding[field], 'Summary source/classification mismatch: ' + field)
    base, evidence_path = bundle.module_files(name, index); evidence = {}
    def evidence_read(leaf):
        raw = bundle.read(evidence_path(leaf)); evidence[leaf] = raw; return raw
    local_raw = evidence_read('execution.json')
    require(sha(local_raw) == summary['receipt_sha256'], 'Local execution receipt digest mismatch')
    local = decode_json(local_raw)
    require(local['status'] == 'passed' and local['completed_targets'] == [name], 'Local gate did not complete')
    require(local['source_commit'] == SOURCE_COMMIT and local['global_index'] == index and local['classification'] == binding['kind'],
            'Local receipt source/index/classification mismatch')
    require(set(local['targets']) == {name} and len(local['actions']) == 3, 'Unexpected local target/action set')
    target = local['targets'][name]
    require(decode_json(evidence_read('target-0.json')) == target, 'Target receipt copies disagree')
    require(target['status'] == 'passed' and target['stage'] == 'complete' and target['module'] == name,
            'Target record is incomplete or names another module')
    require(target['source_sha256'] == binding['source_sha256'] and target['endpoints'] == binding['endpoints'],
            'Target source/endpoint identity mismatch')
    require(target['completed_predecessors'] == [] and target['predecessor_objects'] == {}, 'Not the frozen singleton invocation')
    require(all(target.get(k) is True for k in ('source_unchanged', 'object_unchanged',
                'strict_object_and_replayed_object_identical', 'object_unchanged_after_replay')),
            'Missing same-object/source completion guarantees')
    if bundle.kind == 'artifact':
        source = bundle.read('payload/' + binding['source']); obj = bundle.read('payload/' + binding['object'])
    else:
        source = bundle.read(base + '/source.lean.txt'); encoded = bundle.read(base + '/object.olean.gz.b64')
        obj = gzip.decompress(base64.b64decode(b''.join(encoded.split()), validate=True))
        pin = bundle.snapshot_objects.get(name, {})
        require(pin.get('fully_accepted') is True and pin.get('sha256') == sha(obj) and pin.get('bytes') == len(obj)
                and pin.get('transport_sha256') == sha(encoded), 'Checkpoint object lacks complete acceptance metadata')
    require(sha(source) == binding['source_sha256'] and gitblob(source) == binding['source_git_blob'], 'Frozen source bytes mismatch')
    require(len(obj) > 0 and sha(obj) == summary['object_sha256'] == target['object_sha256']
            and len(obj) == summary['object_bytes'], 'Object identity mismatch')
    source_path = PurePosixPath(target['source']); source_rel = relative(binding['source'])
    require(source_path.is_absolute() and '..' not in source_path.parts and source_path.parts[-len(source_rel.parts):] == source_rel.parts,
            'Original source path mismatch')
    original_payload = source_path.parents[len(source_rel.parts) - 1]
    original_node = original_payload.parent / PurePosixPath(expected_receipt).parent
    require(target['object'] == str(original_payload / binding['object']), 'Original object path mismatch')
    audit_raw = evidence_read('AuditTarget0.lean')
    expected_audit = ('import ' + name + '\n' + ''.join('#print axioms ' + e + '\n' for e in binding['endpoints'])).encode()
    require(audit_raw == expected_audit and sha(audit_raw) == target['audit_source_sha256'], 'Imported audit source mismatch')
    compiler = target['build']['command'][0]; checker = target['replay']['command'][0]
    require(PurePosixPath(compiler).is_absolute() and compiler.endswith('/bin/lean'), 'Unexpected compiler path')
    require(PurePosixPath(checker).is_absolute() and checker.endswith('/lean/.lake/lean4checker/.lake/build/bin/lean4checker'),
            'Unexpected official checker path')
    if runtime is not None: require(compiler == runtime['compiler'] and checker == runtime['checker'], 'Commands differ from bound runtime')
    commands = [[compiler, '-j1', '-DwarningAsError=true', '-o', target['object'], target['source']],
                [checker, name], [compiler, '-j1', '-DwarningAsError=true', str(original_node / 'AuditTarget0.lean')]]
    parsed = []
    for action_index, (field, phase) in enumerate(PHASES):
        action = target[field]
        require(action == local['actions'][action_index] == decode_json(evidence_read(phase + '.json')),
                'Action receipt copies/order disagree: ' + phase)
        require(action['name'] == phase and action['command'] == commands[action_index], 'Wrong proof command: ' + phase)
        require(action['status'] == 'passed' and type(action['exit_code']) is int and action['exit_code'] == 0
                and action['wall_timeout'] is False, 'Unsuccessful proof action: ' + phase)
        require(action['cpu_limit_seconds'] == 1200 and action['wall_limit_seconds'] == 1210
                and action['address_space_limit_bytes'] == 8 * 1024**3 and action['LEAN_NUM_THREADS'] == '1',
                'Proof resource contract mismatch: ' + phase)
        require(isinstance(action['cpu_affinity'], list) and len(action['cpu_affinity']) == 1
                and type(action['cpu_affinity'][0]) is int and action['cpu_affinity'][0] >= 0, 'Invalid single-CPU receipt: ' + phase)
        require(action['cwd'] == str(original_payload / 'sources') and action['LEAN_PATH'] == str(original_payload / 'lib'),
                'Proof import-root mismatch: ' + phase)
        require(action['log'] == str(original_node / (phase + '.log')), 'Action log path mismatch: ' + phase)
        for key in ('seconds', 'cpu_user_seconds', 'cpu_system_seconds'):
            require(type(action[key]) in (int, float) and math.isfinite(action[key]) and action[key] >= 0,
                    'Invalid resource observation: ' + phase)
        log = evidence_read(phase + '.log')
        require(sha(log) == action['log_sha256'], 'Action log digest mismatch: ' + phase)
        if field != 'replay': parsed.append(audit_axioms(log.decode(), binding['endpoints']))
    require(parsed[0] == parsed[1] == target['build_axioms'] == target['axioms'], 'Endpoint audit copies disagree')
    return {'name': name, 'binding': binding, 'object': obj, 'source': source,
            'evidence': evidence, 'axioms': parsed[0], 'summary': summary}

def propose(bundle, plan, pins_raw, origin_raw, utility, out):
    master, runtime = validate_state(bundle, plan, pins_raw)
    out = Path(out); require(not out.exists(), 'Never overwrite a previous continuation intake'); out.mkdir(parents=True)
    proposal = copy.deepcopy(plan); additions = {}; accepted = []; obstruction = None
    evidence_prefix = plan['control_path'] + '/inputs/continuation-evidence/' + bundle.origin['workflow_run']
    def store(relative_name, raw):
        relative(relative_name)
        require(relative_name not in plan['input_files'], 'New evidence collides with frozen input')
        path = out / 'packet_overlay' / relative_name; path.parent.mkdir(parents=True, exist_ok=True)
        require(not path.exists(), 'Duplicate continuation output'); path.write_bytes(raw)
        proposal['input_files'][relative_name] = identity(raw)
        return relative_name
    store(evidence_prefix + '/origin.json', origin_raw)
    for leaf in ('execution.json', 'intake.json', 'accepted_modules.json'):
        name = bundle.state(leaf)
        if bundle.exists(name): store(evidence_prefix + '/state/' + leaf, bundle.read(name))
    if runtime is not None: store(evidence_prefix + '/state/runtime.json', bundle.read('runtime.json'))
    for index, name in enumerate(master['completed_targets']):
        try:
            result = validate_target(bundle, plan, master, runtime, index, utility.audit_axioms)
            require(all(dep in proposal['accepted_modules'] for dep in result['binding']['imports'] if dep.startswith('P196.')),
                    'Imported dependency is not in the accepted continuation closure')
        except (IntakeError, AssertionError, KeyError, TypeError, ValueError, OSError) as error:
            obstruction = {'module': name, 'index': index, 'reason': str(error), 'reported_status': 'passed',
                           'intake_status': 'REJECTED_NO_SUCCESS_INFERRED'}
            break
        raw = result['object']; encoded = base64.b64encode(gzip.compress(raw, mtime=0)) + b'\n'
        transport = store(plan['control_path'] + '/inputs/objects/' + name + '.olean.gz.b64', encoded)
        module_evidence = evidence_prefix + '/modules/' + name.replace('.', '/')
        for leaf, data in result['evidence'].items():
            store(module_evidence + '/' + leaf + ('.txt' if leaf.endswith('.lean') else ''), data)
        store(module_evidence + '/source.lean.txt', result['source'])
        binding = copy.deepcopy(result['binding']); binding.pop('new_compilation', None)
        binding.update(object_sha256=sha(raw), object_bytes=len(raw), object_encoding='gzip-base64',
            object_transport=transport, object_transport_sha256=sha(encoded), object_transport_git_blob=gitblob(encoded),
            accepted_prior_to_this_gate=True, compilation_this_gate=False, replay_this_gate=False,
            provenance={'kind': 'passed exact first-run receipt reused without proof execution',
                'source_commit': SOURCE_COMMIT, 'workflow_run': bundle.origin['workflow_run'], 'workflow_attempt': 1,
                'source_pins_sha256': PINS_SHA, 'origin_evidence': evidence_prefix + '/origin.json',
                'original_receipt': result['summary']['receipt'], 'original_receipt_sha256': result['summary']['receipt_sha256'],
                'preserved_receipt': module_evidence + '/execution.json', 'axioms': result['axioms']})
        proposal['accepted_modules'][name] = binding; additions[name] = binding; accepted.append(name)
    remaining = plan['target_order'][len(accepted):]
    proposal['targets'] = {name: plan['targets'][name] for name in remaining}; proposal['target_order'] = remaining
    proposal['scope']['accepted_inputs'] = len(proposal['accepted_modules']); proposal['scope']['pending_new_targets'] = len(remaining)
    proposal['status'] = 'DRAFT_CONTINUATION_REVIEW_REQUIRED'
    proposal['continuation_intake'] = {'frozen_source_commit': SOURCE_COMMIT, 'frozen_source_pins_sha256': PINS_SHA,
        'origin_sha256': sha(origin_raw), 'accepted_new_pairs': len(accepted), 'obstruction': obstruction,
        'controls_and_base_commit_require_root_freeze': True}
    report = {'schema': 'p196-copy-only-continuation-intake-v1',
        'status': 'BLOCKED_MISMATCH_AFTER_VERIFIED_PREFIX' if obstruction else 'VERIFIED_RECEIPT_REUSE_PROPOSAL',
        'source_commit': SOURCE_COMMIT, 'source_pins_sha256': PINS_SHA, 'origin': bundle.origin,
        'original_run_status': master['status'], 'accepted_from_this_run': accepted, 'accepted_transport_additions': additions,
        'remaining_target_order': remaining, 'obstruction': obstruction,
        'reported_passed_not_intaken': master['completed_targets'][len(accepted):],
        'remaining_observed_summaries': {name: master['targets'].get(name, {'status': 'queued'}) for name in remaining},
        'read_input_identities': bundle.used, 'compiler_invocations': 0, 'checker_invocations': 0, 'reference_updates': 0,
        'graph_queries': 0, 'canonical_main_acceptance': False, 'p196_status': 'UNDECIDED', 'ready_to_launch': False,
        'scope': 'Copy-only reuse of complete source-bound receipts. Root binds the continuation publication; rejected or partial objects receive no acceptance.'}
    (out / 'continuation.proposed.json').write_bytes(json_bytes(proposal))
    (out / 'intake_receipt.json').write_bytes(json_bytes(report))
    return report

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-pins', required=True)
    parser.add_argument('--root', required=True, help='Extracted artifact root or run-specific checkpoint report directory')
    parser.add_argument('--provenance', required=True, help='Caller-verified GitHub run/artifact or checkpoint binding')
    parser.add_argument('--provenance-sha256', required=True, help='External pin of the supplied provenance JSON')
    parser.add_argument('--archive', help='Original GitHub artifact ZIP; required in artifact mode')
    parser.add_argument('--utility', default=str(Path(__file__).resolve().parents[1] / 'packet/research/ci/serotine5_rank_certificate/gate_utility.py'))
    parser.add_argument('--out', required=True)
    args = parser.parse_args(); require(__debug__, 'Python optimization is forbidden')
    pins_raw = Path(args.source_pins).read_bytes(); require(sha(pins_raw) == PINS_SHA, 'Only the exact first frozen pins are supported')
    plan = decode_json(pins_raw); origin_raw = Path(args.provenance).read_bytes()
    require(sha(origin_raw) == args.provenance_sha256, 'External provenance pin mismatch')
    origin = decode_json(origin_raw); validate_origin(origin)
    bundle = Bundle(args.root, origin, args.archive)
    report = propose(bundle, plan, pins_raw, origin_raw, load_utility(args.utility), args.out)
    print(json.dumps({'status': report['status'], 'accepted_new_pairs': len(report['accepted_from_this_run']),
        'remaining_targets': len(report['remaining_target_order']), 'out': str(Path(args.out).resolve()),
        'compiler_invocations': 0, 'checker_invocations': 0}))
    return 2 if report['obstruction'] else 0

if __name__ == '__main__':
    try: sys.exit(main())
    except (IntakeError, AssertionError, KeyError, TypeError, ValueError, OSError, zipfile.BadZipFile) as error:
        print(json.dumps({'status': 'REJECTED_NO_CONTINUATION_PROPOSED', 'error': str(error),
                          'compiler_invocations': 0, 'checker_invocations': 0}), file=sys.stderr)
        sys.exit(2)
