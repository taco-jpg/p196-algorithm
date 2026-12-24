#!/usr/bin/env python3
"""Verify one frozen split component; reuse every dependency without native work."""
from pathlib import Path
import argparse
import copy
import hashlib
import os
import re
import sys
import json
import types
import zipfile

from common import BASE, CONTROL, LOCAL, LOCAL_SHA, PREFIX, SPLIT
from common import checked, info, read_json, save, sha, verify_controls
from hosted_identity import validate_identity, verify_hosted_inputs

STAGES = ('compile', 'replay', 'audit')
TARGETS = tuple(PREFIX + name for name in (
    'SavedRup19720_19847CoreHints', 'SavedRup19720_19847Core',
    'SavedRup19720_19847OriginalTrace', 'SavedRup19720_19847GlobalBinding',
    'SavedRup19720_19847GlobalRange'))
COUNTS = (1086, 258, 896, 876, 6)
HELPER_SHA = '78e577c9d2e1a12b042a2e9e2c11c04e4ce6d611575a0194e1f45f4fbc53da20'
PRIOR_ZIP_SHA = '9f1edb90d320ad7a93759814202388703c84ed8c1e1985ced07a59e8935283d9'
PRIOR_ZIP_BYTES = 3713014
PRIOR_GROUP_OBJECT = 'ec7bbece892b21b358d4749ecb4fa2e500d5f77dc6ef86be3349a2de75c9e151'
PRIOR_GROUP_ACCEPTANCE = '1f5855ea0e3d5a1e8ad2ca81b6364b918b9c57bfdb1576e64f35fede27a6ef27'
FAILED_SOURCE_SHA = '996858cdd0eee9118a3e467d61f0a123c92624e5872c669586e4c8e790f4cca4'
FAILED_DEPENDENCY_SHA = 'f0849fe7b1cc50d7505056415a073332433c1b5bc9c06f75beda7735dc52d96d'
OLD_COMPLETE = PREFIX + 'SavedRup19720_19847CompleteInterface'


def checked_rows(plan):
    rows = plan['modules']
    assert tuple(r['module'] for r in rows) == TARGETS
    assert tuple(r['endpoint_count'] for r in rows) == COUNTS
    names = []
    for row in rows:
        assert row['module'] not in (LOCAL, OLD_COMPLETE)
        assert row['path'] == 'lean/' + row['module'].replace('.', '/') + '.lean'
        assert row['endpoint_count'] == len(row['endpoints']) == len(set(row['endpoints']))
        assert isinstance(row['expected_import_closure'], dict)
        names.extend(row['endpoints'])
    assert len(names) == len(set(names)) == 3122
    return rows


def source_path(row):
    return SPLIT / row['path']


def target_paths(row):
    short = row['module'].rsplit('.', 1)[1]
    source = source_path(row)
    return {'source': source, 'object': source.with_suffix('.olean'),
            'logs': SPLIT / 'logs' / short,
            'dependency': SPLIT / 'dependencies' / (short + '.json'),
            'audit': SPLIT / 'audits' / (short + '.lean')}


def audit_bytes(row):
    return ('import ' + row['module'] + '\n' + ''.join(
        '#check ' + name + '\n#print axioms ' + name + '\n'
        for name in row['endpoints'])).encode()


def load_gate():
    helper = CONTROL / 'controllers/grouped_controller_hosted.py.txt'
    raw = helper.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == HELPER_SHA
    gate = types.ModuleType('unchanged_reviewed_split_gate_helper')
    gate.__file__ = str(helper)
    exec(compile(raw, str(helper), 'exec'), gate.__dict__)
    gate.ROOT, gate.BASE, gate.OVERLAY = SPLIT, BASE, SPLIT / 'lean'
    assert gate.MEMORY == 3 * 1024**3 and gate.TIMEOUT == 1200
    return gate


def commands_for(gate, row):
    paths = target_paths(row)
    return {
        'compile': [str(gate.LEAN), '-j1', '-s65536', '-DwarningAsError=true',
                    '-o', str(paths['object']), str(paths['source'])],
        'replay': [str(gate.CHECKER), '--verbose', row['module']],
        'audit': [str(gate.LEAN), '-j1', '-s65536', '-DwarningAsError=true', str(paths['audit'])]}


def validate_acceptance(row, plan, execution_file, gate=None, candidate=None):
    """Validate existing or proposed acceptance without starting a native process."""
    rows = checked_rows(plan)
    index = TARGETS.index(row['module'])
    assert row == rows[index], 'Acceptance row differs from the frozen plan'
    gate = gate or load_gate()
    paths = target_paths(row)
    accepted = candidate if candidate is not None else read_json(paths['logs'] / 'ACCEPTED.json')
    assert accepted['schema'] == 'p196-root23-split-target-acceptance-v1'
    assert accepted['status'] == 'LEAN_KERNEL_CHECKED'
    assert accepted['module'] == row['module'] and accepted['kind'] == row['kind']
    assert accepted['source_sha256'] == row['source_sha256'] == sha(paths['source'])
    assert paths['source'].stat().st_size == row['source_bytes']
    assert accepted['saved_ids'] == row['saved_ids']
    assert accepted['endpoints'] == row['endpoints'] and accepted['endpoint_count'] == row['endpoint_count']
    assert accepted['plan_sha256'] == sha(CONTROL / 'plan.json')
    assert accepted['generation_sha256'] == sha(SPLIT / 'generation.json')
    assert accepted['dependency_manifest_sha256'] == sha(paths['dependency'])
    assert accepted['object_sha256'] == sha(paths['object'])
    assert accepted['object_bytes'] == paths['object'].stat().st_size
    permit = validate_identity(execution_file, row['module'])
    assert accepted['hosted_execution'] == permit
    assert set(accepted['stage_receipts']) == set(STAGES)
    assert paths['audit'].read_bytes() == audit_bytes(row)
    commands = commands_for(gate, row)
    for stage in STAGES:
        path = paths['logs'] / (stage + '.json')
        log = path.with_suffix('.log')
        assert sha(path) == accepted['stage_receipts'][stage]
        receipt = read_json(path)
        assert receipt['status'] == 'PASSED' and receipt['returncode'] == 0
        assert receipt['stage'] == stage and receipt['module'] == row['module']
        assert receipt['command'] == commands[stage] and receipt['cwd'] == str(gate.OVERLAY)
        assert receipt['source_sha256'] == row['source_sha256']
        assert receipt['object_sha256'] == accepted['object_sha256']
        assert receipt['observed_object_sha256_after'] == accepted['object_sha256']
        assert receipt['object_bytes'] == accepted['object_bytes']
        assert receipt['log_sha256'] == sha(log)
        assert receipt['generation_sha256'] == accepted['generation_sha256']
        assert receipt['dependency_manifest_sha256'] == accepted['dependency_manifest_sha256']
        assert receipt['lean_sha256'] == gate.LEAN_PIN and receipt['checker_sha256'] == gate.CHECKER_PIN
        assert receipt['hosted_execution'] == permit
        assert receipt['address_space_limit_bytes'] == 3 * 1024**3
        assert receipt['stack_limit_bytes'] == 64 * 1024**2 and receipt['timeout_seconds'] == 1200
        assert receipt['environment'] == {'LEAN_PATH': str(gate.OVERLAY), 'LEAN_NUM_THREADS': '1'}
        if stage == 'replay':
            assert row['module'] in log.read_text()
        if stage == 'audit':
            assert receipt['audit_source_sha256'] == sha(paths['audit'])
            assert receipt['endpoint_count'] == row['endpoint_count']
            parsed = gate.parse_axioms(log.read_text(), row['endpoints'])
            assert parsed == receipt['endpoint_axioms']
            assert accepted['allowed_axioms'] == sorted({a for xs in parsed.values() for a in xs})
    dependency = read_json(paths['dependency'])
    assert dependency['module'] == row['module'] and dependency['source_sha256'] == row['source_sha256']
    assert dependency['generation_sha256'] == accepted['generation_sha256']
    assert set(dependency['import_closure']) == set(row['expected_import_closure'])
    for module, expected in row['expected_import_closure'].items():
        binding = dependency['import_closure'][module]
        assert binding['source']['sha256'] == expected['source_sha256']
        if expected['origin'] == 'original_accepted_dependency':
            assert binding['object']['sha256'] == expected['object_sha256']
        else:
            assert expected['origin'] == 'earlier_split_target'
            assert module in TARGETS[:index], 'Dependency is not an earlier split target'
            previous_row = rows[TARGETS.index(module)]
            previous = validate_acceptance(previous_row, plan, execution_file, gate)
            previous_paths = target_paths(previous_row)
            assert binding['source'] == info(previous_paths['source'])
            assert binding['object'] == info(previous_paths['object'])
            assert binding['object']['sha256'] == previous['object_sha256']
            assert binding['acceptance'] == info(previous_paths['logs'] / 'ACCEPTED.json')
            assert binding['stages'] == gate.original_stages(
                previous_paths['logs'], previous_paths['source'], previous_paths['object'])
            assert binding['dependency_manifest'] == info(previous_paths['dependency'])
            assert binding['dependency_manifest']['sha256'] == previous['dependency_manifest_sha256']
    assert set(accepted['allowed_axioms']) <= gate.ALLOWED
    return accepted


def header_imports(source):
    imports = []
    for line in Path(source).read_text().splitlines():
        if not re.match(r'^import\s', line):
            continue
        match = re.fullmatch(r'import\s+([\w.]+)\s*', line)
        assert match, 'Unsupported import syntax: ' + str(source)
        imports.append(match.group(1))
    return imports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--module', choices=TARGETS, required=True)
    parser.add_argument('--execution-file', type=Path, required=True)
    parser.add_argument('--preflight', action='store_true')
    args = parser.parse_args()
    plan = verify_controls()
    rows = checked_rows(plan)
    row = next(r for r in rows if r['module'] == args.module)
    index = TARGETS.index(row['module'])
    earlier = {r['module']: r for r in rows[:index]}
    gate = load_gate()
    watches = {}

    def watch(pin):
        pin = {key: pin[key] for key in ('path', 'sha256', 'bytes')}
        path = checked(pin)
        key = str(path)
        if key in watches:
            assert watches[key] == pin, 'Conflicting frozen input: ' + key
        watches[key] = pin

    def watch_tree(value):
        if isinstance(value, dict):
            if {'path', 'sha256', 'bytes'} <= set(value):
                watch(value)
            else:
                for child in value.values():
                    watch_tree(child)
        elif isinstance(value, list):
            for child in value:
                watch_tree(child)

    for pin in verify_hosted_inputs():
        watch(pin)
    for path in (CONTROL / 'plan.json', CONTROL / 'controls_manifest.json',
                 CONTROL / 'common.py', Path(__file__), SPLIT / 'generation.json',
                 CONTROL / 'controllers/grouped_controller_hosted.py.txt',
                 SPLIT / 'accepted_prefix.json', SPLIT / 'upstream_reuse.json', args.execution_file):
        watch(info(path))
    for spec in rows:
        watch({'path': str(source_path(spec)), 'sha256': spec['source_sha256'], 'bytes': spec['source_bytes']})
        assert header_imports(source_path(spec)) == spec['imports']
    prior_zip = SPLIT / 'prior/original_actions_artifact_17799340135.zip'
    watch({'path': str(prior_zip), 'sha256': PRIOR_ZIP_SHA, 'bytes': PRIOR_ZIP_BYTES})
    failed_folder = SPLIT / 'prior/targets/SavedRup19720_19847CompleteInterface'
    report_path = failed_folder / 'dependency_manifest.json'
    report = read_json(report_path)
    assert sha(report_path) == FAILED_DEPENDENCY_SHA
    assert report['module'] == OLD_COMPLETE and report['source_sha256'] == FAILED_SOURCE_SHA
    assert report['lean_sha256'] == gate.LEAN_PIN and report['checker_sha256'] == gate.CHECKER_PIN
    failed_receipt = read_json(failed_folder / 'compile.json')
    assert failed_receipt['status'] == 'FAILED' and failed_receipt['returncode'] == 1
    assert failed_receipt['module'] == OLD_COMPLETE and failed_receipt['source_sha256'] == FAILED_SOURCE_SHA
    assert failed_receipt['dependency_manifest_sha256'] == FAILED_DEPENDENCY_SHA
    assert failed_receipt['log_sha256'] == sha(failed_folder / 'compile.log')
    with zipfile.ZipFile(prior_zip) as archive:
        for name in ('dependency_manifest.json', 'compile.json', 'compile.log'):
            path = failed_folder / name
            assert path.read_bytes() == archive.read('targets/SavedRup19720_19847CompleteInterface/' + name)
            watch(info(path))
    registry = report['import_closure']
    assert len(registry) == 51 and LOCAL in registry and not (set(TARGETS) & set(registry))
    for binding in registry.values():
        watch_tree(binding)
    local = registry[LOCAL]
    assert local['source']['sha256'] == LOCAL_SHA
    assert local['object']['sha256'] == PRIOR_GROUP_OBJECT
    assert local['acceptance']['sha256'] == PRIOR_GROUP_ACCEPTANCE
    prior_acceptance = read_json(checked(local['acceptance']))
    assert prior_acceptance['status'] == 'LEAN_KERNEL_CHECKED' and prior_acceptance['module'] == LOCAL
    assert prior_acceptance['source_sha256'] == LOCAL_SHA and prior_acceptance['object_sha256'] == PRIOR_GROUP_OBJECT
    assert prior_acceptance['endpoint_count'] == len(set(prior_acceptance['endpoints'])) == 336
    assert set(prior_acceptance['allowed_axioms']) <= gate.ALLOWED
    local_stages = gate.original_stages(Path(local['acceptance']['path']).parent,
                                       checked(local['source']), checked(local['object']))
    for stage, evidence in local_stages.items():
        assert prior_acceptance['stage_receipts'][stage] == evidence['receipt']['sha256']
        assert evidence == local['stages'][stage]
    old_audit_log = checked(local['stages']['audit']['log'])
    old_audit_receipt = read_json(checked(local['stages']['audit']['receipt']))
    assert gate.parse_axioms(old_audit_log.read_text(), prior_acceptance['endpoints']) == old_audit_receipt['endpoint_axioms']
    initial_permit = validate_identity(args.execution_file, row['module'])
    accepted_previous = {spec['module']: validate_acceptance(spec, plan, args.execution_file, gate)
                         for spec in rows[:index]}
    for previous in rows[:index]:
        pin = info(target_paths(previous)['dependency'])
        assert pin['sha256'] == accepted_previous[previous['module']]['dependency_manifest_sha256']
        watch(pin)
    computed, visiting = {}, set()

    def visit(module):
        if not module.startswith('P196.'):
            return
        assert module not in visiting, 'Cyclic import graph: ' + module
        if module in computed:
            return
        visiting.add(module)
        expected = row['expected_import_closure'].get(module)
        assert expected is not None, 'Unlisted import: ' + module
        if module in earlier:
            spec = earlier[module]
            assert expected['origin'] == 'earlier_split_target'
            assert expected['source_sha256'] == spec['source_sha256']
            path = source_path(spec)
            computed[module] = {'source_sha256': sha(path), 'object_sha256': accepted_previous[module]['object_sha256']}
        else:
            assert module in registry and module not in TARGETS
            binding = registry[module]
            assert expected['origin'] == 'original_accepted_dependency'
            assert expected['source_sha256'] == binding['source']['sha256']
            assert expected['object_sha256'] == binding['object']['sha256']
            path = checked(binding['source'])
            checked(binding['object'])
            computed[module] = {'source_sha256': expected['source_sha256'], 'object_sha256': expected['object_sha256']}
        for imported in header_imports(path):
            visit(imported)
        visiting.remove(module)

    for module in row['imports']:
        visit(module)
    assert set(computed) == set(row['expected_import_closure'])

    def provider(module, prefix, extra):
        assert module in registry and module in computed, 'Unregistered original import: ' + module
        binding = registry[module]
        for key, suffix in (('source', '.lean'), ('object', '.olean')):
            original = checked(binding[key])
            destination = (gate.OVERLAY / Path(module.replace('.', '/'))).with_suffix(suffix)
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists():
                assert sha(destination) == binding[key]['sha256']
            else:
                os.link(original, destination)
        result = copy.deepcopy(binding)
        result['module'] = module
        result['action'] = 'Reuse exact previously accepted input; zero dependency compilation or replay.'
        result['original_run_dependency_manifest'] = info(report_path)
        return result

    gate.accepted_import = provider
    paths = target_paths(row)
    if (paths['logs'] / 'ACCEPTED.json').is_file():
        accepted = validate_acceptance(row, plan, args.execution_file, gate)
        print(json.dumps({'status': 'REUSED_EXISTING_ACCEPTANCE', 'module': row['module'],
                          'object_sha256': accepted['object_sha256'], 'new_native_invocations': 0}), flush=True)
        return 0
    if not (paths['logs'] / 'compile.json').exists():
        assert not paths['object'].exists(), 'Unexpected target object; preserve it before another attempt'
    dependency = gate.prepare(row, {'modules': rows})
    assert set(dependency['import_closure']) == set(computed)
    for module, expected in computed.items():
        binding = dependency['import_closure'][module]
        assert binding['source']['sha256'] == expected['source_sha256']
        assert binding['object']['sha256'] == expected['object_sha256']
        if module in earlier:
            pin = info(target_paths(earlier[module])['dependency'])
            assert pin['sha256'] == accepted_previous[module]['dependency_manifest_sha256']
            binding['dependency_manifest'] = pin
        watch_tree(binding)
    paths['audit'].parent.mkdir(parents=True, exist_ok=True)
    if paths['audit'].exists():
        assert paths['audit'].read_bytes() == audit_bytes(row)
    else:
        paths['audit'].write_bytes(audit_bytes(row))
    watch(info(paths['audit']))
    dependency.update(split_plan=info(CONTROL / 'plan.json'),
        expected_import_closure=row['expected_import_closure'],
        original_run_dependency_manifest=info(report_path), prior_original_artifact=info(prior_zip),
        prerequisite_group_acceptance=local['acceptance'], target_order=list(TARGETS),
        frozen_metadata_and_evidence=[watches[p] for p in sorted(watches)])
    gate.save(paths['dependency'], dependency)
    gate.FROZEN_METADATA.update(generation=sha(SPLIT / 'generation.json'), dependency=sha(paths['dependency']))
    inherited_frozen = gate.assert_frozen

    def frozen(spec, dependency_path, expected_object=None):
        assert verify_controls() == plan, 'Frozen split plan changed'
        for pin in watches.values():
            checked(pin)
        assert validate_identity(args.execution_file, row['module']) == initial_permit
        inherited_frozen(spec, dependency_path, expected_object)

    gate.assert_frozen = frozen
    frozen(row, paths['dependency'])
    if args.preflight:
        print(json.dumps({'status': 'PREFLIGHT_PASSED_NO_NATIVE_CALLS', 'module': row['module'],
            'endpoint_count': row['endpoint_count'], 'dependency_count': len(computed),
            'prior_group_reused': True, 'new_native_invocations': 0}), flush=True)
        return 0
    env = os.environ.copy()
    env['PATH'] = str(gate.LEAN.parent) + os.pathsep + env['PATH']
    env['LEAN_PATH'], env['LEAN_NUM_THREADS'] = str(gate.OVERLAY), '1'
    commands = commands_for(gate, row)
    receipts, compiled = {}, None
    for stage in STAGES:
        permit = validate_identity(args.execution_file, row['module'])
        assert permit == initial_permit
        receipt = gate.execute(row, stage, commands[stage], paths['dependency'], env, permit,
            paths['audit'] if stage == 'audit' else None, expected_object=compiled)
        if compiled is None:
            compiled = receipt['object_sha256']
        assert receipt['status'] == 'PASSED' and receipt['returncode'] == 0
        assert receipt['source_sha256'] == row['source_sha256']
        assert receipt['object_sha256'] == receipt['observed_object_sha256_after'] == compiled
        assert receipt['hosted_execution'] == permit and receipt['command'] == commands[stage]
        assert receipt['dependency_manifest_sha256'] == sha(paths['dependency'])
        assert receipt['generation_sha256'] == sha(SPLIT / 'generation.json')
        assert receipt['stack_limit_bytes'] == 64 * 1024**2
        receipts[stage] = receipt
    frozen(row, paths['dependency'], compiled)
    accepted = {'schema': 'p196-root23-split-target-acceptance-v1', 'status': 'LEAN_KERNEL_CHECKED',
        'module': row['module'], 'kind': row['kind'], 'saved_ids': row['saved_ids'],
        'hosted_execution': initial_permit, 'execution_backend': 'github_actions_isolated',
        'source_sha256': row['source_sha256'], 'source_bytes': row['source_bytes'],
        'object_sha256': compiled, 'object_bytes': paths['object'].stat().st_size,
        'generation_sha256': sha(SPLIT / 'generation.json'), 'plan_sha256': sha(CONTROL / 'plan.json'),
        'dependency_manifest_sha256': sha(paths['dependency']),
        'endpoints': row['endpoints'], 'endpoint_count': row['endpoint_count'],
        'allowed_axioms': sorted({a for xs in receipts['audit']['endpoint_axioms'].values() for a in xs}),
        'stage_receipts': {stage: sha(paths['logs'] / (stage + '.json')) for stage in STAGES},
        'seconds': {stage: receipts[stage]['seconds'] for stage in STAGES},
        'canonical_source': info(paths['source']), 'prior_group_acceptance': local['acceptance'],
        'scope': 'One frozen owned split component. No global P196 conclusion.'}
    validate_acceptance(row, plan, args.execution_file, gate, candidate=accepted)
    frozen(row, paths['dependency'], compiled)
    gate.save(paths['logs'] / 'ACCEPTED.json', accepted)
    print(json.dumps({'status': 'LEAN_KERNEL_CHECKED', 'module': row['module'],
                      'endpoint_count': row['endpoint_count'], 'object_sha256': compiled}), flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
