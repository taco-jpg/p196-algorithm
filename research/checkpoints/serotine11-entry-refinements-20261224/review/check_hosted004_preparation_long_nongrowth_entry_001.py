#!/usr/bin/env python3
"""Read-only control/provider review. Does not execute reviewed programs."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import re
import sys

CP = Path('/workspace/scratch/5c34843965bc/p196-r11/research/checkpoints/serotine11-first-hit')
P = CP / 'verification/hosted_gate_004_lean_environment'
B = CP / 'verification/hosted003-run51658663634/artifact'
V = CP / 'verification'
REJECTED = P / 'rejected-proposal-001'
checks = []
errors = []

def check(label, result):
    checks.append(label)
    if not result:
        errors.append(label)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def record(path):
    return {'path': str(path), 'bytes': path.stat().st_size, 'sha256': sha(path)}

def readj(path):
    return json.loads(path.read_text())

pins = {
    'hosted_short_bundle_004.py': '9cce9ecdc12bacb49c46d03ad62735055eed0e32b84af44abd6e6a6446c9915e',
    'hosted-config.json.txt': '343a6c9b4403285a438570cd32385751a4a376b71aa7b07a6e8584b45feb5c78',
    'research-serotine11-short-bundle-004.yml.txt': '37506b53fb68b9023e51278936320f28bab30e016b8e61b79ca357313185e752',
}
baseline_pins = {
    'hosted_short_bundle_003.py': 'ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59',
    'hosted-config.json': 'dde14170c475930fee64436f0f03fc2c3f6f26b578dd7a8788bddc259c4752d0',
    'original/short-bundle-003-manifest.json.txt': 'bd6c9d1b801aafe9a60ffce2f98d5a8100f0d276d37e9c4343d902ea23b530a0',
    'workflow-controls/research-serotine11-short-bundle-003.yml.txt': '4cc490a05dba81fc46714e3412e3bf822234d6e61cc0d53b0287e44669aece55',
}
for name, wanted in pins.items():
    check('corrected pin ' + name, sha(P / name) == wanted)
for name, wanted in baseline_pins.items():
    check('successful003 pin ' + name, sha(B / name) == wanted)

new_boot = (P / 'hosted_short_bundle_004.py').read_text()
old_boot = (B / 'hosted_short_bundle_003.py').read_text()
rejected_boot = (REJECTED / 'hosted_short_bundle_004.py').read_text()
old_guard = 'result["native_process_count"] != 11'
new_guard = 'result["native_process_count"] != 7'
check('rejected bootstrap retains exact old pin', sha(REJECTED / 'hosted_short_bundle_004.py') == '99bb93b968a7250c6531e516874f1fe6275b8d07b5677cba4f21f2ae3877ef42')
check('repair is exactly one guard replacement', rejected_boot.count(old_guard) == 1 and rejected_boot.replace(old_guard, new_guard) == new_boot)
expected_boot = old_boot
for before, after, count in [
    ('len(plan["targets"]) != 5 or len(plan["endpoint_inventory"]) != 28', 'len(plan["targets"]) != 3 or len(plan["endpoint_inventory"]) != 15', 1),
    ('Five-target endpoint scope changed', 'Three-target endpoint scope changed', 1),
    ('p196-hosted-short-bundle-003', 'p196-hosted-short-bundle-004', 1),
    ('"targets": 5, "endpoints": 28', '"targets": 3, "endpoints": 15', 1),
    (old_guard, new_guard, 1),
    ('PASSED_FIVE_TARGETS_AND_EXACT_IMPORTED_AUDIT', 'PASSED_THREE_TARGETS_AND_EXACT_IMPORTED_AUDIT', 2),
]:
    check('baseline replacement occurrence: ' + before, expected_boot.count(before) == count)
    expected_boot = expected_boot.replace(before, after)
check('complete bootstrap delta is restricted to approved changes', expected_boot == new_boot)
check('unchanged aggregate limit', new_guard + ' or result["aggregate_native_wall_seconds"] > 60.0' in new_boot)
expected_diff = ''.join(difflib.unified_diff(old_boot.splitlines(True), new_boot.splitlines(True), fromfile='successful003', tofile='hosted004-corrected'))
check('published bootstrap diff is exact', (P / 'bootstrap-diff-from003.txt').read_text() == expected_diff)
for path in [P / 'hosted_short_bundle_004.py', P / 'prepare_hosted004.py', V / 'run_short_bundle_004.py']:
    ast.parse(path.read_text(), filename=str(path))
    check('Python AST parses ' + path.name, True)
old_nodes = {n.name: ast.dump(n, include_attributes=False) for n in ast.parse(old_boot).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
new_nodes = {n.name: ast.dump(n, include_attributes=False) for n in ast.parse(new_boot).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
for name in ['now', 'digest', 'check', 'save', 'relative', 'transfer', 'copy_exact', 'NoRedirect', 'Inputs', 'restore_runtime', 'export_attempt']:
    check('unchanged security/materialization/export function ' + name, old_nodes[name] == new_nodes[name])

config = readj(P / 'hosted-config.json.txt')
base_config = readj(B / 'hosted-config.json')
rejected_config = readj(REJECTED / 'hosted-config.json.txt')
rejected_config['hosted_runner_sha256'] = pins['hosted_short_bundle_004.py']
check('config repair changes only wrapper pin', config == rejected_config)
plan = readj(V / 'short-bundle-004-manifest.json')
base_plan = readj(B / 'original/short-bundle-003-manifest.json.txt')
base_dep = {x['module']: x for x in base_plan['dependencies']}
selected = {x['module']: x for x in plan['dependencies']}
check('exact three targets and fifteen endpoints', len(plan['targets']) == 3 and len(plan['endpoint_inventory']) == 15)
check('153 dependency mappings exactly cover sealed plan', len(selected) == 153 and set(selected) == set(config['dependencies']))
for module, provider in config['dependencies'].items():
    check('provider unchanged from successful003 ' + module, provider == base_config['dependencies'].get(module))
check('dependency rows remain exact successful003 subset', all(row == base_dep.get(name) for name, row in selected.items()))
check('target mapping exact', set(config['targets']) == {x['module'] for x in plan['targets']})
check('runtime descriptor exact successful003', config['runtime'] == base_config['runtime'])
used_archives = {config['runtime']['archive']}
for provider in config['dependencies'].values():
    for part in ('source', 'object'):
        value = provider[part]
        check('bounded provider kind ' + value.get('member', value.get('path', '')), value['kind'] in ('archive_member', 'repository_file', 'carrier_file'))
        if value['kind'] == 'archive_member':
            used_archives.add(value['archive'])
            member = Path(value['member'])
            check('archive member relative and non-traversing ' + value['member'], not member.is_absolute() and '..' not in member.parts)
check('five archives exactly cover referenced providers/runtime', used_archives == set(config['archives']) and len(used_archives) == 5)
for name, desc in config['archives'].items():
    check('archive descriptor unchanged ' + name, desc == base_config['archives'].get(name))
    check('archive immutable hash pin ' + name, bool(re.fullmatch(r'[0-9a-f]{64}', desc['sha256'])))

native_pins = {
    'manifest': ('short-bundle-004-manifest.json', '8e545d68fc9985fd2cbc0c74d91d524e88b6976d14ddd088274543445fa1770b'),
    'runner': ('run_short_bundle_004.py', 'a3ffe9b925a214b399b86873ebba006893fe6a0ff56c2640be424e08474742be'),
    'seal': ('short-bundle-004-seal.json', '92c2dccb87cdb5529896d79c41b99ac74953711e82cc8c0c653a96f7c8d6f19a'),
    'audit': ('short-bundle-004-imported-audit.lean.txt', 'dc8116e6da3f969daef59769a9300a4505a2d0eb1e7c58e6653206435344ce76'),
}
remote_prefix = 'research/checkpoints/serotine11-entry-refinements-20261224/verification/'
for key, (filename, wanted) in native_pins.items():
    desc = config['frozen_bundle'][key]
    carrier = filename + '.txt' if filename.endswith('.json') else filename
    check('native control binding ' + key, sha(V / filename) == wanted == desc['sha256'] and desc['installed_name'] == filename and desc['path'] == remote_prefix + carrier)
for target in plan['targets']:
    leaf = target['module'].replace('.', '/') + '.lean.txt'
    source = V / 'short-bundle-004-sources' / leaf
    provider = config['targets'][target['module']]
    check('target carrier binding ' + target['module'], provider == {'kind': 'carrier_file', 'path': remote_prefix + 'short-bundle-004-sources/' + leaf} and sha(source) == target['source_sha256'] and source.stat().st_size == target['source_bytes'])
    check('target status remains unverified ' + target['module'], target['verification_status'] == 'NOT_COMPILED_NOT_REPLAYED_NOT_AUDITED')
needed_records = {row['acceptance_record_sha256'] for row in selected.values()}
check('exact five selected acceptance records', len(needed_records) == 5 and needed_records == {x['sha256'] for x in config['acceptance_records']})
base_records = {x['sha256']: x for x in base_config['acceptance_records']}
for desc in config['acceptance_records']:
    wanted = desc['sha256']
    local = P / 'accepted-records' / (wanted + '.json.txt')
    prior = base_records[wanted]
    expected = dict(prior)
    expected['path'] = prior['path'].replace('hosted_gate_003_lean_environment', 'hosted_gate_004_lean_environment')
    check('acceptance descriptor same exact original ' + wanted, desc == expected)
    check('acceptance byte identity ' + wanted, sha(local) == wanted and local.stat().st_size == desc['bytes'])
    check('selected acceptance original paths ' + wanted, all(row['acceptance_record'] == desc['original_path'] for row in selected.values() if row['acceptance_record_sha256'] == wanted))
check('native review receipt exact', sha(CP / 'review/native004_preparation_review_long_nongrowth_entry_001.json') == '755928a6a8cb594159c97de7a80db7f06ecc2deb58fa82ad7ba985191151b4c3')
check('actual003 recovered intake context exact', sha(V / 'hosted003-run51658663634/accepted-cache-intake.json') == config['provenance']['native004_actual003_intake_context_sha256'])
check('actual003 successful preflight retained', readj(B / 'preflight-complete.json')['accepted_dependencies'] == 184)
check('actual003 successful hosted result retained', readj(B / 'hosted-result.json')['status'] == 'PASSED_FIVE_TARGETS_AND_EXACT_IMPORTED_AUDIT')

workflow = (P / 'research-serotine11-short-bundle-004.yml.txt').read_text()
old_workflow = (B / 'workflow-controls/research-serotine11-short-bundle-003.yml.txt').read_text()
expected_workflow = old_workflow
for before, after in [
    ('gate 003', 'gate 004'),
    ('short-bundle-003', 'short-bundle-004'),
    ('hosted_gate_003', 'hosted_gate_004'),
    ('hosted_short_bundle_003.py', 'hosted_short_bundle_004.py'),
    ('five-target', 'three-target'),
    ('PASSED_FIVE_TARGETS_AND_EXACT_IMPORTED_AUDIT', 'PASSED_THREE_TARGETS_AND_EXACT_IMPORTED_AUDIT'),
    (baseline_pins['hosted-config.json'], pins['hosted-config.json.txt']),
    (baseline_pins['hosted_short_bundle_003.py'], pins['hosted_short_bundle_004.py']),
]:
    expected_workflow = expected_workflow.replace(before, after)
check('complete workflow delta restricted to names/scope/pins', workflow == expected_workflow)
expected_repair_workflow = (REJECTED / 'research-serotine11-short-bundle-004.yml.txt').read_text().replace('bfc885fa0948337941994f95cd35ab553e2e1a5c7e2f19cb39d85859e2c5b8bf', pins['hosted-config.json.txt']).replace('99bb93b968a7250c6531e516874f1fe6275b8d07b5677cba4f21f2ae3877ef42', pins['hosted_short_bundle_004.py'])
check('workflow repair only transitive hash pins', workflow == expected_repair_workflow)
import yaml
y = yaml.safe_load(workflow)
job = y['jobs']['three-targets-only']
check('workflow first attempt only', job['if'] == 'github.run_attempt == 1')
check('workflow read-only repository/actions permissions', y['permissions'] == {'contents': 'read', 'actions': 'read'})
check('workflow serial environment', job['env']['LEAN_NUM_THREADS'] == job['env']['KERNEL_REPLAY_JOBS'] == '1')
check('workflow finite publisher exact', y['on']['push']['branches'] == [config['activation_branch']])
check('workflow activation path exact', y['on']['push']['paths'] == [config['workflow_path']])
check('workflow no cancellation/retry scope change', y['concurrency']['cancel-in-progress'] is False and job['timeout-minutes'] == 25)
check('workflow exact config pin in precheck and invocation', workflow.count(pins['hosted-config.json.txt']) == 2)
check('workflow exact bootstrap pin in precheck', workflow.count(pins['hosted_short_bundle_004.py']) == 1)
check('always retained outcomes and upload', job['steps'][-1]['if'] == job['steps'][-2]['if'] == 'always()')
for marker in ['PYCONTROLS', 'PYOUTCOMES']:
    block = re.search(r"python3 - <<'" + marker + r"'\n(.*?)\n\s*" + marker, workflow, re.S).group(1)
    import textwrap
    ast.parse(textwrap.dedent(block), filename=marker)
    check('embedded Python parses ' + marker, True)

preservation = readj(REJECTED / 'rejection-preservation-index.json.txt')
check('eight original rejected proposal files retained', len(preservation['files']) == 8)
for item in preservation['files']:
    path = REJECTED / item['path']
    check('rejected file exact ' + item['path'], sha(path) == item['sha256'] and path.stat().st_size == item['bytes'])
correction = readj(P / 'correction-001.json.txt')
check('correction receipt exact pin', sha(P / 'correction-001.json.txt') == 'f60fce5ff27a7bc87567eef5a9d0bed740db49d5eea6ad75d8b3dd1cd436c7f0')
check('correction receipt exact corrected tuple', correction['corrected_core'] == pins)
check('rejection receipt exact', sha(CP / 'review/hosted004_rejected_process_count_long_nongrowth_entry_001.json') == '8fe775e066cc31d8a1a38270302afb1d503e789ea87c592ab6903ee325c5ba1c')
static = readj(P / 'static-preparation-004.json.txt')
check('static counts and budget sequence', static['target_count'] == 3 and static['endpoint_count'] == 15 and static['accepted_dependency_count'] == 153 and static['expected_native_process_count'] == 7)
for name, desc in static['frozen_files'].items():
    check('static file exact ' + name, sha(P / name) == desc['sha256'] and (P / name).stat().st_size == desc['bytes'])
check('all preparation metadata stays source-only', config['status'] == 'SOURCE_ONLY_NO_EXECUTION_AUTHORIZATION' and static['status'] == 'SOURCE_ONLY_NOT_EXECUTED' and config['native_commands_run'] == static['native_commands_run'] == correction['native_commands_run'] == [])

output = {
    'status': 'PASS_READ_ONLY_HOSTED004_PREPARATION' if not errors else 'FAIL_READ_ONLY_HOSTED004_PREPARATION',
    'check_count': len(checks), 'checks': checks, 'errors': errors,
    'corrected_core': [record(P / name) for name in pins],
    'native_counts': {'targets': 3, 'endpoints': 15, 'accepted_dependencies': 153, 'expected_processes': 7},
    'reviewed_archive_providers': sorted(config['archives']),
    'accepted_record_sha256s': sorted(needed_records),
    'native_commands_run': [], 'network_requests_run': [],
    'historical_dependency_files_reconstructed_or_rehashed': [],
}
print(json.dumps(output, indent=2))
sys.exit(bool(errors))
