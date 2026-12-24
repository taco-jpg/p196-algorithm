"""Read-only review of recovered hosted005 controls and provider bindings."""
from pathlib import Path, PurePosixPath
import ast
import difflib
import hashlib
import json
import re
import sys
import textwrap

CP = Path('/workspace/scratch/5c34843965bc/p196-r11/research/checkpoints/serotine11-first-hit')
P = CP / 'verification/hosted_gate_005_lean_environment'
B = CP / 'verification/hosted004-run51662721544/artifact'
V = CP / 'verification'
checks, errors = [], []
def check(name, ok):
    checks.append(name)
    if not ok:
        errors.append(name)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def readj(path):
    return json.loads(path.read_text())
def record(path):
    return {'path': str(path), 'bytes': path.stat().st_size, 'sha256': sha(path)}

pins = {
    'hosted_short_bundle_005.py': 'da9b5e7fc435584fd6d39f50867856e44a2a08f13ab8d3f78a2fe0db9a1abeb1',
    'hosted-config.json.txt': '8ca558df87a6fc29ac88e6e0d36aa467c110cefdeac62efffb2941005a5b3dc9',
    'research-serotine11-short-bundle-005.yml.txt': 'bd595cf006456afd876e3d6b5f91575d83dfae0ee4105d836773b8b76b9ed136',
}
old_pins = {
    'hosted_short_bundle_004.py': '9cce9ecdc12bacb49c46d03ad62735055eed0e32b84af44abd6e6a6446c9915e',
    'hosted-config.json': '343a6c9b4403285a438570cd32385751a4a376b71aa7b07a6e8584b45feb5c78',
    'workflow-controls/research-serotine11-short-bundle-004.yml.txt': '37506b53fb68b9023e51278936320f28bab30e016b8e61b79ca357313185e752',
}
for name, wanted in pins.items():
    check('recovered005 exact pin ' + name, sha(P / name) == wanted)
for name, wanted in old_pins.items():
    check('successful004 exact baseline ' + name, sha(B / name) == wanted)
old_boot = (B / 'hosted_short_bundle_004.py').read_text()
boot = (P / 'hosted_short_bundle_005.py').read_text()
expected = old_boot
for before, after in [
    ('len(plan["endpoint_inventory"]) != 15', 'len(plan["endpoint_inventory"]) != 6'),
    ('"p196-hosted-short-bundle-004"', '"p196-hosted-short-bundle-005"'),
    ('"targets": 3, "endpoints": 15', '"targets": 3, "endpoints": 6'),
]:
    check('exact single bootstrap substitution ' + before, expected.count(before) == 1)
    expected = expected.replace(before, after)
check('whole bootstrap has only three permitted substitutions', boot == expected)
check('seven-process and60-second guard preserved', 'result["native_process_count"] != 7 or result["aggregate_native_wall_seconds"] > 60.0' in boot)
check('bootstrap stored diff exact', (P / 'bootstrap-diff-from004.txt').read_text() == ''.join(difflib.unified_diff(old_boot.splitlines(True), boot.splitlines(True), fromfile='original-successful004', tofile='source-only-hosted005')))
old_nodes = {n.name: ast.dump(n, include_attributes=False) for n in ast.parse(old_boot).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
new_nodes = {n.name: ast.dump(n, include_attributes=False) for n in ast.parse(boot).body if isinstance(n, (ast.FunctionDef, ast.ClassDef))}
for name in ['relative', 'transfer', 'copy_exact', 'NoRedirect', 'Inputs', 'restore_runtime', 'export_attempt']:
    check('security/materialization/export implementation unchanged ' + name, old_nodes[name] == new_nodes[name])

c = readj(P / 'hosted-config.json.txt')
b = readj(B / 'hosted-config.json')
m = readj(V / 'short-bundle-005-manifest.json')
deps = {row['module']: row for row in m['dependencies']}
old_names, new_names = set(b['dependencies']), set(c['dependencies'])
new_modules = {'P196.Direct196Nongrowth.FourZero13DoubleGrowth', 'P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion'}
check('154 provider modules exactly cover sealed manifest', len(new_names) == c['accepted_dependency_count'] == 154 and new_names == set(deps))
check('exact152 inherited providers unchanged', len(old_names & new_names) == 152 and all(c['dependencies'][n] == b['dependencies'][n] for n in old_names & new_names))
check('only unused prior provider omitted', old_names - new_names == {'P196.Direct196Nongrowth.IncomingFourControl'})
check('exact two newly accepted module providers', new_names - old_names == new_modules)
check('original runtime descriptor unchanged', c['runtime'] == b['runtime'])
check('five inherited archive descriptors unchanged', len(b['archives']) == 5 and all(c['archives'].get(k) == v for k, v in b['archives'].items()))
check('seven archives with exactly two additions', len(c['archives']) == 7 and set(c['archives']) - set(b['archives']) == {'accepted004', 'r90_zero_gap'})
used_archives = {c['runtime']['archive']}
safe_members = True
for parts in c['dependencies'].values():
    for provider in parts.values():
        if provider['kind'] == 'archive_member':
            name = PurePosixPath(provider['member'])
            used_archives.add(provider['archive'])
        elif provider['kind'] == 'repository_file':
            name = PurePosixPath(provider['path'])
            safe_members = safe_members and bool(re.fullmatch(r'[0-9a-f]{40}', provider['commit']))
        else:
            safe_members = False
            continue
        safe_members = safe_members and not name.is_absolute() and '..' not in name.parts
check('all selected provider paths are safe relative immutable bindings', safe_members)
check('archives exactly cover dependencies and runtime', used_archives == set(c['archives']))

records = {row['sha256']: row for row in c['acceptance_records']}
check('seven exact acceptance-record identities cover all dependencies', len(records) == 7 and set(records) == {row['acceptance_record_sha256'] for row in deps.values()})
for wanted, row in records.items():
    file = P / 'accepted-records' / (wanted + '.json.txt')
    check('acceptance record retained exact ' + wanted, sha(file) == wanted and file.stat().st_size == row['bytes'])
    check('acceptance original paths match manifest ' + wanted, all(d['acceptance_record'] == row['original_path'] for d in deps.values() if d['acceptance_record_sha256'] == wanted))
    check('acceptance remote carrier path exact ' + wanted, row['path'] == c['packet_path'] + '/accepted-records/' + wanted + '.json.txt')
for row in b['acceptance_records']:
    expected_row = dict(row)
    expected_row['path'] = row['path'].replace('hosted_gate_004_lean_environment', 'hosted_gate_005_lean_environment')
    check('prior acceptance descriptor unchanged ' + row['sha256'], records[row['sha256']] == expected_row)
a4 = readj(P / 'accepted-records/f3aa3b89297d8bf1efa794366e01a44bc756e18afa1b8629934e4f96975ca309.json.txt')
r90 = readj(P / 'accepted-records/3686b7a94da30d9249d99e0d4ff69f0ddb4c644a210852988335d7854cd102ef.json.txt')
a4_module = next(x for x in a4['modules'] if x['module'] == 'P196.Direct196Nongrowth.FourZero13DoubleGrowth')
r90_module = r90['accepted_module']
check('new004 accepted-intake status retained', a4['status'] == 'EXACT_SOURCE_OBJECT_INTAKE_OF_ORIGINAL_PASSED_GATE' and a4['run_id'] == 51662721544)
check('newR90 accepted-intake status retained', r90['status'] == 'ACCEPTED_EXACT_ORIGINAL_SOURCE_OBJECT_REPLAY_AND_IMPORTED_AUDIT' and r90['original_ci']['run_id'] == 51662109622)
for row, archive_name, source_member, object_member in [
    (a4_module, 'accepted004', a4_module['source_archive_member'], a4_module['object_archive_member']),
    (r90_module, 'r90_zero_gap', r90_module['source_path'].split('/artifact/', 1)[1], r90_module['object_path'].split('/artifact/', 1)[1]),
]:
    name = row['module']
    expected_provider = {'source': {'kind': 'archive_member', 'archive': archive_name, 'member': source_member}, 'object': {'kind': 'archive_member', 'archive': archive_name, 'member': object_member}}
    check('new provider members exactly match original intake ' + name, c['dependencies'][name] == expected_provider)
    check('new pair pins exactly match native005 dependency binding ' + name, all(deps[name][key] == row[key] for key in ['source_sha256', 'source_bytes', 'object_sha256', 'object_bytes', 'imports']))
permanent_commit = 'c53a84732cf0ce231f8e65cff10c4592be4d9db4'
prefix = 'research/checkpoints/serotine11-entry-refinements-20261224/verification/'
for name, subdir, wanted, size in [
    ('accepted004', 'hosted004-run51662721544', a4['artifact_sha256'], a4['artifact_bytes']),
    ('r90_zero_gap', 'r90-zero-gap-carry-completion3-run51662109622', r90['original_ci']['artifact']['sha256'], r90['original_ci']['artifact']['bytes']),
]:
    row = c['archives'][name]
    check('new immutable original archive binding ' + name, row['commit'] == permanent_commit and row['sha256'] == wanted and row['kind'] == 'repository_file' and row['format'] == 'zip' and row['path'] == prefix + subdir + '/original-ci-artifact.zip' and row['download_limit_bytes'] >= size)
readbacks = readj(P / 'immutable-provider-readbacks.json.txt')
remote_rows = [row for query in readbacks['queries'] for row in json.loads(query['original_api_content'])]
for name in ['accepted004', 'r90_zero_gap']:
    row = c['archives'][name]
    matching = [item for item in remote_rows if item['path'] == row['path']]
    check('recorded immutable directory metadata confirms exact path ' + name, len(matching) == 1 and permanent_commit in matching[0]['url'] and matching[0]['type'] == 'file')

native = {
    'manifest': ('short-bundle-005-manifest.json', 'e2a91f6a7aa3630f08f9f23e25e6b17a85ad59821bc32ceb7d03ebbd944f94fe'),
    'runner': ('run_short_bundle_005.py', '036fb860b5876eff63b0acb1806f90590e9578529a2c114d9b447840238fb9a7'),
    'seal': ('short-bundle-005-seal.json', '3a7857ad9019c512cdf435772602cc22b44730a52fd7deeb32025e31e0e7020f'),
    'audit': ('short-bundle-005-imported-audit.lean.txt', '7cf5fd1c13bcd21831da663face589e306aee0199fa900174d74dbcc02a18abf'),
}
for name, (filename, wanted) in native.items():
    row = c['frozen_bundle'][name]
    carrier_name = filename + '.txt' if filename.endswith('.json') else filename
    check('frozen native control mapping exact ' + name, sha(V / filename) == wanted == row['sha256'] and row['installed_name'] == filename and row['path'] == prefix + carrier_name)
check('target providers exact three-target scope', len(c['targets']) == 3 and set(c['targets']) == {row['module'] for row in m['targets']} and len(m['endpoint_inventory']) == 6)
for row in m['targets']:
    relative = row['module'].replace('.', '/') + '.lean.txt'
    expected_provider = {'kind': 'carrier_file', 'path': prefix + 'short-bundle-005-sources/' + relative}
    check('target carrier mapping exact ' + row['module'], c['targets'][row['module']] == expected_provider and sha(V / 'short-bundle-005-sources' / relative) == row['source_sha256'])
core_review = CP / 'review/native005_core_preparation_actual196_frontier_recovered_002.json'
check('separate independent native core review bound', sha(core_review) == '8352e161b9efd75786befeedf146f2af49d34900ec68721ab23fb649b5e4a67e')
check('exact hosted runner pin in configuration', c['hosted_runner_sha256'] == pins['hosted_short_bundle_005.py'])
check('source-only configuration state', c['status'] == 'SOURCE_ONLY_NO_EXECUTION_AUTHORIZATION' and c['native_commands_run'] == [])

workflow = (P / 'research-serotine11-short-bundle-005.yml.txt').read_text()
old_workflow = (B / 'workflow-controls/research-serotine11-short-bundle-004.yml.txt').read_text()
expected_workflow = old_workflow
for before, after in [
    ('gate 004', 'gate 005'), ('short-bundle-004', 'short-bundle-005'),
    ('hosted_gate_004', 'hosted_gate_005'), ('hosted_short_bundle_004.py', 'hosted_short_bundle_005.py'),
    (old_pins['hosted-config.json'], pins['hosted-config.json.txt']),
    (old_pins['hosted_short_bundle_004.py'], pins['hosted_short_bundle_005.py']),
]:
    expected_workflow = expected_workflow.replace(before, after)
check('whole workflow differs only by batch names and exact hashes', workflow == expected_workflow)
check('stored workflow diff exact', (P / 'workflow-diff-from004.txt').read_text() == ''.join(difflib.unified_diff(old_workflow.splitlines(True), workflow.splitlines(True), fromfile='original-successful004', tofile='inactive-hosted005')))
check('finite publisher unchanged', c['activation_branch'] == b['activation_branch'] == 'research/serotine11-short-bundle-002-hosted-20261224' and ('      - ' + c['activation_branch']) in workflow)
check('activation path and packet exact', c['workflow_path'] == '.github/workflows/research-serotine11-short-bundle-005.yml' and c['workflow_path'] in workflow and c['packet_path'] in workflow)
check('workflow controls and invocation carry exact hashes', workflow.count(pins['hosted-config.json.txt']) == 2 and workflow.count(pins['hosted_short_bundle_005.py']) == 1)
for marker in ['PYCONTROLS', 'PYOUTCOMES']:
    source = re.search(r"python3 - <<'" + marker + r"'\n(.*?)\n\s*" + marker, workflow, re.S).group(1)
    ast.parse(textwrap.dedent(source), filename=marker)
    check('embedded Python syntax ' + marker, True)
check('workflow preserves first-attempt-only and read-only scope', 'if: github.run_attempt == 1' in workflow and 'contents: read' in workflow and 'actions: read' in workflow and 'persist-credentials: false' in workflow)
check('workflow preserves serial environment and always-export outcomes', "LEAN_NUM_THREADS: '1'" in workflow and "KERNEL_REPLAY_JOBS: '1'" in workflow and workflow.count('if: always()') == 2)
recovery = readj(P / 'recovery-001.json.txt')
check('recovery record exact controls and honest source-only state', all(recovery['frozen_controls'][name]['sha256'] == wanted for name, wanted in pins.items()) and recovery['runtime_or_accepted_object_cache_rebuilt'] is False and recovery['proof_or_arithmetic_commands_run'] == [])

output = {'status': 'PASS_SOURCE_ONLY_HOSTED005_REVIEW' if not errors else 'FAIL_SOURCE_ONLY_HOSTED005_REVIEW',
          'check_count': len(checks), 'checks': checks, 'errors': errors,
          'controls': {name: record(P / name) for name in pins},
          'counts': {'targets': 3, 'endpoints': 6, 'providers': 154, 'old_unchanged_providers': 152, 'new_previously_accepted_providers': 2, 'acceptance_records': 7, 'archives': 7, 'maximum_native_processes': 7},
          'new_archive_bindings': {name: c['archives'][name] for name in ['accepted004', 'r90_zero_gap']},
          'separate_core_review': record(core_review), 'recovery_record': record(P / 'recovery-001.json.txt'),
          'native_commands_run': [], 'network_requests_run': [], 'object_cache_restoration_or_rechecks': []}
print(json.dumps(output, indent=2))
sys.exit(bool(errors))
