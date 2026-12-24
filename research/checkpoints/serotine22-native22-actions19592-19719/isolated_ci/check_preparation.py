#!/usr/bin/env python3
"""Read actual source/archives; do not invoke Lean, checker, linker, or solver."""
import ast, hashlib, json, sys, tempfile, zipfile
from pathlib import Path
sys.dont_write_bytecode = True
from common import CONTROL, atomic_json, checked, direct_imports, read_json, safe_rel, sha, source_guard
from restore_inputs import restore_checkpoints, check_retained_acceptance, validate_export_zip
from inventory import parse_axiom_inventory


def rejected(call):
    try:
        call()
    except (AssertionError, ValueError):
        return
    raise AssertionError('Expected rejection did not occur')


def main():
    plan = read_json(CONTROL / 'plan.json')
    report = {'schema': 'p196-r22-isolated-ci-source-check-v1', 'new_native_calls': 0,
              'remote_mutations': 0, 'plan_sha256': sha(CONTROL / 'plan.json'),
              'qualification': 'Actual source/archive/receipt checks only. No CI or Lean result inferred.'}
    for source in CONTROL.glob('*.py'):
        ast.parse(source.read_text())
    report['python_parse'] = 'PASS'
    assert plan['declared_endpoint_count'] == sum(len(m['endpoints']) for m in plan['modules']) == 276
    assert len({e for m in plan['modules'] for e in m['endpoints']}) == 276
    with tempfile.TemporaryDirectory(prefix='p196-r22-ci-source-check-') as temporary:
        directory = Path(temporary)
        inputs, work, results = directory / 'inputs', directory / 'work', directory / 'results'
        for path in (inputs, work, results): path.mkdir()
        for name, filename in [('v2', 'serotine22-native22-actions19592-19719-v2-compact.tar.gz'),
                               ('v3', 'serotine22-native22-actions19592-19719-v3-source-delta.tar.gz')]:
            (inputs / (name + '.tar.gz')).symlink_to(Path('/workspace/scratch/4afafa01ec65/checkpoint_incremental') / filename)
        checkpoint = restore_checkpoints(plan, inputs, work, results)
        report['actual_checkpoint_restore'] = {'status': 'PASS', 'versions': ['v2', 'v3'],
            'regular_file_count': sum(p.is_file() for p in checkpoint.rglob('*')), 'large_external_object_copies': 0}
        report['three_inherited_receipt_chains'] = check_retained_acceptance(plan, checkpoint)
        report['single_source_binding'] = []
        for item in plan['modules']:
            candidates = [p for p in checkpoint.rglob(item['module'].rsplit('.', 1)[-1] + '.lean') if sha(p) == item['source_sha256']]
            assert candidates, item['module']
            source = checked(candidates[0], item['source_sha256'], item['source_bytes'])
            source_guard(source)
            assert direct_imports(source) == item['imports']
            report['single_source_binding'].append({'module': item['module'], 'source_sha256': sha(source), 'endpoints': len(item['endpoints'])})
        original, current = (checkpoint / 'verify_batch.py').read_text(), (CONTROL / 'inventory.py').read_text()
        def get_parser(text):
            node = next(n for n in ast.parse(text).body if isinstance(n, ast.FunctionDef) and n.name == 'parse_axiom_inventory')
            return ast.get_source_segment(text, node)
        assert get_parser(original) == get_parser(current)
        report['inventory_parser_exact_original_function'] = 'PASS'
    reports = []
    for name, path in [('coredata', Path('/tmp/p196-r22-ci-intake/coredata-17776743590.zip')),
                       ('part000', Path('/workspace/scratch/41adaf5a294f/restored_v13/accepted_object_archives/P196_Native22_TraceData_Kernel_PASS_51601125356.zip'))]:
        if not any(x['name'] == name for x in plan['artifacts']):
            continue
        spec = next(x for x in plan['artifacts'] if x['name'] == name)
        entry, _, _ = validate_export_zip(spec, path, plan['frozen_imports'][spec['module']])
        with zipfile.ZipFile(path) as bundle:
            for filename in ('source.lean', 'module.trace'):
                assert hashlib.sha256(bundle.read(spec['prefix'] + '/' + filename)).hexdigest() == entry['files'][filename]['sha256']
            members = [{'name': row.filename, 'bytes': row.file_size} for row in bundle.infolist()]
        atomic_json(CONTROL / 'evidence' / (name + '_actual_archive_layout.json'), members)
        reports.append({'artifact_id': spec['id'], 'archive_sha256': sha(path), 'member_count': len(members),
                        'accepted_entry': entry, 'original_four_phases': 'passed', 'source_and_trace_bytes_checked': True,
                        'qualification': 'Large objects bind through immutable archive/index; CI rehashes extracted bytes.', 'new_native_calls': 0})
    report['original_artifact_acceptance'] = reports
    runtime = next(x for x in plan['artifacts'] if x['name'] == 'runtime')
    evidence = Path('/workspace/scratch/ffba608bf883/native_runtime/export_evidence')
    assert read_json(evidence / 'export_receipt.json')['status'] == 'PASS_TOOL_EXPORT'
    checked(evidence / 'runtime_manifest.json', runtime['manifest_sha256'])
    checked(evidence / 'runtime.tar.gz', runtime['bundle_sha256'], runtime['bundle_bytes'])
    manifest = read_json(evidence / 'runtime_manifest.json')
    layout = read_json(Path('/tmp/p196-r22-ci-intake/runtime_tar_layout.json'))
    assert {row['name'] for row in layout} == {row['path'] for row in manifest['files']}
    assert manifest['lean_sha256'] == plan['runtime']['lean_binary_sha256']
    assert manifest['checker_sha256'] == plan['runtime']['checker_binary_sha256']
    report['runtime_actual_archive'] = {'status': 'HASH_AND_ALL_MEMBER_NAMES_MATCH', 'records': len(layout),
        'manifest_sha256': runtime['manifest_sha256'], 'bundle_sha256': runtime['bundle_sha256'],
        'outer_zip_local_read': False, 'outer_zip_basis': 'Official API digest; future CI verifies entire ZIP.',
        'qualification': runtime['qualification'], 'new_tool_probes': 0}
    assert parse_axiom_inventory("'A' does not depend on any axioms\n'B' depends on axioms: [propext, Quot.sound]\n") == [('A', []), ('B', ['propext', 'Quot.sound'])]
    for bad in ("warning: extra output\n'A' depends on axioms: []\n", "'A' depends on axioms: [propext, propext]\n", "'A' depends on axioms: [invalid-name]\n"):
        rejected(lambda bad=bad: parse_axiom_inventory(bad))
    for bad in ('../escape', '/absolute', 'a/../escape', 'a\\b', 'a//b'):
        rejected(lambda bad=bad: safe_rel(bad))
    report['negative_parser_and_path_checks'] = 'PASS'
    report['source_only_corrections'] = ['Exact v2 enclosing TAR prefix handled; v3 is flat.',
        'R21 endpoint order comes from pinned Audit.lean.txt, not JSON object key order.',
        '011 changed before claim to one module,2GiB/1200s; optional short plan remains unused history.']
    report['status'] = 'PASS_SOURCE_AND_INPUT_CHECKS_NO_NATIVE'
    report['checked_control_files'] = {p.name: sha(p) for p in sorted(CONTROL.glob('*')) if p.is_file() and p.name not in ('controls_manifest.json', 'source_check.json')}
    atomic_json(CONTROL / 'source_check.json', report)
    print(json.dumps({'status': report['status'], 'modules': 1, 'endpoints': 276, 'native_calls': 0,
                      'source_check_sha256': sha(CONTROL / 'source_check.json')}))


if __name__ == '__main__': main()
