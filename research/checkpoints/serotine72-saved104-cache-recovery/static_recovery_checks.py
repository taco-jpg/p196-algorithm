#!/usr/bin/env python3
"""Pure Python fixture checks; never launches Lean, a checker, or a workflow."""
from pathlib import Path
import ast
import contextlib
import hashlib
import importlib.util
import io
import json
import os
import shutil
import tempfile
import tarfile

ROOT = Path(__file__).resolve().parent
ACTUAL = ROOT.parent / 'ci/review_history/run51661173796/actual_evidence/gate/lean_env'


def main():
    source = ROOT / 'intake/extract_cache.py'
    tree = ast.parse(source.read_text())
    imports = [node.names[0].name for node in ast.walk(tree) if isinstance(node, ast.Import)]
    assert not set(imports) & {'subprocess', 'urllib', 'requests', 'socket', 'ctypes'}
    spec = importlib.util.spec_from_file_location('p196_cache_recovery_static_fixture', source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    manifest, report = module.load_inputs()
    key, prefix = module.expected_cache_keys()
    fixtures = ['P196.Agent102AffineScalar.Agent102RunDefs',
                'P196.Agent102AffineScalar.Agent102AffineArithmetic',
                'P196.MovingCorridorFlux.Core', 'P196.PaperAffineRuns.Sums']
    for name in fixtures:
        stem = ACTUAL / name.replace('.', '/')
        assert module.replay_key(Path(str(stem) + '.olean'), Path(str(stem) + '.trace')) == \
            report['phases']['kernel_replay']['accepted_module_keys'][name]
    cases = []
    with tempfile.TemporaryDirectory(prefix='p196-r72-cache-static-') as temporary:
        base = Path(temporary)
        for case in ['exact_partial', 'prefix_partial', 'cache_miss', 'wrong_prefix',
                     'trace_mismatch', 'trace_missing', 'object_symlink', 'restore_failed']:
            workspace, output = base / case / 'workspace', base / case / 'output'
            workspace.mkdir(parents=True)
            output.mkdir()
            module.prepare(workspace, output)
            cache = workspace / 'lean/.lake'
            for name in fixtures:
                for suffix in ['.olean', '.trace']:
                    relative = name.replace('.', '/') + suffix
                    target = cache / 'build/lib/lean' / relative
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ACTUAL / relative, target)
            # This is a fixture companion only; no proof-tool invocation produces it.
            companion = cache / 'build/ir/P196/MovingCorridorFlux/Core.c'
            companion.parent.mkdir(parents=True)
            companion.write_bytes(b'STATIC_FIXTURE_COMPANION_NOT_EXECUTABLE\n')
            outsider = cache / 'build/lib/lean/P196/Unrelated/Object.olean'
            outsider.parent.mkdir(parents=True)
            outsider.write_bytes(b'UNRELATED_FIXTURE_MUST_NOT_BE_RETAINED')
            changed_trace = cache / 'build/lib/lean/P196/MovingCorridorFlux/Core.trace'
            changed_object = changed_trace.with_suffix('.olean')
            if case == 'trace_mismatch':
                changed_trace.write_bytes(changed_trace.read_bytes() + b'\n')
            if case == 'trace_missing':
                changed_trace.unlink()
            if case == 'object_symlink':
                changed_object.unlink()
                changed_object.symlink_to(ACTUAL / 'P196/MovingCorridorFlux/Core.olean')
            matched = (prefix + 'fixture-fallback' if case == 'prefix_partial' else key)
            if case == 'cache_miss':
                matched = ''
            if case == 'wrong_prefix':
                matched = 'lake-wrong-toolchain-fixture'
            os.environ.update({'P196_CACHE_PRIMARY_KEY': key, 'P196_CACHE_MATCHED_KEY': matched,
                               'P196_CACHE_HIT': 'true' if matched == key else 'false',
                               'P196_CACHE_OUTCOME': 'failure' if case == 'restore_failed' else 'success'})
            with contextlib.redirect_stdout(io.StringIO()):
                exit_code = module.recover(workspace, output)
            receipt = json.loads((output / 'recovery_receipt.json').read_bytes())
            assert exit_code == 2 and not receipt['complete_original_closure_recovered']
            assert receipt['native_invocations'] == receipt['new_theorem_credit'] == 0
            assert not (output / 'matched/lake/build/lib/lean/P196/Unrelated').exists()
            if case in ['exact_partial', 'prefix_partial']:
                assert receipt['matched_module_count'] == 4
                assert (output / 'matched/lake/build/ir/P196/MovingCorridorFlux/Core.c').read_bytes() == companion.read_bytes()
                files = receipt['modules']['P196.MovingCorridorFlux.Core']['files']
                assert next(x for x in files if x['path'].endswith('.c'))['role'] == \
                    'REAL_COMPANION_NO_INDEPENDENT_ACCEPTANCE_CREDIT'
            if case in ['trace_mismatch', 'trace_missing', 'object_symlink']:
                assert receipt['matched_module_count'] == 3
                assert receipt['modules']['P196.MovingCorridorFlux.Core']['status'] == 'REJECTED'
            if case == 'cache_miss':
                assert receipt['status'] == 'CACHE_MISS_REJECTED'
            if case in ['wrong_prefix', 'restore_failed']:
                assert receipt['status'] == 'RECOVERY_REJECTED'
            cases.append({'case': case, 'status': 'PASS', 'recovery_status': receipt['status'],
                          'matched_modules': receipt.get('matched_module_count', 0)})
    import yaml
    workflow = yaml.load((ROOT / 'research-serotine72-saved104-cache-recovery.yml').read_text(), Loader=yaml.BaseLoader)
    assert len(workflow['jobs']) == 1
    job = workflow['jobs']['recover-original-cache-only']
    assert job['timeout-minutes'] == '20'
    actions = [step['uses'] for step in job['steps'] if 'uses' in step]
    assert actions == ['actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683',
                       'actions/cache/restore@5a3ec84eff668545956fd18022155c47e93e2684',
                       'actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02']
    with tarfile.open(ROOT / 'cache_recovery.tar.gz', 'r:gz') as archive:
        members = archive.getmembers()
        assert len(members) == 29 and all(x.isfile() for x in members)
        inventory = json.loads(archive.extractfile('CONTENTS.json').read())
        assert set(x.name for x in members) == {'CONTENTS.json'} | {x['path'] for x in inventory['files']}
        for item in inventory['files']:
            raw = archive.extractfile(item['path']).read()
            assert len(raw) == item['bytes'] and hashlib.sha256(raw).hexdigest() == item['sha256']
    evidence = {'status': 'PASS_PYTHON_STATIC_AND_FIXTURE_CHECKS_ONLY',
                'extractor_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
                'packet_sha256': hashlib.sha256((ROOT / 'cache_recovery.tar.gz').read_bytes()).hexdigest(),
                'module_count': len(manifest['modules']), 'cache_key': key, 'cases': cases,
                'actual_fixture_module_count': len(fixtures), 'native_invocations': 0,
                'remote_mutations': 0, 'new_theorem_credit': 0,
                'hosted_cache_recovery_executed': False}
    (ROOT / 'STATIC_CHECKS.json').write_text(json.dumps(evidence, indent=2) + '\n')
    print(json.dumps(evidence, indent=2))


if __name__ == '__main__':
    main()
