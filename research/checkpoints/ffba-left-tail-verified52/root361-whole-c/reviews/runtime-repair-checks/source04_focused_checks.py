import ast
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import tempfile
import time
from types import SimpleNamespace

HERE = Path(__file__).parent
OLD = HERE.parent / 'Root361Review' / 'controller_source02.py'
NEW = HERE / 'controller_source04.py'


def identity(path):
    data = Path(path).read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def function_scope(source, names, globals_):
    tree = ast.parse(source.read_text())
    nodes = [node for node in tree.body
             if isinstance(node, ast.FunctionDef) and node.name in names]
    assert {node.name for node in nodes} == set(names)
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(source), 'exec'), globals_)
    return globals_


def setup_case(source, version, expected_success):
    with tempfile.TemporaryDirectory(prefix='ffba-runtime-setup-') as temporary:
        root = Path(temporary)
        uploader = root / 'official-upload-artifact' / 'dist' / 'upload' / 'index.js'
        uploader.parent.mkdir(parents=True)
        uploader.write_text('// isolated fixture; no uploader execution\n')
        node = root / 'node-fixture'
        node.write_text('not executable\n')
        pin = 'ea165f8d65b6e75b540449e92b4886f43607fa02'
        calls, records = [], {}

        def required_run(label, argv, cwd, env):
            calls.append(label)
            return {'stdout': version if label == 'uploader-node-version' else
                    pin if label == 'uploader-pin' else ''}

        scope = function_scope(source, ['setup_uploader'], {
            'ROOT': root, 'Path': Path, 'UPLOADER': None, 'UPLOADER_COMMIT': pin,
            'clean_environment': lambda: {}, 'required_run': required_run,
            'os': SimpleNamespace(environ={'FFBA_NODE_BINARY': str(node)}),
            'file_identity': identity, 'write_json': lambda key, value: records.update({key: value}),
        })
        error = None
        try:
            scope['setup_uploader']()
        except RuntimeError as exc:
            error = str(exc)
        assert (error is None) == expected_success
        if expected_success:
            assert records['uploader_identity.json']['version'] == version
        return {'source': source.name, 'version_fixture': version.strip(),
                'accepted': error is None, 'error': error, 'stubbed_calls': calls}


def upload_case(source, expect_file):
    with tempfile.TemporaryDirectory(prefix='ffba-output-file-') as temporary:
        root = Path(temporary)
        evidence = root / 'evidence'
        evidence.mkdir()
        package = root / 'fixture.tar.gz'
        package.write_bytes(b'isolated package fixture')
        records, history, observations = {}, [], []
        run, head = 'fixture-run', 'a' * 40
        digest = 'b' * 64

        def popen(argv, *, cwd, env, stdout, stderr, start_new_session):
            output = Path(env['GITHUB_OUTPUT'])
            observations.append({'exists_before_child': output.is_file(),
                                 'mode': stat.S_IMODE(output.stat().st_mode) if output.exists() else None})
            if not output.is_file():
                raise RuntimeError('Missing file at path: ' + str(output))
            assert stat.S_IMODE(output.stat().st_mode) == 0o600
            assert output.read_bytes() == b''
            output.write_text('artifact-id<<fixture_delimiter\n123\nfixture_delimiter\n'
                              'artifact-digest=' + digest + '\n')
            return SimpleNamespace(pid=99999, wait=lambda timeout: 0)

        def api(path):
            assert path == '/actions/artifacts/123'
            return {'id': 123, 'expired': False,
                    'name': 'ffba-root361-' + run + '-fixture',
                    'digest': 'sha256:' + digest, 'size_in_bytes': 100,
                    'workflow_run': {'id': run, 'head_sha': head}}

        scope = function_scope(source, ['upload_package', 'parse_action_outputs'], {
            'ROOT': root, 'EVIDENCE': evidence, 'RUN': run, 'HEAD': head,
            'Path': Path, 'NETWORK_BLOCKED': None, 'UPLOADER': root / 'not-executed.js',
            'M': {'preservation': {'retention_days': 90, 'transport_seconds': 600}},
            'network_allowed': lambda: None,
            'package_files': lambda label, paths: (package, identity(package)),
            'transport_environment': lambda: {},
            'os': SimpleNamespace(environ={'FFBA_NODE_BINARY': '/not-executed-node'}, killpg=lambda *args: None),
            'time': time, 'signal': signal, 're': re,
            'subprocess': SimpleNamespace(Popen=popen, TimeoutExpired=TimeoutError),
            'redact_transport': lambda text: (text, 0),
            'ident': lambda data: {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()},
            'file_identity': identity,
            'write_json': lambda key, value: records.update({key: value}),
            'api': api, 'ARTIFACT_HISTORY': history,
        })
        error, result = None, None
        try:
            result = scope['upload_package']('fixture', [])
        except RuntimeError as exc:
            error = str(exc)
        assert observations[0]['exists_before_child'] == expect_file
        assert (result is not None) == expect_file
        if expect_file:
            assert len(history) == 1
            assert result['artifact_id'] == 123
            assert result['immutable_overwrite'] is False
            assert not (root / 'transport_private' / 'fixture.outputs').exists()
        else:
            assert error.startswith('Missing file at path:')
        return {'source': source.name, 'observations': observations,
                'verified_artifact_fixture': result is not None,
                'missing_file_contract_exercised': error is not None}


report = {
    'status': 'PASS_ISOLATED_CONTROL_FIXTURES_NO_NETWORK_NO_PROJECT_EXECUTION',
    'setup_cases': [setup_case(OLD, 'v24.12.0\n', False),
                    setup_case(NEW, 'v24.12.0\n', True),
                    setup_case(NEW, 'v20.19.0\n', False)],
    'output_cases': [upload_case(OLD, False), upload_case(NEW, True)],
    'fixture_qualification': 'Version strings and upload/REST behavior are fixtures, not a hosted run or an official uploader execution.',
    'proof_compiler_calls': 0, 'network_calls': 0, 'git_ref_actions': 0,
}
(HERE / 'source04_focused_checks.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report))
