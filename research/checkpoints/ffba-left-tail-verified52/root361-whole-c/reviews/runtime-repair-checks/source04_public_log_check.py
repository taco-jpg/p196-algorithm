import ast
import contextlib
import io
import json
from pathlib import Path
import re
import tempfile
from types import SimpleNamespace

here = Path(__file__).parent
source = here / 'controller_source04.py'
fixture_secret = 'TEST_ONLY_NOT_A_REAL_CREDENTIAL_4815162342'
fixture_url = 'https://example.invalid/object?signature=TEST_ONLY_QUERY'
summary, saved = {}, {}


def primary_failure():
    raise RuntimeError('primary fixture ' + fixture_secret + ' ' + fixture_url)


def preservation_failure():
    raise RuntimeError('preservation fixture ' + fixture_secret + ' ' + fixture_url)


with tempfile.TemporaryDirectory(prefix='ffba-redacted-log-') as temporary:
    root = Path(temporary)
    scope = {
        'json': json, 're': re,
        'os': SimpleNamespace(environ={'GITHUB_TOKEN': fixture_secret}),
        'signal': SimpleNamespace(SIGTERM=15, SIGINT=2, signal=lambda *args: None),
        'request_stop': lambda *args: None,
        'ACTIVE_PROCESS': None, 'SUMMARY': summary, 'preflight': primary_failure,
        'collect_incomplete_target': lambda exc: None,
        'finish_unentered': lambda reason: None,
        'write_json': lambda key, value: saved.update({key: value.copy() if isinstance(value, dict) else value}),
        'current_summary': lambda: summary.copy(),
        'PUBLICATION_READY': True, 'UPLOADER': root / 'not-executed.js',
        'final_evidence_artifact': preservation_failure,
        'ROOT': root, 'EVIDENCE': root,
        'TARGETS': [None] * 202,
        'OUTCOMES': {str(i): {'status': 'UNENTERED_INFRASTRUCTURE_STOP', 'invocations': 0} for i in range(202)},
        'PASS': 'PASS', 'API_REQUESTS': 8, 'ARTIFACT_HISTORY': [],
        'LAST_CHECKPOINT_COMMIT': None,
    }
    names = {'redact_transport', 'public_exception', 'main'}
    nodes = [node for node in ast.parse(source.read_text()).body
             if isinstance(node, ast.FunctionDef) and node.name in names]
    assert {node.name for node in nodes} == names
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(source), 'exec'), scope)
    captured = io.StringIO()
    with contextlib.redirect_stdout(captured):
        code = scope['main']()
    output = captured.getvalue()
    assert code == 1
    assert fixture_secret not in output
    assert fixture_url not in output
    assert 'TEST_ONLY_QUERY' not in output
    lines = output.splitlines()
    primary = json.loads(lines[0])['controller_exception']
    final = json.loads(lines[1])['final_preservation_error']
    assert primary['redactions'] == 2 and final['redactions'] == 2
    assert primary == summary['exception']
    assert final == summary['final_preservation_error']
    assert json.loads(lines[-1])['unentered'] == 202
    report = {'status': 'PASS_ISOLATED_PUBLIC_EXCEPTION_FIXTURE',
              'controller_exception_matches_saved_redacted_object': True,
              'preservation_exception_matches_saved_redacted_object': True,
              'fixture_credentials_absent': True, 'fixture_query_urls_absent': True,
              'targets_unentered_fixture': 202, 'proof_compiler_calls': 0,
              'network_calls': 0, 'git_ref_actions': 0}
    (here / 'source04_public_log_check.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report))
