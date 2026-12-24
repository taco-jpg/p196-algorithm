#!/usr/bin/env python3
"""Fake-transport and actual prior-artifact guard checks; no network/native calls."""
from pathlib import Path
import hashlib
import json
import os
import signal
import tempfile
import urllib.request

import runtime_reuse as runtime
import runner

HERE = Path(__file__).resolve().parent
ACTUAL = HERE.parent / 'actual_first10_51655127097'
PAYLOAD = b'actual immutable artifact bytes for in-memory control review'


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


class Response:
    def __init__(self, status, chunks, headers=None):
        self.status, self.chunks, self.headers = status, list(chunks), headers or {}
    def __enter__(self):
        return self
    def __exit__(self, *_):
        return False
    def read(self, _):
        value = self.chunks.pop(0) if self.chunks else b''
        if isinstance(value, BaseException):
            raise value
        return value() if callable(value) else value


class Opener:
    def __init__(self, responses):
        self.responses, self.calls = list(responses), []
    def open(self, request, timeout):
        self.calls.append({'url': request.full_url, 'headers': dict(request.header_items()),
                           'timeout': timeout})
        assert self.responses, 'unexpected extra network attempt'
        result = self.responses.pop(0)
        if isinstance(result, BaseException):
            raise result
        return result


class Harness(runtime.ArtifactRuntime):
    def __init__(self, work, responses):
        self.work, self.output = work, work
        self.base = 'https://api.github.com/repos/fixture/fixture'
        self.opener = Opener(responses)
        self.report, self.saved = {'artifacts': {}}, []
        self.spec = {'artifact_id': 123, 'run_id': 456, 'source_commit': 'a' * 40,
                     'run_attempt': 1, 'expected_conclusion': 'success',
                     'zip_sha256': digest(PAYLOAD)}
        self.metadata = {'id': 123, 'expired': False, 'digest': 'sha256:' + digest(PAYLOAD),
                         'size_in_bytes': len(PAYLOAD),
                         'workflow_run': {'id': 456, 'head_sha': 'a' * 40}}
    def api(self, suffix):
        if suffix == '/actions/artifacts/123':
            return self.metadata
        assert suffix == '/actions/runs/456'
        return {'head_sha': 'a' * 40, 'run_attempt': 1, 'conclusion': 'success'}
    def save(self):
        self.saved.append(json.loads(json.dumps(self.report)))


def run_case(name, responses, success, error_text=None):
    previous = signal.getsignal(signal.SIGALRM)
    with tempfile.TemporaryDirectory(prefix='p196-review-transport-') as temporary:
        h = Harness(Path(temporary), responses)
        error = None
        try:
            path = h.download('runtime', h.spec)
        except Exception as caught:
            error = caught
        assert signal.getsignal(signal.SIGALRM) == previous
        assert signal.getitimer(signal.ITIMER_REAL) == (0.0, 0.0)
        if success:
            assert error is None, repr(error)
            assert path.read_bytes() == PAYLOAD
            assert h.report['artifacts']['runtime']['zip_sha256'] == digest(PAYLOAD)
        else:
            assert error is not None, 'expected fail-closed outcome'
            if error_text is not None:
                assert error_text in str(error), str(error)
            assert not h.report['artifacts'], 'failed download cannot become accepted runtime'
        attempts = h.report.get('download_attempts', {}).get('runtime', [])
        assert len(h.opener.calls) <= 3
        assert all(row['status'] != 'RUNNING' for row in attempts)
        return {'case': name, 'passed': True, 'actual_error': repr(error) if error else None,
                'attempt_statuses': [row['status'] for row in attempts],
                'retained_bytes': [row.get('retained_bytes') for row in attempts],
                'requests': h.opener.calls, 'timer_cleared_and_handler_restored': True}


def expire():
    signal.getsignal(signal.SIGALRM)(signal.SIGALRM, None)


def timer_cases():
    previous = signal.getsignal(signal.SIGALRM)
    with tempfile.TemporaryDirectory(prefix='p196-review-timer-') as temporary:
        h = Harness(Path(temporary), [])
        h.api = lambda _: expire()
        try:
            h.download('runtime', h.spec)
        except runtime.TransportDeadline:
            pass
        else:
            raise AssertionError('metadata phase not under deadline')
        assert not h.opener.calls and not h.report['artifacts']
        assert signal.getsignal(signal.SIGALRM) == previous
        assert signal.getitimer(signal.ITIMER_REAL) == (0.0, 0.0)
        h = Harness(Path(temporary), [])
        signal.setitimer(signal.ITIMER_REAL, 10)
        try:
            try:
                h.download('runtime', h.spec)
            except ValueError as error:
                assert 'no inherited transport timer' in str(error)
            else:
                raise AssertionError('active timer unexpectedly replaced')
            assert signal.getitimer(signal.ITIMER_REAL)[0] > 0
            assert signal.getsignal(signal.SIGALRM) == previous
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
    return {'metadata_phase_under_deadline': True, 'deadline_not_retried': True,
            'previous_handler_restored': True, 'active_timer_rejected_and_preserved': True}


def redirect_cases():
    handler = runtime.SafeRedirect()
    request = urllib.request.Request('https://api.github.com/a', headers={
        'Authorization': 'Bearer fixed-review-token', 'Range': 'bytes=4-'})
    other = handler.redirect_request(request, None, 302, 'Found', {}, 'https://example.test/a')
    same = handler.redirect_request(request, None, 302, 'Found', {}, 'https://api.github.com/b')
    assert other.get_header('Authorization') is None
    assert other.get_header('Range') == 'bytes=4-'
    assert same.get_header('Authorization') == 'Bearer fixed-review-token'
    try:
        handler.redirect_request(request, None, 302, 'Found', {}, 'http://example.test/a')
    except ValueError:
        pass
    else:
        raise AssertionError('insecure redirect accepted')
    return {'cross_origin_auth_stripped': True, 'same_origin_auth_retained': True,
            'range_preserved': True, 'non_https_redirect_rejected': True}


def guard_cases():
    pins = json.loads((HERE / 'pins.json').read_text())
    prior_run = json.loads((ACTUAL / 'run-metadata.json').read_text())
    metadata = json.loads((ACTUAL / 'artifact-metadata.json').read_text())
    with tempfile.TemporaryDirectory(prefix='p196-review-guard-') as temporary:
        gate = object.__new__(runner.Gate)
        gate.p, gate.bundle = pins, HERE
        gate.output, gate.report = Path(temporary), {}
        prior_id = pins['zero_native_predecessor']['run_id']
        current_id = 99999999999
        listing = {'total_count': 2, 'workflow_runs': [{'id': prior_id}, {'id': current_id}]}
        def api(suffix):
            if suffix.startswith('/actions/workflows/'):
                return listing
            if suffix == '/actions/runs/' + str(prior_id):
                return prior_run
            if suffix == '/actions/artifacts/' + str(metadata['id']):
                return metadata
            raise AssertionError('unexpected API route: ' + suffix)
        gate.api = api
        old_id, old_attempt = os.environ.get('GITHUB_RUN_ID'), os.environ.get('GITHUB_RUN_ATTEMPT')
        os.environ['GITHUB_RUN_ID'], os.environ['GITHUB_RUN_ATTEMPT'] = str(current_id), '1'
        try:
            gate.first_hosted_run_only()
            assert gate.report['zero_native_predecessor']['native_processes_started'] == 0
            assert (gate.output / 'prior_failure/artifact.zip').read_bytes() == (ACTUAL / 'artifact.zip').read_bytes()
            listing['workflow_runs'].append({'id': 777})
            try:
                gate.first_hosted_run_only()
            except ValueError as error:
                assert 'only the exact documented predecessor' in str(error)
            else:
                raise AssertionError('undocumented prior run accepted')
            listing['workflow_runs'].pop()
            pins['targets'][0]['source']['sha256'] = 'f' * 64
            try:
                gate.first_hosted_run_only()
            except ValueError as error:
                assert 'unchanged failed-before-native proof scope: targets' in str(error)
            else:
                raise AssertionError('changed proof scope accepted')
        finally:
            for name, value in [('GITHUB_RUN_ID', old_id), ('GITHUB_RUN_ATTEMPT', old_attempt)]:
                if value is None:
                    os.environ.pop(name, None)
                else:
                    os.environ[name] = value
    return {'actual_pinned_zip_and_api_metadata_accepted': True,
            'additional_previous_run_rejected': True, 'changed_source_scope_rejected': True,
            'real_api_calls': 0}


def main():
    original_token = os.environ.get('GITHUB_TOKEN')
    os.environ['GITHUB_TOKEN'] = 'fixed-review-token'
    count = len(PAYLOAD)
    try:
        cases = [
            run_case('timeout_then_exact_206_resume', [
                Response(200, [PAYLOAD[:4], TimeoutError('fixture timeout')]),
                Response(206, [PAYLOAD[4:], b''], {'Content-Range': f'bytes 4-{count-1}/{count}'})], True),
            run_case('range_ignored_200_restarts_safely', [
                Response(200, [PAYLOAD[:4], TimeoutError('fixture timeout')]),
                Response(200, [PAYLOAD, b''])], True),
            run_case('short_eof_then_exact_206_resume', [
                Response(200, [PAYLOAD[:4], b'']),
                Response(206, [PAYLOAD[4:], b''], {'Content-Range': f'bytes 4-{count-1}/{count}'})], True),
            run_case('wrong_range_rejected', [
                Response(200, [PAYLOAD[:4], TimeoutError('fixture timeout')]),
                Response(206, [PAYLOAD[4:], b''], {'Content-Range': f'bytes 5-{count-1}/{count}'})], False, 'exact resume range'),
            run_case('digest_mismatch_rejected', [Response(200, [b'x' * count, b''])], False, 'downloaded ZIP digest'),
            run_case('three_transport_failures_bounded', [
                TimeoutError('fixture1'), TimeoutError('fixture2'), TimeoutError('fixture3')], False, 'fixture3'),
            run_case('stream_hard_deadline_not_retried', [
                Response(200, [PAYLOAD[:4], expire])], False, '900-second transport wall deadline'),
        ]
        redirects, timers, guard = redirect_cases(), timer_cases(), guard_cases()
    finally:
        if original_token is None:
            os.environ.pop('GITHUB_TOKEN', None)
        else:
            os.environ['GITHUB_TOKEN'] = original_token
    result = {'schema': 'p196-r60-retry1-fake-transport-control-review-v1',
        'code_sha256': {name: digest((HERE / name).read_bytes()) for name in ['runner.py', 'runtime_reuse.py']},
        'cases': cases, 'redirects': redirects, 'timer_controls': timers, 'actual_prior_guard': guard,
        'native_processes': 0, 'network_requests': 0, 'all_cases_passed': True}
    out = HERE / 'transport_control_review.json'
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'receipt': str(out), 'sha256': digest(out.read_bytes()),
        'cases': len(cases), 'all_cases_passed': True,
        'native_processes': 0, 'network_requests': 0}, indent=2))


if __name__ == '__main__':
    main()
