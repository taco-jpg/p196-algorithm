from pathlib import Path
import base64
import hashlib
import http.client
import importlib.util
import json
import socket
import ssl
import subprocess
import tempfile
import urllib.error

ROOT = Path('/workspace/scratch/41adaf5a294f/loop_cut_transport_repair1_source_0001')
SOURCE = ROOT / 'restore_inputs.py'
EXPECTED = '3d895614be463aa2f49d727b241dc348e81a0e63259f6f125b3f5ee0e99002f1'
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == EXPECTED
network_calls = 0
process_calls = 0
def forbid_network(*args, **kwargs):
    global network_calls
    network_calls += 1
    raise AssertionError('Real network disabled in mock checks')
def forbid_process(*args, **kwargs):
    global process_calls
    process_calls += 1
    raise AssertionError('All subprocesses disabled in mock checks')
socket.create_connection = forbid_network
socket.socket.connect = forbid_network
subprocess.run = forbid_process
subprocess.Popen = forbid_process
spec = importlib.util.spec_from_file_location('loop_cut_transport_mock_subject', SOURCE)
subject = importlib.util.module_from_spec(spec)
spec.loader.exec_module(subject)
assert subject.__name__ != '__main__'
for name in ('download_artifacts', 'restore_runtime', 'restore_inputs'):
    setattr(subject.Restorer, name, forbid_process)
subject.main = forbid_process

CONTENT = b'PAYLOAD_BODY_MUST_NOT_BE_LOGGED'
TOKEN = 'MOCK_TOKEN_MUST_NOT_BE_LOGGED'
BLOB = 'a' * 40
ROW = {'repository': 'taco-jpg/p196-algorithm', 'blob': BLOB,
       'sha256': hashlib.sha256(CONTENT).hexdigest(), 'bytes': len(CONTENT)}
URL = 'https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/' + BLOB
BODY = json.dumps({'sha': BLOB, 'size': len(CONTENT), 'encoding': 'base64',
                   'content': base64.b64encode(CONTENT).decode()}).encode()
class Response:
    def __init__(self, item):
        self.item = item
    def __enter__(self):
        return self
    def __exit__(self, *args):
        return False
    def read(self, limit):
        assert limit == 4 * ((len(CONTENT) + 2) // 3) + (1 << 20) + 1
        if isinstance(self.item, BaseException):
            raise self.item
        return self.item[:limit]
class Opener:
    def __init__(self, items):
        self.items = list(items)
        self.calls = []
    def open(self, request, timeout):
        assert request.full_url == URL
        assert request.get_header('Authorization') == 'Bearer ' + TOKEN
        assert request.get_header('Accept') == 'application/vnd.github+json'
        assert request.get_header('X-github-api-version') == '2022-11-28'
        assert timeout == 60
        if self.calls:
            assert request is self.calls[0]
        self.calls.append(request)
        assert self.items, 'No request beyond frozen mock sequence'
        item = self.items.pop(0)
        if isinstance(item, BaseException):
            raise item
        if isinstance(item, tuple):
            assert item[0] == 'read_error'
            return Response(item[1])
        return Response(item)

results = []
def case(name, items, expected_calls, expected_delays, expected_error=None, cache=False):
    with tempfile.TemporaryDirectory(prefix='mock_', dir=ROOT) as directory:
        folder = Path(directory)
        instance = object.__new__(subject.Restorer)
        instance.cache = folder / 'content_cache'
        instance.cache.mkdir()
        instance.token = TOKEN
        instance.opener = Opener(items)
        instance.last_git_blob_transport = None
        instance.blob_transport_trace = folder / 'git_blob_transport_attempts.jsonl'
        instance.blob_transport_trace.touch(exist_ok=False)
        delays = []
        subject.time.sleep = delays.append
        if cache:
            (instance.cache / ('blob-' + ROW['sha256'])).write_bytes(CONTENT)
        observed_error = None
        try:
            path = instance.blob(dict(ROW))
            assert path.read_bytes() == CONTENT
        except Exception as error:
            observed_error = error
        if expected_error is None:
            assert observed_error is None, (name, type(observed_error).__name__)
        else:
            assert isinstance(observed_error, expected_error), (name, type(observed_error).__name__)
        assert len(instance.opener.calls) == expected_calls, name
        assert delays == expected_delays, name
        trace = instance.blob_transport_trace.read_text()
        assert TOKEN not in trace and URL not in trace and CONTENT.decode() not in trace
        assert 'ERROR_TEXT_MUST_NOT_BE_LOGGED' not in trace
        events = [json.loads(line) for line in trace.splitlines()]
        assert len(events) == expected_calls
        assert all(event['git_blob'] == BLOB and event['expected_sha256'] == ROW['sha256']
                   and event['expected_bytes'] == len(CONTENT) for event in events)
        assert [event['event']['attempt'] for event in events] == list(range(1, expected_calls + 1))
        if isinstance(observed_error, urllib.error.HTTPError):
            assert expected_calls == 1 and not events[0]['event']['will_retry']
            assert events[0]['event']['http_status'] == observed_error.code
        if expected_error is not None:
            assert not (instance.cache / ('blob-' + ROW['sha256'])).exists()
        results.append({'case': name, 'fake_get_attempts': expected_calls,
                        'simulated_backoff_seconds': delays,
                        'observed_error_class': type(observed_error).__name__ if observed_error else None,
                        'passed': True, 'real_network_calls': 0, 'proof_calls': 0})

case('immediate exact payload', [BODY], 1, [])
case('RemoteDisconnected then exact payload',
     [http.client.RemoteDisconnected('ERROR_TEXT_MUST_NOT_BE_LOGGED'), BODY], 2, [1])
case('nested connection resets then exact payload',
     [urllib.error.URLError(ConnectionResetError('ERROR_TEXT_MUST_NOT_BE_LOGGED')),
      urllib.error.URLError(ConnectionResetError('ERROR_TEXT_MUST_NOT_BE_LOGGED')), BODY], 3, [1, 2])
case('body-read disconnect then exact payload',
     [('read_error', http.client.RemoteDisconnected('ERROR_TEXT_MUST_NOT_BE_LOGGED')), BODY], 2, [1])
case('three timeout failures stop',
     [TimeoutError('ERROR_TEXT_MUST_NOT_BE_LOGGED') for _ in range(3)], 3, [1, 2], TimeoutError)
for status in (401, 403, 429, 503):
    case('HTTP ' + str(status) + ' never retries',
         [urllib.error.HTTPError(URL, status, 'ERROR_TEXT_MUST_NOT_BE_LOGGED', {}, None)],
         1, [], urllib.error.HTTPError)
case('certificate failure never retries',
     [urllib.error.URLError(ssl.SSLCertVerificationError('ERROR_TEXT_MUST_NOT_BE_LOGGED'))],
     1, [], urllib.error.URLError)
case('unclassified URL error never retries',
     [urllib.error.URLError('ERROR_TEXT_MUST_NOT_BE_LOGGED')], 1, [], urllib.error.URLError)
case('JSON parse failure never retries', [b'not JSON'], 1, [], json.JSONDecodeError)
bad_hash = json.dumps({'sha': BLOB, 'size': len(CONTENT), 'encoding': 'base64',
                      'content': base64.b64encode(b'x' * len(CONTENT)).decode()}).encode()
case('payload digest failure never retries', [bad_hash], 1, [], RuntimeError)
bad_identity = json.dumps({'sha': 'b' * 40, 'size': len(CONTENT), 'encoding': 'base64',
                          'content': base64.b64encode(CONTENT).decode()}).encode()
case('Git identity failure never retries', [bad_identity], 1, [], RuntimeError)
bound = 4 * ((len(CONTENT) + 2) // 3) + (1 << 20)
case('oversized response never retries', [b'x' * (bound + 1)], 1, [], RuntimeError)
case('exact completed cache hit makes no request', [], 0, [], cache=True)
assert network_calls == process_calls == 0
receipt = {
    'schema': 'p196-loop-cut-transport-repair-offline-mock-checks-v1',
    'status': 'PASS_OFFLINE_FIXED_BLOB_TRANSPORT_MOCKS_ONLY',
    'subject_sha256': EXPECTED, 'source_imports': 1,
    'mock_blob_method_invocations': len(results), 'cases': results,
    'fake_get_calls': sum(row['fake_get_attempts'] for row in results),
    'real_network_calls': network_calls, 'subprocess_calls': process_calls,
    'runtime_restoration_calls': 0, 'compiler_calls': 0, 'proof_calls': 0,
}
raw = (json.dumps(receipt, indent=2) + '\n').encode()
with (ROOT / 'offline_mock_checks.json').open('xb') as handle:
    handle.write(raw)
print(json.dumps({'status': receipt['status'], 'cases': len(results),
                  'fake_get_calls': receipt['fake_get_calls'],
                  'receipt_sha256': hashlib.sha256(raw).hexdigest(),
                  'real_network_calls': 0, 'proof_calls': 0}, indent=2))
