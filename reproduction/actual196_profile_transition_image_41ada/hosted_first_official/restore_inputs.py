#!/usr/bin/env python3
"""Restore exact prior bytes in an isolated hosted workspace; never run a P196 proof."""
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import urllib.error
import http.client
import time
import urllib.request
import zipfile
import gzip

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/41adaf5a294f')
STATE = ROOT / 'profile_transition_image/first_compile/hosted_first_official'
REPOSITORY = 'taco-jpg/p196-algorithm'
REQUIREMENTS_SHA = 'a598781a8850b928bacaa4366f14987bc0f3c18cee720f1bedfc3ab7ee0aa84c'
DOWNLOADER_SHA = '849c5af056ea3109434e10fc860ef4ce307191a27b0fc57034136f3a75a3955a'
RUNTIME_RESTORER_SHA = '2f981499b888b7aa2e7ba33260f1bd1dc626c5e4688132e196874bc72ee4377b'
SDK = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux'
CHECKER = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'

class OwnedCheckError(RuntimeError):
    pass

def need(ok, message):
    if not ok:
        raise OwnedCheckError(message)

def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def checked(path, pin, size=None):
    need(path.is_file() and not path.is_symlink(), 'Expected regular pinned file')
    need(size is None or path.stat().st_size == size, 'Pinned file size')
    need(digest(path) == pin, 'Pinned file digest')
    return path

def dump(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x') as stream:
        json.dump(value, stream, indent=2)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())

def safe_name(name):
    value = PurePosixPath(name)
    need(not value.is_absolute() and '..' not in value.parts and '\\' not in name and value.parts,
         'Archive member is a safe relative name')
    need(value.as_posix() == name.rstrip('/'), 'Canonical archive member name')
    return value


def safe_failure_details(error, role):
    result = {}
    if type(error) is OwnedCheckError:
        message = error.args[0] if len(error.args) == 1 else None
        if type(message) is str and len(message) <= 192 and re.fullmatch(r'[A-Za-z0-9 _.,;:()/-]+', message):
            result['owned_check_message'] = message
    if isinstance(error, urllib.error.HTTPError) and role in ('source_bound_git_blob', 'reviewed_artifact_download'):
        status = error.code
        if type(status) is int and 100 <= status <= 599:
            selected, omitted = {}, []
            for name in ('x-ratelimit-limit', 'x-ratelimit-remaining', 'x-ratelimit-used', 'x-ratelimit-reset', 'retry-after'):
                values = error.headers.get_all(name, []) if error.headers is not None else []
                if len(values) == 1 and type(values[0]) is str and re.fullmatch(r'[0-9]{1,20}', values[0]):
                    selected[name] = {'raw_decimal': values[0]}
                else:
                    omitted.append(name)
            result['http_failure'] = {'role': role, 'http_status': status, 'numeric_headers': selected,
                                      'headers_absent_or_rejected': omitted, 'additional_requests': 0,
                                      'automatic_retries': 0, 'diagnostic_response_body_reads': 0}
    return result

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Restorer:
    def __init__(self, package, requirements, token):
        self.package = package
        self.requirements = requirements
        self.token = token
        self.cache = STATE / 'content_cache'
        self.artifacts = STATE / 'original_artifacts'
        self.cache.mkdir()
        self.artifacts.mkdir()
        self.opener = urllib.request.build_opener(NoRedirect)
        self.zip_handles = {}
        self.runtime_paths = {}
        self.http_role = None
        self.last_git_blob_transport = None
        self.blob_transport_trace = STATE / 'git_blob_transport_attempts.log'
        with self.blob_transport_trace.open('x'):
            pass

    def blob_response(self, request, bound, row):
        context = {
            'role': 'PINNED_GIT_BLOB_GET',
            'repository': REPOSITORY,
            'git_blob': row['blob'],
            'expected_sha256': row['sha256'],
            'expected_bytes': row['bytes'],
            'maximum_attempts': 3,
            'request_timeout_seconds': 60,
            'attempts': [],
        }
        self.last_git_blob_transport = context

        def record(attempt, outcome, error=None, cause=None, http_status=None, retry=False):
            need(type(http_status) is int and 100 <= http_status <= 599 or http_status is None,
                 'Nonsecret numeric HTTP status only')
            event = {
                'attempt': attempt,
                'outcome': outcome,
                'error_class': type(error).__name__ if error is not None else None,
                'connection_error_class': type(cause).__name__ if cause is not None else None,
                'http_status': http_status,
                'will_retry': retry,
                'backoff_seconds': attempt if retry else 0,
            }
            context['attempts'].append(event)
            need(len(context['attempts']) <= 3, 'At most three transport attempts per Git blob')
            need(self.blob_transport_trace.is_file() and not self.blob_transport_trace.is_symlink(),
                 'Regular owned transport trace')
            entry = {key: value for key, value in context.items() if key != 'attempts'}
            entry['event'] = event
            with self.blob_transport_trace.open('a') as stream:
                json.dump(entry, stream, separators=(',', ':'))
                stream.write('\n')
                stream.flush()
                os.fsync(stream.fileno())

        for attempt in range(1, 4):
            try:
                with self.opener.open(request, timeout=60) as response:
                    raw = response.read(bound + 1)
            except urllib.error.HTTPError as error:
                record(attempt, 'HTTP_ERROR_NOT_RETRIED', error=error, http_status=error.code)
                raise
            except Exception as error:
                cause = error.reason if isinstance(error, urllib.error.URLError) else error
                connection_failure = isinstance(
                    cause, (http.client.RemoteDisconnected, ConnectionError, TimeoutError))
                retry = connection_failure and attempt < 3
                record(attempt, 'CONNECTION_FAILURE' if connection_failure else 'NONRETRYABLE_ERROR',
                       error=error, cause=cause, retry=retry)
                if not retry:
                    raise
                time.sleep(attempt)
            else:
                record(attempt, 'BOUNDED_RESPONSE_READ')
                return raw
        raise RuntimeError('Exhausted bounded Git-blob transport attempts')

    def blob(self, row):
        need(row.get('repository') == REPOSITORY, 'Exact repository')
        need(re.fullmatch('[0-9a-f]{40}', row['blob']) is not None, 'Full Git blob identity')
        need(type(row['bytes']) is int and row['bytes'] >= 0, 'Exact integer size')
        path = self.cache / ('blob-' + row['sha256'])
        if path.exists():
            return checked(path, row['sha256'], row['bytes'])
        request = urllib.request.Request(
            'https://api.github.com/repos/' + REPOSITORY + '/git/blobs/' + row['blob'],
            headers={'Authorization': 'Bearer ' + self.token,
                     'Accept': 'application/vnd.github+json',
                     'X-GitHub-Api-Version': '2022-11-28'})
        bound = 4 * ((row['bytes'] + 2) // 3) + (1 << 20)
        self.http_role = 'source_bound_git_blob'
        raw = self.blob_response(request, bound, row)
        self.http_role = None
        need(len(raw) <= bound, 'Bounded Git response')
        data = json.loads(raw)
        need(data['sha'] == row['blob'] and data['size'] == row['bytes'] and data['encoding'] == 'base64',
             'Exact Git response identity')
        decoded = base64.b64decode(''.join(data['content'].split()), validate=True)
        need(len(decoded) == row['bytes'] and hashlib.sha256(decoded).hexdigest() == row['sha256'],
             'Exact Git payload')
        with path.open('xb') as stream:
            stream.write(decoded)
        return checked(path, row['sha256'], row['bytes'])

    def stream_file(self, stream, row, path):
        partial = path.with_name(path.name + '.partial')
        need(not path.exists() and not partial.exists(), 'Fresh decoded payload')
        h = hashlib.sha256()
        count = 0
        with partial.open('xb') as outgoing:
            while True:
                block = stream.read(1 << 20)
                if not block:
                    break
                count += len(block)
                need(count <= row['bytes'], 'Decoded payload exceeds exact size')
                h.update(block)
                outgoing.write(block)
            outgoing.flush()
            os.fsync(outgoing.fileno())
        need(count == row['bytes'] and h.hexdigest() == row['sha256'], 'Exact decoded payload')
        partial.rename(path)
        return path

    def zip_handle(self, path):
        key = str(path)
        if key not in self.zip_handles:
            z = zipfile.ZipFile(path)
            infos = z.infolist()
            names = [x.filename for x in infos]
            need(len(names) == len(set(names)), 'No ambiguous ZIP member names')
            for info in infos:
                safe_name(info.filename)
                need(not stat.S_ISLNK(info.external_attr >> 16), 'No ZIP symlinks')
            self.zip_handles[key] = z
        return self.zip_handles[key]

    def zip_member(self, archive, member, row, path):
        safe_name(member)
        z = self.zip_handle(archive)
        info = z.getinfo(member)
        need(not info.is_dir() and info.file_size == row['bytes'], 'Exact archive member size')
        with z.open(info) as source:
            return self.stream_file(source, row, path)

    def payload(self, row):
        need(re.fullmatch('[0-9a-f]{64}', row['sha256']) is not None and
             type(row['bytes']) is int and row['bytes'] >= 0, 'Exact payload identity')
        path = self.cache / row['sha256']
        if path.exists():
            return checked(path, row['sha256'], row['bytes'])
        kind = row['kind']
        if kind == 'git_blob':
            source = self.blob(row)
            os.link(source, path)
        elif kind == 'runtime_manifest_field':
            need(row['field'] in self.runtime_paths, 'Pinned runtime field')
            source = self.runtime_paths[row['field']]
            checked(source, row['sha256'], row['bytes'])
            os.link(source, path)
        elif kind == 'artifact_member':
            artifact = next(x for x in self.requirements['artifacts'] if x['artifact_id'] == row['artifact_id'])
            need(artifact['sha256'] == row['artifact_sha256'], 'Original artifact identity')
            archive = checked(self.artifacts / artifact['file_name'], artifact['sha256'], artifact['bytes'])
            if 'member_relative_to_manifest' in row:
                z = self.zip_handle(archive)
                matches = []
                for info in z.infolist():
                    if PurePosixPath(info.filename).name == row['manifest_name'] and not info.is_dir():
                        with z.open(info) as stream:
                            raw = stream.read()
                        if hashlib.sha256(raw).hexdigest() == row['manifest_sha256']:
                            matches.append(info.filename)
                need(len(matches) == 1, 'Unique exact accepted import manifest')
                relative = safe_name(row['member_relative_to_manifest'])
                member = (PurePosixPath(matches[0]).parent / relative).as_posix()
            else:
                member = row['member']
            self.zip_member(archive, member, row, path)
        elif kind == 'gzip_decode':
            carrier = self.blob(row['carrier'])
            with gzip.open(carrier, 'rb') as stream:
                self.stream_file(stream, row, path)
        elif kind in {'zip_member', 'base64_zip_member'}:
            carrier = self.blob(row['carrier'])
            if kind == 'base64_zip_member':
                decoded = self.cache / ('zip-' + row['carrier']['sha256'])
                if not decoded.exists():
                    raw = base64.b64decode(b''.join(carrier.read_bytes().split()), validate=True)
                    with decoded.open('xb') as stream:
                        stream.write(raw)
                carrier = decoded
            self.zip_member(carrier, row['member'], row, path)
        else:
            raise RuntimeError('Unknown frozen locator kind')
        return checked(path, row['sha256'], row['bytes'])

    def download_artifacts(self):
        source = checked(self.package / 'helpers/download_bootstrap_artifacts.py', DOWNLOADER_SHA)
        spec = importlib.util.spec_from_file_location('p196_exact_artifact_download_source', source)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        completed = []
        for row in self.requirements['artifacts']:
            self.http_role = 'reviewed_artifact_download'
            completed.append(module.download(row, self.artifacts, self.token))
            self.http_role = None
        dump(STATE / 'download_receipt.json', {
            'status': 'THREE_ORIGINAL_ARTIFACTS_MATCH',
            'completed': completed, 'p196_compilations': 0, 'p196_replays': 0})

    def restore_runtime(self):
        source = checked(self.package / 'helpers/restore_runtime_portable.py', RUNTIME_RESTORER_SHA)
        row = next(x for x in self.requirements['artifacts'] if x['artifact_id'] == 17786433755)
        destination = ROOT / 'profile_transition_image/first_compile/hosted_official_runtime'
        need(not destination.exists() and not SDK.exists() and not CHECKER.exists(), 'Fresh runtime roots')
        command = [sys.executable, '-B', '-E', str(source), '--artifact',
                   str(self.artifacts / row['file_name']), '--artifact-sha256', row['sha256'],
                   '--destination', str(destination)]
        env = {k: v for k, v in os.environ.items() if k not in {'GH_TOKEN', 'GITHUB_TOKEN', 'PYTHONOPTIMIZE'}}
        with (STATE / 'runtime_restoration.log').open('xb') as log:
            done = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT,
                                  timeout=1200, env=env)
        need(done.returncode == 0, 'Exact runtime-only restoration completed')
        ready_path = destination / 'NATIVE_RUNTIME_READY.json'
        ready = json.loads(ready_path.read_bytes())
        expected = self.requirements['runtime']
        need(ready['status'] == 'READY_PINNED_TOOLS_ONLY' and ready['manifest_sha256'] == expected['manifest_sha256'] and
             ready['bundle_sha256'] == expected['bundle_sha256'] and ready['lean_sha256'] == expected['compiler_sha256'] and
             ready['checker_sha256'] == expected['checker_sha256'] and ready['p196_compilations'] == ready['p196_replays'] == 0,
             'Exact original runtime report')
        manifest_path = checked(destination / 'export_evidence/runtime_manifest.json', expected['manifest_sha256'])
        manifest = json.loads(manifest_path.read_bytes())
        SDK.mkdir(parents=True)
        links = []
        for row in manifest['files']:
            parts = PurePosixPath(row['path']).parts
            if parts[:2] != ('runtime', 'toolchain'):
                continue
            target = SDK.joinpath(*parts[2:])
            source = destination / row['path']
            if row['type'] == 'directory':
                target.mkdir(parents=True, exist_ok=True)
            elif row['type'] == 'file':
                target.parent.mkdir(parents=True, exist_ok=True)
                os.link(source, target)
                need(os.path.samefile(source, target), 'Byte-preserving SDK hardlink')
            else:
                need(row['type'] == 'symlink' and not Path(row['target']).is_absolute(), 'Original SDK symlink')
                links.append((target, row['target']))
        for target, link in links:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(link)
        for target, link in links:
            need(target.resolve(strict=True).is_relative_to(SDK), 'SDK link remains within canonical root')
        CHECKER.parent.mkdir(parents=True)
        source = Path(ready['checker'])
        need(source.is_relative_to(destination), 'Original runtime checker path')
        os.link(source, CHECKER)
        checked(SDK / 'bin/lean', expected['compiler_sha256'])
        checked(CHECKER, expected['checker_sha256'])
        self.runtime_paths = {'lean_path': SDK / 'bin/lean', 'checker_path': CHECKER}
        dump(STATE / 'runtime_layout_receipt.json', {
            'status': 'EXACT_CANONICAL_RUNTIME_HARDLINKS',
            'original_ready_sha256': digest(ready_path), 'manifest_sha256': expected['manifest_sha256'],
            'compiler_sha256': expected['compiler_sha256'], 'checker_sha256': expected['checker_sha256'],
            'tool_probes_from_original_restorer': ready['tool_probes'],
            'p196_compilations': 0, 'p196_replays': 0})

    def restore_inputs(self):
        rows = self.requirements['destinations']
        contents = self.requirements['contents']
        need(len(rows) == len({x['path'] for x in rows}) == 1823 and len(contents) == 974, 'Exact original boundary counts')
        observed = {}
        for row in rows:
            target = Path(row['path'])
            need(target.is_absolute() and target.is_relative_to(ROOT) and '..' not in target.parts,
                 'Exact original workspace destination')
            item = contents[row['content_key']]
            need(row['sha256'] == item['sha256'] == row['content_key'] and row['bytes'] == item['bytes'],
                 'Destination-to-content binding')
            source = self.payload(item)
            target.parent.mkdir(parents=True, exist_ok=True)
            need(target.parent.resolve().is_relative_to(ROOT), 'Destination parent stays within workspace')
            if target.exists():
                checked(target, row['sha256'], row['bytes'])
            else:
                need(not target.is_symlink(), 'No dangling destination symlink')
                os.link(source, target)
            checked(target, row['sha256'], row['bytes'])
            observed[row['path']] = row['sha256']
        dump(STATE / 'restored_inputs.json', {
            'schema': 'p196-hosted-transition-image-official-restored-inputs-v1',
            'status': 'EXACT_1823_SOURCE_BOUND_INPUTS_RESTORED',
            'requirements_sha256': REQUIREMENTS_SHA, 'source_object_import_pairs': 83,
            'restored_files': observed, 'original_bytes_reconstructed_or_recompiled': False,
            'original_protected_paths': 1566, 'actual_compile_protected_paths': 1567,
            'compiled_target_restored_without_recompile': True,
            'git_blob_transport_maximum_attempts': 3,
            'git_blob_transport_http_retries': 0,
            'git_blob_transport_log_sha256': digest(self.blob_transport_trace),
            'git_blob_transport_log_bytes': self.blob_transport_trace.stat().st_size,
            'p196_compilations': 0, 'p196_replays': 0})

def main():
    need(__debug__ and sys.flags.optimize == 0, 'Python assertions enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=Path, required=True)
    args = parser.parse_args()
    package = args.package.resolve()
    checked(package / 'requirements.json', REQUIREMENTS_SHA)
    requirements = json.loads((package / 'requirements.json').read_bytes())
    need(requirements['workspace_root'] == str(ROOT) and requirements['required_paths'] == 1823 and
         requirements['accepted_dependencies'] == 83 and requirements['target_closure'] == 84,
         'Exact prepared scope')
    token = os.environ.get('GH_TOKEN', '')
    need(token and os.environ.get('GITHUB_REPOSITORY') == REPOSITORY and os.environ.get('GITHUB_ACTIONS') == 'true',
         'Isolated owning repository Actions context')
    need(STATE.is_dir() and not (STATE / 'restoration_started.json').exists(), 'One restoration attempt')
    dump(STATE / 'restoration_started.json', {'status': 'RESTORATION_RUNNING', 'requirements_sha256': REQUIREMENTS_SHA,
         'p196_compilations': 0, 'p196_replays': 0})
    restorer = Restorer(package, requirements, token)
    try:
        restorer.download_artifacts()
        restorer.restore_runtime()
        restorer.restore_inputs()
        checked(ROOT / 'profile_transition_image/first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json',
                'd797eee0f93d2876068777c0bf9b17033a6596e07553de0e76eb75b5a730b3ca', 3943)
    except BaseException as error:
        dump(STATE / 'restoration_failure.json', {'status': 'RESTORATION_INCOMPLETE',
             'error_class': type(error).__name__, **safe_failure_details(error, restorer.http_role),
             'last_git_blob_transport': restorer.last_git_blob_transport,
             'git_blob_transport_log': 'git_blob_transport_attempts.log',
             'git_blob_transport_maximum_attempts': 3,
             'git_blob_transport_http_retries': 0,
             'p196_compilations': 0, 'p196_replays': 0})
        raise RuntimeError('Restoration incomplete; retained receipts identify the completed boundary') from None
    finally:
        for handle in restorer.zip_handles.values():
            handle.close()

if __name__ == '__main__':
    main()
