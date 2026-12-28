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
import urllib.request
import urllib.error
import http.client
import time
import zipfile
import gzip

sys.dont_write_bytecode = True
ROOT = Path('/workspace/scratch/41adaf5a294f')
STATE = ROOT / 'uniform_profile_arithmetic_data_0001/first_compile/hosted_first_compile'
REPOSITORY = 'taco-jpg/p196-algorithm'
REQUIREMENTS_SHA = 'a65bbf8bf33785e873c80b1510e4c4f61ef093ef7c8d58a1c26f99220ef9c843'
CHECKOUT_INDEX_SHA = '8c02e393a3401233a8e438a205b0d68c9145bed64a1d0bcdfa634808f93369f6'
CHECKOUT_INDEX_BYTES = 7554
CHECKOUT_TREE = '15aa7d7864701157afc1b46e02963ee5cc7c131d'
ORIGINAL_REQUIREMENTS_SHA = 'a65bbf8bf33785e873c80b1510e4c4f61ef093ef7c8d58a1c26f99220ef9c843'
DOWNLOADER_SHA = '849c5af056ea3109434e10fc860ef4ce307191a27b0fc57034136f3a75a3955a'
RUNTIME_RESTORER_SHA = '2f981499b888b7aa2e7ba33260f1bd1dc626c5e4688132e196874bc72ee4377b'
SDK = ROOT / 'anchored_successor_normalization/toolchain/lean-4.19.0-linux'
CHECKER = ROOT / 'anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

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
        self.zip_handles = {}
        self.ordered_part_receipts = []
        self.runtime_paths = {}
        self.last_git_blob_transport = None
        self.blob_transport_trace = STATE / 'git_blob_transport_attempts.log'
        with self.blob_transport_trace.open('x'):
            pass

    def bind_checkout_inputs(self):
        index_path = checked(self.package / 'checkout_payload_index.json',
                             CHECKOUT_INDEX_SHA, CHECKOUT_INDEX_BYTES)
        index = json.loads(index_path.read_bytes())
        need(index['schema'] == 'p196-uniform-profile-arithmetic-data-0001-first-compile-checkout-payload-index-v1' and
             index['repository'] == REPOSITORY and index['relative_directory'] == 'checkout_payloads' and
             index['git_tree'] == CHECKOUT_TREE and
             index['origin_requirements']['sha256'] == ORIGINAL_REQUIREMENTS_SHA,
             'Exact original checkout payload index')
        need(type(index['entries']) is list and len(index['entries']) == 36,
             'Exact bounded checkout entry list')
        expected = {}

        def include(row):
            need(row.get('repository') == REPOSITORY and
                 re.fullmatch('[0-9a-f]{40}', row['blob']) is not None and
                 re.fullmatch('[0-9a-f]{64}', row['sha256']) is not None and
                 type(row['bytes']) is int and 0 <= row['bytes'] <= 1048576,
                 'Original repository payload descriptor')
            item = {'sha256': row['sha256'], 'git_blob': row['blob'], 'bytes': row['bytes']}
            need(row['sha256'] not in expected or expected[row['sha256']] == item,
                 'Consistent repeated original payload')
            expected[row['sha256']] = item

        for row in self.requirements['contents'].values():
            if row['kind'] == 'git_blob':
                include(row)
            elif row['kind'] in {'gzip_decode', 'zip_member', 'base64_zip_member'}:
                include(row['carrier'])
            elif row['kind'] == 'ordered_git_parts':
                for part in row['parts']:
                    include(part)
        actual = {}
        for row in index['entries']:
            need(type(row) is dict and set(row) == {'sha256', 'git_blob', 'bytes'} and
                 re.fullmatch('[0-9a-f]{64}', row['sha256']) is not None and
                 re.fullmatch('[0-9a-f]{40}', row['git_blob']) is not None and
                 type(row['bytes']) is int and 0 <= row['bytes'] <= 1048576 and
                 row['sha256'] not in actual,
                 'Unique canonical checkout payload descriptor')
            actual[row['sha256']] = row
        need(actual == expected and len(actual) == index['entry_count'] == 36 and
             sum(row['bytes'] for row in actual.values()) == index['total_payload_bytes'] == 15353927 and
             max(row['bytes'] for row in actual.values()) == index['maximum_payload_bytes'] == 1048576,
             'Checkout bundle equals every original Git payload and nested carrier')
        self.checkout_payloads = actual
        self.checkout_root = self.package / 'checkout_payloads'
        need(self.checkout_root.is_dir() and not self.checkout_root.is_symlink(),
             'Regular immutable checkout payload directory')

    def blob(self, row):
        need(row.get('repository') == REPOSITORY, 'Exact repository')
        need(re.fullmatch('[0-9a-f]{40}', row['blob']) is not None and
             re.fullmatch('[0-9a-f]{64}', row['sha256']) is not None and
             type(row['bytes']) is int and 0 <= row['bytes'] <= 1048576,
             'Exact bounded original Git payload identity')
        expected = {'sha256': row['sha256'], 'git_blob': row['blob'], 'bytes': row['bytes']}
        need(self.checkout_payloads.get(row['sha256']) == expected,
             'Requested original descriptor belongs to pinned checkout bundle')
        path = self.cache / ('blob-' + row['sha256'])
        if path.exists():
            return checked(path, row['sha256'], row['bytes'])
        need(not path.is_symlink(), 'No dangling payload cache symlink')
        partial = path.with_name(path.name + '.partial')
        need(not partial.exists() and not partial.is_symlink(), 'Fresh bounded payload copy')
        context = {
            'role': 'PINNED_CHECKOUT_GIT_BLOB_COPY',
            'repository': REPOSITORY,
            'git_blob': row['blob'],
            'expected_sha256': row['sha256'],
            'expected_bytes': row['bytes'],
            'checkout_path': 'checkout_payloads/' + row['sha256'],
            'checkout_payload_index_sha256': CHECKOUT_INDEX_SHA,
            'maximum_attempts': 1,
            'http_requests': 0,
            'network_fallback': False,
            'attempts': [],
        }
        self.last_git_blob_transport = context

        def record(outcome, error=None):
            event = {'attempt': 1, 'outcome': outcome,
                     'error_class': type(error).__name__ if error is not None else None,
                     'http_status': None, 'will_retry': False}
            context['attempts'].append(event)
            need(len(context['attempts']) == 1, 'One local payload copy attempt')
            need(self.blob_transport_trace.is_file() and not self.blob_transport_trace.is_symlink(),
                 'Regular owned transport trace')
            entry = {key: value for key, value in context.items() if key != 'attempts'}
            entry['event'] = event
            with self.blob_transport_trace.open('a') as stream:
                json.dump(entry, stream, separators=(',', ':'))
                stream.write('\n')
                stream.flush()
                os.fsync(stream.fileno())

        try:
            directory_fd = os.open(self.checkout_root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
            try:
                source_fd = os.open(row['sha256'], os.O_RDONLY | os.O_NOFOLLOW, dir_fd=directory_fd)
            finally:
                os.close(directory_fd)
            with os.fdopen(source_fd, 'rb') as incoming:
                source_stat = os.fstat(incoming.fileno())
                need(stat.S_ISREG(source_stat.st_mode) and source_stat.st_size == row['bytes'],
                     'Exact regular checkout file without symlinks')
                h = hashlib.sha256()
                git_h = hashlib.sha1(('blob ' + str(row['bytes']) + '\x00').encode('ascii'))
                count = 0
                with partial.open('xb') as outgoing:
                    while True:
                        chunk = incoming.read(min(1 << 20, row['bytes'] - count + 1))
                        if not chunk:
                            break
                        count += len(chunk)
                        need(count <= row['bytes'], 'Checkout file exceeds exact size')
                        h.update(chunk)
                        git_h.update(chunk)
                        outgoing.write(chunk)
                    outgoing.flush()
                    os.fsync(outgoing.fileno())
                need(count == row['bytes'] and h.hexdigest() == row['sha256'] and
                     git_h.hexdigest() == row['blob'],
                     'Exact original checkout bytes and Git blob identity')
            os.link(partial, path)
            partial.unlink()
            checked(path, row['sha256'], row['bytes'])
        except BaseException as error:
            record('LOCAL_PAYLOAD_COPY_FAILED', error=error)
            raise
        record('CHECKOUT_PAYLOAD_MATCH')
        return path

    def ordered_git_parts(self, row, path):
        need(row['kind'] == 'ordered_git_parts' and row['repository'] == REPOSITORY and
             row['parts_commit'] == 'a71849bbcf38959f1684421043c412dc8089819e' and
             row['parts_tree'] == '80cf79a088e8bd0123959c9e9355fa5f564384b0' and
             row['direct_whole_git_blob'] is None and
             row['whole_git_blob_is_separately_uploaded'] is False and
             row['bytes'] == 13916232 and row['maximum_object_bytes'] == (16 << 20) and
             row['bytes'] <= row['maximum_object_bytes'] and
             row['sha256'] == '7ceb4dc8f0fd05425d9183e3f37bfb2e123d2242f0d20fb19b64d3a930b07206' and
             row['computed_git_blob'] == '3f0bbaea0e2dd5a364bb9fc6fbaf930dcf9d19ef' and
             row['part_count'] == 14 and row['maximum_part_bytes'] == (1 << 20) and
             type(row['parts']) is list and len(row['parts']) == 14,
             'Only the exact accepted Uniform ordered-part object')
        partial = path.with_name(path.name + '.parts.partial')
        need(not path.exists() and not path.is_symlink() and
             not partial.exists() and not partial.is_symlink(), 'Fresh ordered-part join')
        whole_sha = hashlib.sha256()
        whole_git = hashlib.sha1(('blob ' + str(row['bytes']) + '\x00').encode('ascii'))
        offset, part_receipts = 0, []
        with partial.open('xb') as outgoing:
            for index, part in enumerate(row['parts'], 1):
                expected_size = (1 << 20) if index < 14 else 284744
                need(part['kind'] == 'git_blob' and part['repository'] == REPOSITORY and
                     type(part['index']) is int and part['index'] == index and
                     type(part['offset']) is int and part['offset'] == offset and
                     type(part['bytes']) is int and part['bytes'] == expected_size and
                     0 < part['bytes'] <= row['maximum_part_bytes'] and
                     part['path'] == 'role_parts/compiler_stage_object/part_' +
                         str(index).zfill(6) + '.bin' and
                     re.fullmatch('[0-9a-f]{64}', part['sha256']) is not None and
                     re.fullmatch('[0-9a-f]{40}', part['blob']) is not None,
                     'Exact ordered, contiguous and bounded Git part descriptor')
                source = self.blob(part)
                source_fd = os.open(source, os.O_RDONLY | os.O_NOFOLLOW)
                part_sha = hashlib.sha256()
                part_git = hashlib.sha1(('blob ' + str(part['bytes']) + '\x00').encode('ascii'))
                count = 0
                with os.fdopen(source_fd, 'rb') as incoming:
                    observed = os.fstat(incoming.fileno())
                    need(stat.S_ISREG(observed.st_mode) and observed.st_size == part['bytes'],
                         'Verified part remains a regular exact-size file')
                    while True:
                        block = incoming.read(min(1 << 20, part['bytes'] - count + 1))
                        if not block:
                            break
                        count += len(block)
                        need(count <= part['bytes'] and offset + count <= row['bytes'],
                             'Ordered join cannot exceed its exact byte bounds')
                        part_sha.update(block)
                        part_git.update(block)
                        whole_sha.update(block)
                        whole_git.update(block)
                        outgoing.write(block)
                need(count == part['bytes'] and part_sha.hexdigest() == part['sha256'] and
                     part_git.hexdigest() == part['blob'], 'Exact part bytes at join')
                part_receipts.append({'index': index, 'offset': offset, 'bytes': count,
                                      'sha256': part['sha256'], 'git_blob': part['blob']})
                offset += count
            outgoing.flush()
            os.fsync(outgoing.fileno())
        need(offset == row['bytes'] and whole_sha.hexdigest() == row['sha256'] and
             whole_git.hexdigest() == row['computed_git_blob'],
             'Exact concatenated object identity before installation')
        os.link(partial, path)
        partial.unlink()
        self.ordered_part_receipts.append({
            'status': 'EXACT_ACCEPTED_ORDERED_GIT_PARTS_JOIN',
            'parts_commit': row['parts_commit'], 'part_count': len(part_receipts),
            'bytes': offset, 'sha256': row['sha256'],
            'computed_git_blob': row['computed_git_blob'],
            'whole_git_blob_separately_uploaded': False, 'parts': part_receipts,
            'http_requests': 0, 'archive_requests': 0,
            'object_deserializations': 0, 'compiler_calls': 0, 'proof_calls': 0})
        return path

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
        elif kind == 'ordered_git_parts':
            self.ordered_git_parts(row, path)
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
            completed.append(module.download(row, self.artifacts, self.token))
        dump(STATE / 'download_receipt.json', {
            'status': 'TWO_DECLARED_ARTIFACTS_MATCH',
            'completed': completed, 'p196_compilations': 0, 'p196_replays': 0})

    def restore_runtime(self):
        source = checked(self.package / 'helpers/restore_runtime_portable.py', RUNTIME_RESTORER_SHA)
        row = next(x for x in self.requirements['artifacts'] if x['artifact_id'] == 17786433755)
        destination = ROOT / 'uniform_profile_arithmetic_data_0001/first_compile/hosted_runtime'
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
        need(len(rows) == len({x['path'] for x in rows}) == int('38') and len(contents) == int('38'), 'Exact original boundary counts')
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
        need(len(self.ordered_part_receipts) == 1, 'Exactly one accepted dependency object joined from parts')
        dump(STATE / 'restored_inputs.json', {
            'schema': 'p196-hosted-rolling-pair-residue-memory-0001-restored-inputs-v1',
            'status': 'EXACT_ALL_ACCEPTED_PRIOR_PATHS_RESTORED',
            'requirements_sha256': REQUIREMENTS_SHA, 'source_object_import_pairs': 14,
            'restored_files': observed, 'original_source_or_proof_recomputed': False,
            'original_bytes_recompiled': False, 'ordered_part_object_bytes_joined': True,
            'ordered_part_objects': self.ordered_part_receipts,
            'git_blob_transport_maximum_attempts': 1,
            'git_blob_transport_http_requests': 0,
            'checkout_payload_index_sha256': CHECKOUT_INDEX_SHA,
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
    need(requirements['workspace_root'] == str(ROOT) and requirements['required_paths'] == int('38') and
         requirements['accepted_dependencies'] == 14 and requirements['target_closure'] == 15,
         'Exact prepared scope')
    need(requirements['status'] == 'BOUND_EXACT_ACCEPTED_CORE_AND_UNIFORM_FULL_INPUTS' and
         requirements['source_api_review_pending'] is False,
         'Genuine source/API-bound restoration inputs required')
    token = os.environ.get('GH_TOKEN', '')
    need(token and os.environ.get('GITHUB_REPOSITORY') == REPOSITORY and os.environ.get('GITHUB_ACTIONS') == 'true',
         'Isolated owning repository Actions context')
    need(STATE.is_dir() and not (STATE / 'restoration_started.json').exists(), 'One restoration attempt')
    dump(STATE / 'restoration_started.json', {'status': 'RESTORATION_RUNNING', 'requirements_sha256': REQUIREMENTS_SHA,
         'p196_compilations': 0, 'p196_replays': 0})
    restorer = Restorer(package, requirements, token)
    try:
        restorer.bind_checkout_inputs()
        restorer.download_artifacts()
        restorer.restore_runtime()
        restorer.restore_inputs()
    except BaseException as error:
        dump(STATE / 'restoration_failure.json', {'status': 'RESTORATION_INCOMPLETE',
             'error_class': type(error).__name__,
             'last_git_blob_transport': restorer.last_git_blob_transport,
             'git_blob_transport_log': 'git_blob_transport_attempts.log',
             'git_blob_transport_maximum_attempts': 1,
            'git_blob_transport_http_requests': 0,
            'checkout_payload_index_sha256': CHECKOUT_INDEX_SHA,
             'git_blob_transport_http_retries': 0,
             'p196_compilations': 0, 'p196_replays': 0})
        raise RuntimeError('Restoration incomplete; retained receipts identify the completed boundary') from None
    finally:
        for handle in restorer.zip_handles.values():
            handle.close()

if __name__ == '__main__':
    main()
