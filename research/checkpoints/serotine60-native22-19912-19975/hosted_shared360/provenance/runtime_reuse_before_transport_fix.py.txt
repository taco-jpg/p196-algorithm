import argparse

import hashlib

import json

import os

from pathlib import Path, PurePosixPath

import re

import resource

import shutil

import subprocess

import sys

import time

import urllib.parse

import urllib.request

import zipfile

def require(test, message):
    if not test:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def file_sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def save_json(path, data):
    path = Path(path)
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')
    temporary.replace(path)

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        result = super().redirect_request(request, fp, code, message, headers, newurl)
        if result is not None:
            old_host = urllib.parse.urlsplit(request.full_url).netloc
            new_host = urllib.parse.urlsplit(newurl).netloc
            if old_host != new_host:
                result.remove_header('Authorization')
        return result

class ArtifactRuntime:
    def api(self, suffix):
        request = urllib.request.Request(self.base + suffix, headers={
            'Authorization': 'Bearer ' + os.environ['GITHUB_TOKEN'],
            'Accept': 'application/vnd.github+json',
            'X-GitHub-Api-Version': '2022-11-28',
        })
        with self.opener.open(request, timeout=120) as response:
            return json.load(response)

    def download(self, label, spec):
        metadata = self.api('/actions/artifacts/' + str(spec['artifact_id']))
        require(metadata['id'] == spec['artifact_id'] and not metadata['expired'],
                label + ' artifact identity')
        require(metadata['digest'] == 'sha256:' + spec['zip_sha256'], label + ' API digest')
        require(metadata['workflow_run']['id'] == spec['run_id'] and
                metadata['workflow_run']['head_sha'] == spec['source_commit'],
                label + ' artifact run/source')
        run = self.api('/actions/runs/' + str(spec['run_id']))
        require(run['head_sha'] == spec['source_commit'] and
                run['run_attempt'] == spec['run_attempt'] and
                run['conclusion'] == spec['expected_conclusion'], label + ' original run')
        path = self.work / (label + '.zip')
        require(not path.exists(), 'single download attempt: ' + label)
        request = urllib.request.Request(self.base + '/actions/artifacts/' +
            str(spec['artifact_id']) + '/zip', headers={
                'Authorization': 'Bearer ' + os.environ['GITHUB_TOKEN'],
                'Accept': 'application/vnd.github+json',
                'X-GitHub-Api-Version': '2022-11-28'})
        started = time.monotonic()
        with self.opener.open(request, timeout=120) as response, path.open('wb') as out:
            while True:
                block = response.read(1024 * 1024)
                if not block:
                    break
                out.write(block)
        require(path.stat().st_size == metadata['size_in_bytes'], label + ' download size')
        require(file_sha(path) == spec['zip_sha256'], label + ' downloaded ZIP digest')
        self.report['artifacts'][label] = {
            'artifact_id': spec['artifact_id'], 'run_id': spec['run_id'],
            'source_commit': spec['source_commit'], 'zip_sha256': spec['zip_sha256'],
            'bytes': path.stat().st_size, 'download_seconds': time.monotonic() - started,
        }
        self.save()
        return path

    @staticmethod
    def open_zip(path):
        z = zipfile.ZipFile(path)
        names = z.namelist()
        require(len(names) == len(set(names)), 'unique ZIP entries')
        for name in names:
            p = PurePosixPath(name)
            mode = z.getinfo(name).external_attr >> 16
            require(not p.is_absolute() and '..' not in p.parts and '\\' not in name
                    and (mode & 0o170000) != 0o120000, 'regular relative ZIP paths')
        return z

    def restore_runtime(self):
        self.report['phase'] = 'exact_runtime_restore'
        self.save()
        p = self.p['runtime']
        with self.open_zip(self.download('runtime', p)) as z:
            manifest_bytes = z.read('export/MANIFEST.json')
            require(digest(manifest_bytes) == p['manifest_sha256'], 'runtime export manifest')
            manifest = json.loads(manifest_bytes)
            require(manifest['status'] == 'OFFICIAL_RUNTIME_AND_SOURCE_EXPORT_PASSED', 'original runtime export')
            self.runtime_root = self.work / 'runtime'
            self.runtime_root.mkdir()
            files = ['runtime/lean4checker', 'runtime/lean-4.19.0-linux.tar.zst',
                     'source/lean4checker-source.bundle', 'execution.json', 'runtime-files.json']
            for name in files:
                data = z.read('export/' + name)
                entry = manifest['files'][name]
                require(len(data) == entry['bytes'] and digest(data) == entry['sha256'],
                        'exported runtime file: ' + name)
                (self.runtime_root / Path(name).name).write_bytes(data)
        execution = json.loads((self.runtime_root / 'execution.json').read_text())
        require(execution['checker_commit'] == p['checker_source_commit'], 'official checker source commit')
        require(execution['checker_sha256'] == p['checker_sha256'] and
                execution['compiler_sha256'] == p['compiler_sha256'], 'original runtime identities')
        archive = self.runtime_root / 'lean-4.19.0-linux.tar.zst'
        self.checker = self.runtime_root / 'lean4checker'
        require(file_sha(archive) == p['archive_sha256'], 'official distribution archive')
        require(file_sha(self.checker) == p['checker_sha256'], 'same official checker binary')
        require(file_sha(self.runtime_root / 'lean4checker-source.bundle') == p['checker_bundle_sha256'],
                'unchanged official checker source bundle')
        self.checker.chmod(0o755)
        subprocess.run(['tar', '--zstd', '-xf', str(archive), '-C', str(self.runtime_root)],
                       check=True, timeout=1200)
        listing = self.runtime_root / 'runtime-files.json'
        require(file_sha(listing) == p['runtime_files_sha256'], 'original runtime file manifest')
        records = json.loads(listing.read_text())
        self.sysroot = self.runtime_root / records['prefix']
        for name, row in records['files'].items():
            path = self.sysroot / name
            if row['kind'] == 'symlink':
                require(path.is_symlink() and os.readlink(path) == row['target'], 'runtime symlink: ' + name)
            else:
                require(not path.is_symlink() and path.stat().st_size == row['bytes'] and
                        file_sha(path) == row['sha256'], 'runtime file: ' + name)
        require(file_sha(self.sysroot / 'bin/lean') == p['compiler_sha256'], 'exact compiler bytes')
        self.report['runtime_reuse'] = {'checker_sha256': file_sha(self.checker),
            'checker_source_commit': execution['checker_commit'],
            'checker_bundle_sha256': p['checker_bundle_sha256'],
            'compiler_sha256': p['compiler_sha256'], 'runtime_file_count': len(records['files']),
            'runtime_rebuilt': False, 'checker_rebuilt': False}
        meta = self.output / 'runtime_provenance'
        meta.mkdir(exist_ok=True)
        for name in ['execution.json', 'runtime-files.json', 'lean4checker-source.bundle']:
            shutil.copyfile(self.runtime_root / name, meta / name)
        (meta / 'MANIFEST.json').write_bytes(manifest_bytes)
        self.save()

