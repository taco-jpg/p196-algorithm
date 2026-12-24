#!/usr/bin/env python3
"""Restore the immutable trace734 packet and original runtime, without Lean calls.

New fixed-scope wrapper; not a recovery claim for the lost run_hosted.py.
"""
from pathlib import Path, PurePosixPath
import argparse
import datetime
import hashlib
import json
import os
import resource
import shutil
import stat
import subprocess
import sys
import tarfile
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request

CONTROL = Path(__file__).resolve().parent
REPOSITORY = 'taco-jpg/p196-algorithm'
INPUT_COMMIT = 'f25bdf42b3981f0aba53a9b8b91a9947c9ce2a52'
INPUT_PREFIX = 'research/checkpoints/serotine21-native22-734-inputs-20261224'
BRANCH = 'refs/heads/research/serotine21-native22-trace734-20261224'
MODULE = 'P196.FoldedDFAMonitor.Native22Refutation.SavedRup19528_19591OriginalTrace'
SOURCE_PIN = '430dd03685808ef327e9a62d6e67a2902cbc57769ed1e3eaf117a71772f8f771'
PACKET_PIN = '35e27359877e0d50b90eafef25d2cba5cac638d93316b50bd25c28e884ec76dc'
MAP_PIN = '5d8a69084855299556edf0ccddabdd379fcc2a8bef7a04d4bf931ff32a7a57f3'


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + '.tmp')
    tmp.write_text(json.dumps(obj, indent=2, sort_keys=True) + '\n')
    os.replace(tmp, path)


def safe_name(name):
    p = PurePosixPath(name)
    assert p.parts and not p.is_absolute() and '..' not in p.parts and '\\' not in name
    assert p.as_posix() == name and name not in ('.', ''), name
    return p


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None


def open_url(url, token=''):
    # Never forward the GitHub bearer token to artifact-storage redirects.
    opener = urllib.request.build_opener(NoRedirect())
    for _ in range(5):
        parsed = urllib.parse.urlsplit(url)
        assert parsed.scheme == 'https' and not parsed.username and not parsed.password
        headers = {'User-Agent': 'p196-exact-trace734', 'Accept': 'application/vnd.github+json'}
        if token and parsed.hostname == 'api.github.com':
            headers['Authorization'] = 'Bearer ' + token
            headers['X-GitHub-Api-Version'] = '2022-11-28'
        try:
            return opener.open(urllib.request.Request(url, headers=headers), timeout=60)
        except urllib.error.HTTPError as error:
            if error.code not in (301, 302, 303, 307, 308):
                raise
            location = error.headers.get('Location')
            assert location, 'Redirect without location'
            url = urllib.parse.urljoin(url, location)
    raise AssertionError('Too many provider redirects')


def get_json(url, token=''):
    with open_url(url, token) as response:
        raw = response.read(4 * 1024 * 1024 + 1)
    assert len(raw) <= 4 * 1024 * 1024
    return json.loads(raw)


def download(url, destination, expected_bytes, expected_sha, token=''):
    h, count = hashlib.sha256(), 0
    with open_url(url, token) as response, destination.open('xb') as out:
        for block in iter(lambda: response.read(1024 * 1024), b''):
            count += len(block)
            assert count <= expected_bytes, 'Download exceeds exact bound'
            h.update(block)
            out.write(block)
    assert count == expected_bytes and h.hexdigest() == expected_sha, 'Download byte identity differs'
    return {'bytes': count, 'sha256': h.hexdigest()}


def check_controls():
    manifest = json.loads((CONTROL / 'controls_manifest.json').read_text())
    assert manifest['module'] == MODULE and manifest['source_sha256'] == SOURCE_PIN
    for name, record in manifest['files'].items():
        p = CONTROL / safe_name(name)
        assert p.is_file() and not p.is_symlink()
        assert p.stat().st_size == record['bytes'] and sha(p) == record['sha256'], name
    workflow = Path(os.environ['GITHUB_WORKSPACE']) / manifest['workflow_repository_path']
    assert workflow.is_file() and sha(workflow) == manifest['files']['workflow.yml']['sha256']
    return manifest


def restore_packet(plan, work, results):
    packet_path = results / 'original_packet_manifest.json'
    download(plan['input']['manifest_url'], packet_path, 791107, PACKET_PIN)
    packet = json.loads(packet_path.read_text())
    assert packet['accepted_import_count'] == 99 and packet['accepted_import_file_count'] == 198
    assert packet['target']['module'] == MODULE and packet['target']['source_sha256'] == SOURCE_PIN
    assert packet['target']['endpoint_count'] == 734 and packet['target']['source_bytes'] == 620934
    assert packet['expected_import_map']['sha256'] == MAP_PIN
    assert len(packet['modules']) == 99 and MODULE not in packet['modules']
    parts = plan['input']['parts']
    assert len(parts) == 27 and plan['input']['archive_bytes'] == 112122740
    assert plan['input']['archive_sha256'] == 'e21f569ef22bcd89c4457555fcf19c58237ba42b2c09cc2d74b4df1f56948f54'
    archive = work / 'trace734_inputs.tar.xz'
    whole, total, outcomes = hashlib.sha256(), 0, []
    with archive.open('xb') as out:
        for index, part in enumerate(parts):
            assert part['index'] == index and part['offset'] == total
            assert part['relative_path'] == f'input_parts/trace734_inputs.part{index:03d}.bin'
            assert part['bytes'] == (4194304 if index < 26 else 3070836)
            row = {'index': index, 'status': 'STARTED', 'offset': total,
                   'source_commit': INPUT_COMMIT, 'relative_path': part['relative_path']}
            outcomes.append(row)
            save(results / 'part_downloads.json', outcomes)
            h, git = hashlib.sha256(), hashlib.sha1(b'blob ' + str(part['bytes']).encode() + b'\0')
            got = 0
            url = f'https://raw.githubusercontent.com/{REPOSITORY}/{INPUT_COMMIT}/{INPUT_PREFIX}/{part["relative_path"]}'
            with open_url(url) as response:
                for block in iter(lambda: response.read(1024 * 1024), b''):
                    got += len(block)
                    assert got <= part['bytes'], 'Part exceeds declared length'
                    h.update(block)
                    git.update(block)
                    whole.update(block)
                    out.write(block)
            assert got == part['bytes'] and h.hexdigest() == part['sha256']
            assert git.hexdigest() == part['git_blob_sha1']
            total += got
            row.update(status='VERIFIED', bytes=got, sha256=h.hexdigest(), git_blob_sha1=git.hexdigest())
            save(results / 'part_downloads.json', outcomes)
            print(json.dumps({'part': index, 'status': 'VERIFIED', 'bytes': got}), flush=True)
    assert total == plan['input']['archive_bytes'] and whole.hexdigest() == plan['input']['archive_sha256']
    assert total <= 128 * 1024**2  # Old packet's80MiB cap remains historical metadata.
    rows = {r['archive_path']: r for r in packet['files']}
    assert len(rows) == len(packet['files']) == 655
    for name in rows:
        safe_name(name)
        assert name.startswith(('lean/', 'target/', 'provenance/'))
    unpacked = work / 'input'
    unpacked.mkdir()
    observed, regular_members, hardlinks = set(), set(), 0
    with tarfile.open(archive, 'r|xz') as tar:
        for member in tar:
            name = member.name
            rel = safe_name(name)
            assert name not in observed
            observed.add(name)
            target = unpacked / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            assert member.uid == member.gid == member.mtime == 0 and member.mode == 0o444
            if name == 'packet_manifest.json':
                row = {'bytes': 791107, 'sha256': PACKET_PIN}
            else:
                assert name in rows, ('Unexpected member', name)
                row = rows[name]
            if member.islnk():
                assert name != 'packet_manifest.json'
                link = safe_name(member.linkname)
                assert row.get('hardlink_to') == member.linkname
                assert member.linkname in regular_members, 'Hardlink must name an earlier regular member'
                original = unpacked / link
                assert original.stat().st_size == row['bytes'] and sha(original) == row['sha256']
                os.link(original, target)
                hardlinks += 1
            else:
                assert member.isfile() and not row.get('hardlink_to'), 'Only declared regular files/hardlinks accepted'
                assert member.size == row['bytes']
                h = hashlib.sha256()
                with tar.extractfile(member) as source, target.open('xb') as out:
                    for block in iter(lambda: source.read(1024 * 1024), b''):
                        h.update(block)
                        out.write(block)
                assert target.stat().st_size == row['bytes'] and h.hexdigest() == row['sha256'], name
                os.chmod(target, 0o444)
                regular_members.add(name)
    assert observed == set(rows) | {'packet_manifest.json'} and len(observed) == 656 and hardlinks == 76
    frozen_map = unpacked / packet['expected_import_map']['archive_path']
    assert sha(frozen_map) == MAP_PIN
    expected = json.loads(frozen_map.read_text())['expected_imports']
    assert len(expected) == 99
    for module, pins in packet['modules'].items():
        assert expected[module] == {'source_sha256': pins['source_sha256'], 'object_sha256': pins['object_sha256']}
        for kind in ('source', 'object'):
            p = unpacked / pins[kind]
            assert not p.is_symlink() and stat.S_ISREG(p.lstat().st_mode)
            assert sha(p) == pins[kind + '_sha256']
    target_source = unpacked / packet['target']['archive_source']
    assert sha(target_source) == SOURCE_PIN and target_source.stat().st_size == 620934
    gate = work / 'gate'
    gate.mkdir()
    os.rename(unpacked / 'lean', gate / 'lean')
    os.rename(unpacked / 'provenance', gate / 'provenance')
    dest = gate / 'lean' / Path(MODULE.replace('.', '/')).with_suffix('.lean')
    assert not dest.exists()
    os.link(target_source, dest)
    assert not dest.with_suffix('.olean').exists(), 'No target object is inherited'
    assert not (gate / 'objects').exists()
    source_output = results / 'sources'
    source_output.mkdir()
    shutil.copyfile(dest, source_output / (dest.name + '.txt'))
    for name in ['candidate_manifest.json', 'final_expected_imports.json']:
        shutil.copyfile(gate / 'provenance' / name, results / name)
    summary = {'status': 'RESTORED_EXACT_ACCEPTED_INPUT_BYTES', 'input_commit': INPUT_COMMIT,
               'archive_bytes': total, 'archive_sha256': whole.hexdigest(), 'members': 656,
               'hardlinks': hardlinks, 'accepted_import_count': 99, 'accepted_import_files': 198,
               'target_source_sha256': SOURCE_PIN, 'target_object_inherited': False,
               'origin_stat_metadata_used_for_identity': False, 'native_invocations': 0}
    save(results / 'input_restoration.json', summary)
    return gate, summary


def restore_runtime(plan, work, results):
    provider = plan['runtime']
    token = os.environ.get('GH_TOKEN', '')
    assert token, 'Read-only GitHub Actions token required for pinned artifact download'
    api = f'https://api.github.com/repos/{REPOSITORY}'
    artifact = get_json(api + '/actions/artifacts/17786433755', token)
    run = get_json(api + '/actions/runs/51633588102', token)
    save(results / 'runtime_artifact_actual.json', artifact)
    save(results / 'runtime_provider_run_actual.json', run)
    assert artifact['id'] == 17786433755 and not artifact['expired']
    assert artifact['size_in_bytes'] == provider['archive_bytes'] == 563141676
    assert artifact['digest'] == 'sha256:' + provider['archive_sha256']
    assert artifact['workflow_run']['id'] == 51633588102
    assert artifact['workflow_run']['head_sha'] == provider['source_commit']
    assert run['id'] == 51633588102 and run['head_sha'] == provider['source_commit']
    assert run['status'] == 'completed' and run['conclusion'] == 'failure'
    archive = work / 'runtime17786433755.zip'
    download(api + '/actions/artifacts/17786433755/zip', archive,
             provider['archive_bytes'], provider['archive_sha256'], token)
    destination = work / 'restored_runtime'
    command = [sys.executable, str(CONTROL / 'restore_runtime_materialize.py'),
               '--artifact', str(archive), '--artifact-sha256', provider['archive_sha256'],
               '--destination', str(destination)]
    record = {'command': command, 'status': 'RUNNING', 'returncode': None,
              'timeout_seconds': 1200, 'runtime_native_probes': 0}
    save(results / 'runtime_materialization.json', record)
    log = results / 'runtime_materialization.log'
    started = time.monotonic()
    try:
        env = dict(os.environ)
        env.pop('GH_TOKEN', None)
        env.pop('GITHUB_TOKEN', None)
        with log.open('xb') as out:
            completed = subprocess.run(command, stdout=out, stderr=subprocess.STDOUT, env=env, timeout=1200)
        record.update(returncode=completed.returncode, status='PASSED' if completed.returncode == 0 else 'FAILED')
    except BaseException as error:
        record.update(status='FAILED', error_type=type(error).__name__, error=str(error))
        raise
    finally:
        record.update(seconds=time.monotonic() - started,
                      log_sha256=sha(log) if log.exists() else None,
                      log_bytes=log.stat().st_size if log.exists() else None)
        save(results / 'runtime_materialization.json', record)
        for name in ['NATIVE_RUNTIME_READY.json', 'NATIVE_RUNTIME_FAILED.json']:
            if (destination / name).is_file():
                shutil.copyfile(destination / name, results / name)
        for name in ['export_receipt.json', 'job_outcomes.json', 'catalog_outcomes.json', 'runtime_manifest.json']:
            p = destination / 'export_evidence' / name
            if p.is_file():
                shutil.copyfile(p, results / ('provider_' + name))
    assert record['status'] == 'PASSED'
    ready = json.loads((destination / 'NATIVE_RUNTIME_READY.json').read_text())
    assert ready['status'] == 'RESTORED_PINNED_RUNTIME_NO_NATIVE_PROBE'
    assert ready['lean_sha256'] == provider['compiler_sha256'] and ready['checker_sha256'] == provider['checker_sha256']
    assert ready['p196_compilations'] == ready['p196_replays'] == 0
    assert ready['whole_workflow_catalog_failure_preserved'] is True
    return ready


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--results', type=Path, required=True)
    args = parser.parse_args()
    work, results = args.work.resolve(), args.results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    outcome = {'schema': 'p196-r21-resumed734-restoration-v1', 'status': 'RUNNING',
               'input_commit': INPUT_COMMIT, 'source_sha256': SOURCE_PIN, 'native_invocations': 0}
    save(results / 'restoration.json', outcome)
    try:
        assert os.environ.get('GITHUB_REF') == BRANCH
        assert os.environ.get('GITHUB_REPOSITORY') == REPOSITORY
        assert os.environ.get('GITHUB_EVENT_NAME') == 'push'
        assert os.environ.get('GITHUB_RUN_ATTEMPT') == '1', 'No automatic rerun'
        head = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=os.environ['GITHUB_WORKSPACE'], text=True).strip()
        assert head == os.environ['GITHUB_SHA']
        check_controls()
        shutil.copytree(CONTROL, results / 'controls')
        save(results / 'workflow_context.json', {k: os.environ.get(k) for k in [
            'GITHUB_REPOSITORY', 'GITHUB_SHA', 'GITHUB_REF', 'GITHUB_EVENT_NAME', 'GITHUB_RUN_ID',
            'GITHUB_RUN_ATTEMPT', 'RUNNER_OS', 'RUNNER_ARCH', 'ImageOS', 'ImageVersion']})
        assert not work.exists(), 'Fresh work directory required; no stale inputs or receipts'
        work.mkdir(parents=True)
        assert not work.is_symlink() and not results.is_symlink()
        assert shutil.disk_usage(work).free >= 6 * 1024**3, 'Insufficient isolated-runner storage'
        resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
        resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, 64 * 1024**2))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        plan = json.loads((CONTROL / 'plan.json').read_text())
        assert plan['module'] == MODULE and plan['source_sha256'] == SOURCE_PIN
        gate, inputs = restore_packet(plan, work, results)
        ready = restore_runtime(plan, work, results)
        outcome.update(status='RESTORED_EXACT_INPUTS_NO_NATIVE', accepted_import_count=99,
                       controls_manifest_sha256=sha(CONTROL / 'controls_manifest.json'),
                       input_summary=inputs, runtime_ready_sha256=sha(results / 'NATIVE_RUNTIME_READY.json'))
        save(gate / 'RESTORATION_COMPLETE.json', outcome)
        save(work / 'gate_env.json', {'P196_R21_GATE_ROOT': str(gate),
            'P196_R21_TOOLCHAIN': str(Path(ready['lean']).parent.parent),
            'P196_R21_CHECKER': ready['checker'], 'LEAN_SYSROOT': str(Path(ready['lean']).parent.parent),
            'LD_LIBRARY_PATH': ready['bundled_library_path']})
    except BaseException as error:
        outcome.update(status='FAILED', error_type=type(error).__name__, error=str(error),
                       exception_traceback=traceback.format_exc())
        raise
    finally:
        outcome['ended_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        save(results / 'restoration.json', outcome)


if __name__ == '__main__':
    main()
