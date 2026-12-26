#!/usr/bin/env python3
"""Download only the three pinned raw artifact ZIPs; execute no proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import urllib.error
import urllib.parse
import urllib.request

PLAN_SHA = '9b22b852146bf5492213cf30f7e7183839dcfa07241e1fa639196fb8cf4649d4'
REPOSITORY = 'taco-jpg/p196-algorithm'


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def download(row, directory, token):
    destination = directory / row['file_name']
    if destination.exists():
        need(destination.is_file() and destination.stat().st_size == row['bytes'] and
             digest(destination) == row['sha256'], 'Existing artifact differs')
        return dict(row, action='reused-identical-archive')
    temporary = destination.with_suffix(destination.suffix + '.partial')
    need(not temporary.exists(), 'Interrupted download requires explicit recovery')
    request = urllib.request.Request(
        'https://api.github.com/repos/' + REPOSITORY + '/actions/artifacts/' +
        str(row['artifact_id']) + '/zip',
        headers={'Authorization': 'Bearer ' + token,
                 'Accept': 'application/vnd.github+json',
                 'X-GitHub-Api-Version': '2022-11-28'})
    opener = urllib.request.build_opener(NoRedirect)
    try:
        response = opener.open(request, timeout=60)
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308),
             'GitHub artifact endpoint HTTP status ' + str(error.code))
        location = error.headers.get('Location', '')
        parsed = urllib.parse.urlsplit(location)
        need(parsed.scheme == 'https' and parsed.hostname and not parsed.username and
             not parsed.password, 'Artifact redirect must use HTTPS')
        # The signed redirect receives no GitHub token or authorization header.
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=60)
    h, count = hashlib.sha256(), 0
    with response, temporary.open('xb') as outgoing:
        while True:
            block = response.read(1 << 20)
            if not block:
                break
            count += len(block)
            need(count <= row['bytes'], 'Artifact exceeds its frozen byte count')
            h.update(block)
            outgoing.write(block)
        outgoing.flush()
        os.fsync(outgoing.fileno())
    need(count == row['bytes'] and h.hexdigest() == row['sha256'],
         'Downloaded artifact identity differs')
    temporary.rename(destination)
    return dict(row, action='downloaded-and-hash-verified')


def main():
    need(__debug__, 'Python optimization is forbidden')
    parser = argparse.ArgumentParser()
    parser.add_argument('--package', type=Path, required=True)
    parser.add_argument('--output-directory', type=Path, required=True)
    args = parser.parse_args()
    need(digest(args.package / 'plan.json') == PLAN_SHA, 'Frozen bootstrap plan differs')
    plan = json.loads((args.package / 'plan.json').read_text())
    need(digest(args.package / 'legacy_exports.json') == plan['legacy_exports_sha256'],
         'Frozen legacy export map differs')
    legacy = json.loads((args.package / 'legacy_exports.json').read_text())
    runtime = plan['runtime_artifact']
    rows = [dict(file_name='runtime.zip', artifact_id=runtime['id'],
                 bytes=runtime['bytes'], sha256=runtime['sha256'])]
    rows += [dict(file_name=row['id'] + '.zip', artifact_id=row['artifact_id'],
                  bytes=row['artifact_bytes'], sha256=row['artifact_sha256'])
             for row in legacy['accepted_dependency_exports']]
    need([row['file_name'] for row in rows] == ['runtime.zip', 'trace.zip', 'shared.zip'],
         'Unexpected artifact scope')
    token = os.environ.get('GH_TOKEN', '')
    need(token and os.environ.get('GITHUB_REPOSITORY') == REPOSITORY,
         'The owning GitHub repository token is required')
    args.output_directory.mkdir(parents=True, exist_ok=True)
    receipt = args.output_directory / 'download_receipt.json'
    need(not receipt.exists(), 'Preserve the completed download receipt')
    completed = []
    try:
        for row in rows:
            completed.append(download(row, args.output_directory, token))
            print(json.dumps({'artifact_id': row['artifact_id'], 'status': 'VERIFIED',
                              'bytes': row['bytes']}), flush=True)
    except Exception as error:
        # Preserve only the error class; signed URLs and credentials stay out of logs.
        receipt.write_text(json.dumps({'status': 'INCOMPLETE', 'completed': completed,
                                      'error_class': type(error).__name__,
                                      'proof_invocations': 0}, indent=2) + '\n')
        raise RuntimeError('Pinned artifact download failed; see the retained receipt') from None
    receipt.write_text(json.dumps({'status': 'PASS_THREE_EXACT_ARTIFACT_ARCHIVES',
                                  'plan_sha256': PLAN_SHA, 'completed': completed,
                                  'proof_invocations': 0}, indent=2) + '\n')


if __name__ == '__main__':
    main()
