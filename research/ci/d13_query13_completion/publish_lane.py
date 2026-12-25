#!/usr/bin/env python3
"""Publish a completed lane report through bounded fast-forward metadata retries only."""
from pathlib import Path
import hashlib, json, os, subprocess
def git(*args, check=True):
    return subprocess.run(['git', *args], check=check, text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
def output(*args): return git(*args).stdout.strip()
source = os.environ['GITHUB_SHA']; branch = os.environ['EXPECTED_BRANCH']
assert branch == os.environ['GITHUB_REF_NAME'] == 'research/d13-query13-completion-ci'
lane = os.environ['P196_LANE']; assert lane in ('certificate010', 'certificate011', 'certificate012', 'certificate013', 'certificate014', 'certificate015', 'certificate016', 'certificate017', 'certificate018', 'certificate019', 'certificate020', 'certificate021', 'certificate022', 'certificate023')
key = os.environ['GITHUB_RUN_ID'] + '_' + os.environ['GITHUB_RUN_ATTEMPT']
prefix = 'reports/research/Query13Completion/'
relative = prefix + key + '_' + lane
report = Path(relative); assert report.is_dir()
allowed = [prefix + key + '_' + n + '/' for n in ('certificate010', 'certificate011', 'certificate012', 'certificate013', 'certificate014', 'certificate015', 'certificate016', 'certificate017', 'certificate018', 'certificate019', 'certificate020', 'certificate021', 'certificate022', 'certificate023')]
files = {p.as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in report.rglob('*') if p.is_file()}
assert files and not any(p.is_symlink() for p in report.rglob('*'))
assert output('rev-parse', 'HEAD') == source
assert not output('diff', '--name-only', source)
git('config', 'user.name', 'github-actions[bot]')
git('config', 'user.email', '41898282+github-actions[bot]@users.noreply.github.com')
git('add', '--', relative)
staged = output('diff', '--cached', '--name-only').splitlines()
assert staged and all(p.startswith(relative + '/') for p in staged)
git('commit', '-m', 'Record actual missing Query13 certificate ' + lane + ' lane outcome')
attempts = []
success = False
for attempt in range(1, 4):
    git('fetch', 'origin', 'refs/heads/' + branch)
    remote = output('rev-parse', 'FETCH_HEAD')
    git('merge-base', '--is-ancestor', source, remote)
    changed = output('diff', '--name-only', source, remote).splitlines()
    assert all(any(p.startswith(a) for a in allowed) for p in changed), 'Remote source or foreign report changed'
    if git('merge-base', '--is-ancestor', 'HEAD', remote, check=False).returncode == 0:
        published = output('rev-parse', 'HEAD'); success = True
        attempts.append({'attempt': attempt, 'remote': remote, 'already_contains_report': True})
        break
    if git('merge-base', '--is-ancestor', remote, 'HEAD', check=False).returncode != 0:
        git('rebase', remote)
    for path, expected in files.items():
        assert hashlib.sha256(Path(path).read_bytes()).hexdigest() == expected
    current = output('rev-parse', 'HEAD')
    assert all(any(p.startswith(a) for a in allowed) for p in output('diff', '--name-only', source, current).splitlines())
    pushed = git('push', 'origin', 'HEAD:refs/heads/' + branch, check=False)
    attempts.append({'attempt': attempt, 'remote': remote, 'candidate': current,
                     'push_exit_code': pushed.returncode, 'stderr': pushed.stderr[-2000:]})
    if pushed.returncode == 0:
        published = current; success = True; break
out = Path(os.environ['RUNNER_TEMP']) / ('d13-query13-completion-' + lane)
result = {'status': 'published' if success else 'publication_failed', 'lane': lane,
          'source_commit': source, 'report': relative, 'proof_execution': False,
          'commit': published if success else None, 'attempts': attempts}
(out / 'publication_commit.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result), flush=True)
assert success, 'Reports remain in the lane artifact; no proof retry is permitted'
