import json
from pathlib import Path
import subprocess

manifest = 'docs/audit/preservation_changes.json'


def git(*args):
    return subprocess.check_output(['git', *args])


conflicts = git('diff', '--name-only', '--diff-filter=U', '-z').decode().split('\0')
if set(conflicts) - {''} != {manifest}:
    raise SystemExit('Unexpected patch conflicts: ' + repr(conflicts))
base, current, candidate = (
    json.loads(git('show', f':{stage}:{manifest}')) for stage in (1, 2, 3)
)
array_keys = {'changes': 'path', 'path_mappings': 'original_prefix'}
for name in set(base) | set(candidate):
    if name not in array_keys and candidate.get(name) != base.get(name):
        raise SystemExit('Unexpected candidate metadata change: ' + name)

for key, identity in array_keys.items():
    before = {row[identity]: row for row in base[key]}
    after = {row[identity]: row for row in candidate[key]}
    live = {row[identity]: row for row in current[key]}
    assert len(before) == len(base[key])
    assert len(after) == len(candidate[key])
    assert len(live) == len(current[key])
    assert before.keys() <= after.keys()
    order = [row[identity] for row in current[key]]
    for name, row in after.items():
        prior = before.get(name)
        if row == prior or row == live.get(name):
            continue
        if live.get(name) != prior:
            raise SystemExit('Concurrent edit of ' + key + ' record for ' + name)
        if name not in live:
            order.append(name)
        live[name] = row
    current[key] = [live[name] for name in order]

Path(manifest).write_text(json.dumps(current, indent=2, ensure_ascii=False) + '\n')
subprocess.run(['git', 'add', '--', manifest], check=True)
