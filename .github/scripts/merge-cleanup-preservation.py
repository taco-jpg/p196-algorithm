import hashlib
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
        from_advanced_sprint_index = (
            key == 'changes' and name == 'sprint/README.md'
            and live.get(name) is not None
            and live[name]['current_path'] == name
            and row['current_path'] == 'calculation/earlier-computations.md'
            and row['original_git_blob'] == live[name]['original_git_blob']
            and git('rev-parse', 'HEAD:' + name).decode().strip()
                == '73482ee8d73f3134005bf96a491496dea59fa878'
        )
        live_row = live.get(name)
        if live_row != prior and not from_advanced_sprint_index:
            if key != 'changes' or not live_row or not prior:
                raise SystemExit('Concurrent edit of ' + key + ' record for ' + name)
            known = {'path', 'current_path', 'original_git_blob', 'current_sha256', 'reason', 'review_history'}
            assert set(live_row) <= known and set(row) <= known, name
            assert live_row['original_git_blob'] == row['original_git_blob'] == prior['original_git_blob'], name
            next_path = row['current_path']
            live_path = live_row['current_path']
            previous_path = prior['current_path']
            if live_path != next_path and next_path == previous_path:
                row['current_path'] = live_path
            else:
                assert live_path in (next_path, previous_path), name
            reasons = list(dict.fromkeys([live_row.get('reason', ''), row.get('reason', '')]))
            row['reason'] = ' '.join(item for item in reasons if item)
            review = list(live_row.get('review_history', []))
            for item in row.get('review_history', []):
                if item not in review:
                    review.append(item)
            if review:
                row['review_history'] = review
        if key == 'changes':
            target = row['current_path']
            row['current_sha256'] = hashlib.sha256(git('show', ':' + target)).hexdigest()
        if name not in live:
            order.append(name)
        live[name] = row
    current[key] = [live[name] for name in order]

Path(manifest).write_text(json.dumps(current, indent=2, ensure_ascii=False) + '\n')
subprocess.run(['git', 'add', '--', manifest], check=True)
