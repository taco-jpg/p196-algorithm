"""Restore English conjunctions while retaining the original handoffs in Git."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

source = sys.argv[1]
targets = {
  "research/checkpoints/494839-source-progress-cp432/frontier43_additional/HANDOFF.md": 6,
  "research/checkpoints/494839-source-progress-cp432/frontier43_repairs/HANDOFF.md": 5,
  "research/checkpoints/494839-source-progress-cp432/frontier_refined_peer/HANDOFF.md": 4,
  "research/checkpoints/494839-source-progress-cp432/semantic43_copied/HANDOFF.md": 4,
  "research/checkpoints/494839-source-progress-cp432/semantic43_repairs/HANDOFF.md": 5,
  "research/checkpoints/494839-source-progress-cp432/semantic69_future/HANDOFF.md": 6,
  "research/checkpoints/494839-source-progress-cp433/frontier17_sixth_nine/packet/HANDOFF.md": 4,
  "research/checkpoints/494839-source-progress-cp433/legacy39_zero_repair/packet/HANDOFF.md": 3,
  "research/checkpoints/494839-source-progress-cp433/root43_oom_peer/HANDOFF.md": 3,
  "research/checkpoints/494839-source-progress-cp433/semantic13_seven_late/HANDOFF.md": 5
}
rows = []
for name, min_findings in targets.items():
    path = Path(name)
    old = path.read_bytes()
    original = subprocess.check_output(['git', 'show', f'{source}:{name}'])
    if old != original:
        raise ValueError('Checkpoint handoff changed concurrently: ' + name)
    text = old.decode('utf-8')
    if any(value != '\u548c' for value in re.findall(r'[\u4e00-\u9fff]', text)) or text.count('\u548c') < min_findings:
        raise ValueError('Unexpected source-language edits in ' + name)
    new = re.sub(r' *\u548c *', ' and ', text).encode('utf-8')
    path.write_bytes(new)
    mode, kind, blob = subprocess.check_output(['git', 'ls-tree', source, '--', name], text=True).split()[:3]
    if kind != 'blob' or mode != '100644':
        raise ValueError('Unexpected historical handoff mode: ' + name)
    rows.append({
        'path': name,
        'git_blob': blob,
        'git_mode': mode,
        'original_sha256': hashlib.sha256(old).hexdigest(),
        'reading_copy_sha256': hashlib.sha256(new).hexdigest(),
    })

out = Path('docs/history/research/carry-boundaries/checkpoint-handoff-reading-copies.json')
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(json.dumps({'schema': 'p196-git-restoration-v1', 'source_commit': source,
                           'scope': 'Exact original handoffs and corrected English reading copies.',
                           'paths': rows}, indent=2) + '\n')
print('Updated English navigation in', len(rows), 'checkpoint handoffs.')
