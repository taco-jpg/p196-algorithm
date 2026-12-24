import json
from pathlib import Path
import re
import subprocess
# Preserve the PhaseMass archive and pre-repair compact21 source identities.
commits = {'4d4dd7f7a6b7310187c28fd19a79ecd81b584b27', 'ac6c154bdc8d5c9a4dafc08ffba9e34579f28476'}
for path in Path('.').rglob('source_manifest.json'):
    manifest = json.loads(path.read_text())
    source = manifest.get('verified_source_commit') or manifest.get('source_commit')
    if source is None:
        continue
    if not isinstance(source, str) or not re.fullmatch(r'[0-9a-f]{40}', source):
        raise SystemExit(f'Invalid pinned source commit in {path}')
    commits.add(source)
for source in sorted(commits):
    subprocess.run(['git', 'fetch', '--no-tags', '--depth=1', 'origin', source], check=True)
