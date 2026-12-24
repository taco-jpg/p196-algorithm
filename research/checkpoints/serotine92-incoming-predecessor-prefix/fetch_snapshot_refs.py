import json
from pathlib import Path
import re
import subprocess
# Preserve the PhaseMass archive and pre-repair compact21 source identities.
commits = {'4d4dd7f7a6b7310187c28fd19a79ecd81b584b27', 'ac6c154bdc8d5c9a4dafc08ffba9e34579f28476'}
# Original revisions already pinned by the unchanged checkpoint auditor.
# Shallow CI needs these objects for its historical-prose/transport checks.
commits.update(["39e7ef50f24e0034472ea72c41fae81991c9eba7","ea713112f7766907e748751b1c599da42edd0c15","8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7","9ff57c54751da220f1d2b1bac9e7774ccca7d0e6","f53d96cfc8711d27bf2c3088667bcd0af26a66ed","e879d8e8ca113534f8f0ad56649d1719d42c3b74"])
# Exact original scalar publications retained in the R92 offline consumer packet.
commits.update(["47bc2bc62a8b2c6f32100ca3d1e1abbd7cb38cf5", "653ba665c7e3efb6297124f6e00a655e66b8728a"])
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
