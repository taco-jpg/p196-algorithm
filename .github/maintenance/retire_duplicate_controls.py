"""Retire checked duplicate controls and retain exact restore paths."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

files = Path(sys.argv[1])
base = sys.argv[2]
manifest = json.loads((files / 'native-runtime-controls.json').read_text())
if manifest['source_commit'] != base:
    raise ValueError('Duplicate manifest source differs from batch base')
retire = []
for item in manifest['files']:
    identities = [item['canonical'], *item['restore_paths']]
    for name in identities:
        row = subprocess.check_output(['git', 'ls-tree', base, '--', name], text=True).split()
        if row[:3] != [item['mode'], 'blob', item['git_blob']]:
            raise ValueError('Unexpected exact-content identity: ' + name)
    retire.extend(item['restore_paths'])
subprocess.run(['git', 'rm', '-q', '--', *retire], check=True)
archive = Path('docs/history/research/orbit196/first-palindrome')
archive.mkdir(parents=True, exist_ok=True)
shutil.copyfile(files / 'native-runtime-controls.json', archive / 'native-runtime-controls.json')
shutil.copyfile(files / 'native-runtime-controls.md', archive / 'README.md')
print('Retired', len(retire), 'exact duplicate controls')
