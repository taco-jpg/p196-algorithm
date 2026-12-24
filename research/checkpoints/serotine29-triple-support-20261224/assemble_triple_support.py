from pathlib import Path
import hashlib
import json
import re
import shutil

ROOT = Path('/tmp/serotine29-continuation')
PARTS = ROOT / 'P196/Actual196NongrowthAdjacency'
DEST = ROOT / 'stage/P196/Actual196NongrowthAdjacency/TripleSupport.lean'
EXPECTED = {
    'TripleBoundaryBits.lean': '859782df54e0957c38a7d4803725820e2596c3323c7ea1e982c20ee21a898c59',
    'MixedSmallFlanks.lean': '70ea45a443ea41891b5d0dfaf97a448ad9d499d64f8dd6b2f48246ba31aede86',
    'TripleSupportProfiles.lean': 'f85f272a59144c18ff2e6f23d3d2fd69cde75321de8629215c40f86f21c066b8',
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

header = ('import P196.Actual196NongrowthAdjacency.Basic\n'
          'import P196.Drafts.Agent3TwoHistory.WordBridge\n'
          'import P196.Actual196NongrowthAdjacency.Profiles\n\n')
chunks = [header]
manifest = {'status': 'SOURCE_ONLY_UNCOMPILED', 'module': 'P196.Actual196NongrowthAdjacency.TripleSupport',
            'transformation': 'Only initial import lines are removed; each remaining component body is concatenated byte-for-byte.',
            'components': [], 'endpoints': [], 'compiler_calls': 0, 'checker_calls': 0}
for name, expected in EXPECTED.items():
    data = (PARTS / name).read_bytes()
    assert sha(data) == expected, (name, sha(data), expected)
    lines = data.decode().splitlines(keepends=True)
    n = 0
    while n < len(lines) and lines[n].startswith('import '):
        n += 1
    body = ''.join(lines[n:])
    chunks.append(body)
    namespace = None
    names = []
    for line in body.splitlines():
        if line.startswith('namespace '):
            namespace = line[len('namespace '):].strip()
        if line.startswith('theorem '):
            name0 = re.match(r'theorem\s+(\w+)', line).group(1)
            names.append(namespace + '.' + name0)
    manifest['components'].append({'file': name, 'sha256': sha(data), 'bytes': len(data),
                                   'removed_imports': [s.strip() for s in lines[:n]],
                                   'body_sha256': sha(body.encode()), 'body_bytes': len(body.encode()),
                                   'endpoints': names})
    manifest['endpoints'].extend(names)
combined = ''.join(chunks).encode()
assert len(manifest['endpoints']) == 18
assert len(set(manifest['endpoints'])) == 18
DEST.parent.mkdir(parents=True, exist_ok=True)
DEST.write_bytes(combined)
manifest['source_sha256'] = sha(combined)
manifest['source_bytes'] = len(combined)
manifest['source_path'] = str(DEST)
(ROOT / 'evidence/consolidation.json').write_text(json.dumps(manifest, indent=2) + '\n')
(ROOT / 'endpoints.json').write_text(json.dumps(manifest['endpoints'], indent=2) + '\n')
backup = Path('/workspace/scratch/5f4aae068da8/research29-continuation')
backup.mkdir(exist_ok=True)
shutil.copy2(DEST, backup / 'TripleSupport.lean')
shutil.copy2(ROOT / 'evidence/consolidation.json', backup / 'consolidation.json')
print(json.dumps({'source': str(DEST), 'sha256': sha(combined), 'bytes': len(combined),
                  'endpoints': len(manifest['endpoints']), 'backup': str(backup)}))
