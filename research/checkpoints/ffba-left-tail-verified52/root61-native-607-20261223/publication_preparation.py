"""Additive publication of one new original, without any proof execution."""
from pathlib import Path
import argparse
import hashlib
import json

ap = argparse.ArgumentParser()
ap.add_argument('--number', type=int, required=True)
ap.add_argument('--parent', required=True)
ap.add_argument('--statement', required=True)
a = ap.parse_args()
B = Path('/workspace/library-files/.p196-ffba-runtime39-private')
D = B / 'root61'
N = a.number
A = B / f'accepted{N}_original_annex'
H = lambda x: hashlib.sha256(x).hexdigest()
origins = json.loads((A / f'accepted{N}_origins.json').read_text())
core = json.loads((A / f'core{N}.json').read_text())
assert len(origins) == len(core['pairs']) == N
o = origins[-1]
W, rp = Path(o['root']), Path(o['receipt'])
receipt = json.loads(rp.read_text())
assert receipt['passed'] and receipt['source_unchanged']
assert H(rp.read_bytes()) == o['receipt_sha256']
assert [(x['name'], x['exit_code']) for x in receipt['steps']] == [('compile', 0), ('official_kernel_replay', 0)]
assert all(set(x) <= {'propext', 'Classical.choice', 'Quot.sound'} for x in receipt['axioms'].values())
rows = []

def add(name, data):
    if isinstance(data, Path): data = data.read_bytes()
    if isinstance(data, str): data = data.encode()
    assert name not in [r['path'] for r in rows]
    rows.append({'path': name, 'content': data.decode(), 'sha256': H(data), 'bytes': len(data)})

assert H(Path(o['source']).read_bytes()) == o['source_sha256']
add(Path(o['source']).name, Path(o['source']))
add('receipt.json', rp)
for x in receipt['steps']:
    p = Path(x['log'])
    assert H(p.read_bytes()) == x['log_sha256']
    add(p.name, p)
for name in ['accepted_context.json', 'original_result.json']: add(name, W / name)
context = json.loads((W / 'accepted_context.json').read_text())
assert context['accepted_compilations'] == context['accepted_replays'] == 0
add('acceptance_review.json', A / 'review.json')
add(f'core{N}.json', A / f'core{N}.json')
add('original_origin.json', json.dumps(o, indent=2) + '\n')
add('CURRENT.json', json.dumps({
    'schema': 'p196-single-original-publication/v1', 'accepted_count': N,
    'parent_publication': a.parent, 'core_sha256': H((A / f'core{N}.json').read_bytes()),
    'module': o['module'], 'source_sha256': o['source_sha256'],
    'object_sha256': o['object_sha256'], 'receipt_sha256': o['receipt_sha256'],
    'statement': a.statement, 'axioms': receipt['axioms'], 'p196_status': 'UNRESOLVED',
    'original544_whole_gate_passed': False, 'accepted_dependency_compilations': 0,
    'accepted_dependency_replays': 0, 'prior_files_and_originals_preserved': True,
}, indent=2) + '\n')
add('publication_preparation.py', Path(__file__))
add('manifest.json', json.dumps({'files': [{k: v for k, v in x.items() if k != 'content'} for x in rows],
                                'self_not_listed': True}, indent=2) + '\n')
out = D / f'native_{N}_publication_rows.json'
assert not out.exists()
out.write_text(json.dumps(rows) + '\n')
print(json.dumps({'rows_file': str(out), 'files': len(rows), 'bytes': sum(x['bytes'] for x in rows)}))
