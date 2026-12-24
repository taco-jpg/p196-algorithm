#!/usr/bin/env python3
"""Reversible one-action source transport; no proof, solver, or census call."""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
OLD = ROOT / 'post_v13_defect_delta/saved20168_binding/lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20168Original.lean'
OLD_SHA = '1f469afb447cbbbd0e2e036aa745d35d81aa3f215c5d44c952f2cca2ac2d23ae'
CHANGES = [
    ('SavedRup20168Original', 'SavedRup20169Original', 2),
    ('action20168, learned index705', 'action20169, learned index706', 1),
    ('⟨705, by decide⟩', '⟨706, by decide⟩', 1),
    ('if v = 0 then 10936 else if v = 1 then 5019 else\n  if v = 2 then 10063 else if v = 3 then 5946 else\n  if v = 4 then 6010 else 0',
     'if v = 0 then 10937 else if v = 1 then 5019 else\n  if v = 2 then 9634 else if v = 3 then 5641 else\n  if v = 4 then 6011 else 0', 1),
    ('[9216, 9592, 9215, 18004]', '[8498, 9593, 8497, 18005]', 1),
]

def sha(data):
    return hashlib.sha256(data).hexdigest()

def main():
    raw = OLD.read_bytes()
    if sha(raw) != OLD_SHA:
        raise RuntimeError('accepted source pin mismatch')
    text = raw.decode('utf-8')
    for before, after, count in CHANGES:
        if text.count(before) != count:
            raise RuntimeError('exact edit occurrence mismatch')
        text = text.replace(before, after)
    inverse = text
    for before, after, count in reversed(CHANGES):
        if inverse.count(after) != count:
            raise RuntimeError('exact inverse occurrence mismatch')
        inverse = inverse.replace(after, before)
    if inverse.encode('utf-8') != raw:
        raise RuntimeError('inverse did not reconstruct accepted source')
    target = OUT / 'lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRup20169Original.lean'
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.exists():
        raise RuntimeError('fresh source destination required')
    target.write_bytes(text.encode('utf-8'))
    receipt = {
        'schema': 'p196-saved20169-exact-source-derivation-v1',
        'status': 'SOURCE_ONLY_UNCOMPILED',
        'original_source': str(OLD), 'original_sha256': OLD_SHA,
        'source': str(target), 'source_sha256': sha(target.read_bytes()),
        'source_bytes': target.stat().st_size,
        'changes': [{'before': a, 'after': b, 'occurrences': n} for a,b,n in CHANGES],
        'inverse_recovery': 'EXACT', 'owned_saved_ids': [20169], 'learned_indices': [706],
        'new_modules': 1, 'endpoints': 5, 'solver_calls': 0, 'new_RUP_checks': 0,
        'shape_census_runs': 0, 'proof_calls': 0, 'old_import_builds': 0,
        'old_proof_replays': 0, 'full_saved_refutation': 'UNPROVED', 'p196_status': 'UNRESOLVED'
    }
    (OUT / 'source_derivation.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:receipt[k] for k in ['status','source_sha256','source_bytes','inverse_recovery','new_modules','endpoints']}))

if __name__ == '__main__':
    main()
