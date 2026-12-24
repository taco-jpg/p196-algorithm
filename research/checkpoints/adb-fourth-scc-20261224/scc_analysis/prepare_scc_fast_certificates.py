#!/usr/bin/env python3
"""Change only unrun finite proof bodies to a pointwise-equivalent checker."""
from pathlib import Path
import difflib
import hashlib
import json
import re

root = Path(__file__).resolve().parent
base = root / 'lean_env' / 'P196' / 'NeutralNineCap'
original_manifest = json.loads((root / 'LEAN_DRAFT_MANIFEST.json').read_text())
protected = {
 'TransparentFourthSccData.lean': '4ecca569f66807cc2e7b68ee6c305bed8b1d6fbb025b2a65a46f6f5142a4f9d8',
 'TransparentFourthSccRank4.lean': 'bd53e2b5a033816bd7a2605ba58e58144505dfd61d36f083a7eb302d4c176daa',
 'TransparentFourthSccCycle.lean': 'd9b55f9a886ec96c744f64e3349d1f2135d8ad3732cecc60ecd14efad4e03369',
 'TransparentFourthSccCount.lean': '3a6709065770a4c2d66bb1675eb77281b46831d766bc6919cea2731c445ef6f1',
}
sha = lambda b: hashlib.sha256(b).hexdigest()
for name, expected in protected.items():
    assert sha((base / name).read_bytes()) == expected, name
pending = [3,5,6,7,10,11,12,13,14,15,16]
changes = []
for a in pending:
    p = base / f'TransparentFourthSccRank{a}.lean'
    old = p.read_text()
    rel = str(p.relative_to(root))
    assert sha(p.read_bytes()) == original_manifest[rel]['sha256'], rel
    new = old.replace('import P196.NeutralNineCap.TransparentFourthSccData',
                      'import P196.NeutralNineCap.TransparentFourthSccFast', 1)
    new, private_blocks = re.subn(r'(?m)^private theorem block[^\n]*$',
        lambda m: m.group(0).replace('sccCheck ', 'sccCheckFast '), new)
    new, transports = re.subn(r'(?m)^  · exact (block[0-9_]+ W RR TT)$',
        r'  · simpa only [sccCheckFast_eq_sccCheck] using (\1)', new)
    assert private_blocks == transports and private_blocks > 0
    old_header = next(line for line in old.splitlines() if line.startswith('theorem sccCheck'))
    new_header = next(line for line in new.splitlines() if line.startswith('theorem sccCheck'))
    assert old_header == new_header
    changes.append((p, rel, old, new, private_blocks))

history = root / 'source_history' / 'pre_fast'
history.mkdir(parents=True, exist_ok=False)
diffs = []
receipt = {'status': 'SOURCE_ONLY_UNCOMPILED',
           'all_public_sccCheck_statements_unchanged': True,
           'physical_sccCheck_unchanged': True,
           'protected_source_hashes': protected,
           'new_Lean_execution': False, 'new_graph_query': False,
           'changes': []}
for p, rel, old, new, blocks in changes:
    (history / p.name).write_text(old)
    p.write_text(new)
    diffs.extend(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                 fromfile='pre_fast/'+p.name, tofile='fast/'+p.name))
    receipt['changes'].append({'path': rel, 'old_sha256': sha(old.encode()),
                               'new_sha256': sha(new.encode()), 'finite_blocks': blocks})
for name, expected in protected.items():
    assert sha((base / name).read_bytes()) == expected, name
fast = base / 'TransparentFourthSccFast.lean'
receipt['equivalence_source'] = {'path': str(fast.relative_to(root)),
                                'sha256': sha(fast.read_bytes()), 'bytes': fast.stat().st_size}
(root / 'FAST_CERTIFICATE_DIFF.patch').write_text(''.join(diffs))
(root / 'FAST_CERTIFICATE_PREPARATION.json').write_text(json.dumps(receipt,indent=2)+'\n')
manifest = {}
for p in sorted(base.glob('*.lean')):
    b = p.read_bytes()
    manifest[str(p.relative_to(root))] = {'sha256': sha(b), 'bytes': len(b)}
mf = root / 'LEAN_FAST_DRAFT_MANIFEST.json'
mf.write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'equivalence': receipt['equivalence_source'],
                  'changed_rank_modules': len(changes),
                  'new_finite_blocks': sum(x[-1] for x in changes),
                  'source_manifest_sha256': sha(mf.read_bytes()),
                  'protected_sources_unchanged': True},indent=2))
