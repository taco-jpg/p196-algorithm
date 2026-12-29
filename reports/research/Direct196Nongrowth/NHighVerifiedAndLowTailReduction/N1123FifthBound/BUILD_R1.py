"""Single data-only repair of the frozen source; no proof execution."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
old_root = root.parent
source_old = old_root / 'sources/P196/Direct196Nongrowth/N1123FifthUpperBound.lean'
audit_old = old_root / 'audit/ImportedAudit.lean'


def pin(text):
    raw = text.encode()
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}


old = source_old.read_text()
audit = audit_old.read_text()
assert pin(old)['git_blob'] == '7e62c676ad73512ea294f42fb240b656e9c41f47'
assert pin(audit)['git_blob'] == 'ea0c5ce4ad3cd8ebd6d9eb12f68f61dc8a39157d'
splices = [
    {'label': 'qualify inherited literal reuse after explicit normalization repair',
     'before': 'The eleven initial helpers are literal private-declaration reuse from exact\nNOneOneTwoTwoHighParents source a84482c676a766243dc33c533b774f435ab010f4.\n',
     'after': 'The initial helpers come from exact NOneOneTwoTwoHighParents source\na84482c676a766243dc33c533b774f435ab010f4. Ten are literal; growing_initial_profile\nadds one typed numeral balance after an inherited native failure was reported.\n'},
    {'label': 'known inherited cancellation at output index1',
     'before': "  have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 := by omega\n",
     'after': "  have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 := by\n    have hNumeralBalance :\n        1 + 10 * (carry q 2 + 1) = q 1 + 10 + 1 + backCarry q N 1 := hEq1\n    omega\n"},
    {'label': 'qualify new-body reuse boundary',
     'before': '/- The new arithmetic begins here. Earlier prefix112 proofs above are literal donor reuse. -/',
     'after': '/- The new arithmetic begins here. Earlier prefix112 proofs retain the explicit normalization repair above. -/'},
    {'label': 'new fourth cancellation in lower third-column phase',
     'before': '    · rw [h3,hQ2,hLow3,hBack2] at hEq\n      omega\n',
     'after': '    · rw [h3,hQ2,hLow3,hBack2] at hEq\n      have hNumeralBalance :\n          3 + 10 * (carry q 4 + 0) = q 3 + 2 + 0 + backCarry q N 3 := hEq\n      omega\n',
     'occurrence': 0},
    {'label': 'new fourth cancellation in upper third-column phase',
     'before': '    · rw [h3,hQ2,hLow3,hBack2] at hEq\n      omega\n',
     'after': '    · rw [h3,hQ2,hLow3,hBack2] at hEq\n      have hNumeralBalance :\n          3 + 10 * (carry q 4 + 1) = q 3 + 11 + 1 + backCarry q N 3 := hEq\n      omega\n',
     'occurrence': 0},
]
new = old
for index, splice in enumerate(splices):
    count = new.count(splice['before'])
    expected = 2 if index == 3 else 1
    assert count == expected, (splice['label'], count, expected)
    new = new.replace(splice['before'], splice['after'], 1)
inverse = new
for splice in reversed(splices):
    assert inverse.count(splice['after']) == 1
    inverse = inverse.replace(splice['after'], splice['before'], 1)
assert inverse == old
source_path = root / 'sources/P196/Direct196Nongrowth/N1123FifthUpperBound.lean'
audit_path = root / 'audit/ImportedAudit.lean'
for path, text in [(source_path, new), (audit_path, audit)]:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('x') as out:
        out.write(text)
delta = {'schema': 'direct386-N1123-normalization-r1-exact-delta-v1',
         'old_source': pin(old), 'selected_source': pin(new),
         'unchanged_audit': pin(audit), 'splices': splices,
         'inverse_restores_exact_old_source': True,
         'known_upstream_failure': 'd21613fe91312346c269dc319654f04e1ff2ddfd',
         'root_candidate_repair': 'd3daeeef993d769c1143b6c5bf3ed935c23708cd',
         'known_failure_scope': 'One copied growing_initial_profile cancellation; other upstream failures are outside this source.',
         'new_cancellation_precaution': 'Two new fourth-column cancellations receive explicit typed numeral balances.',
         'old_source_and_author120_preserved': True,
         'public_types_unchanged': True, 'native_here': 0}
with (root / 'DELTA.json').open('x') as out:
    out.write(json.dumps(delta, indent=2) + '\n')
data = {'schema': 'direct386-N1123-normalization-r1-construction-input-v1',
        'old_source': {'path': str(source_old), **pin(old), 'text': old},
        'selected_source': {'path': str(source_path), **pin(new), 'text': new},
        'audit': {'path': str(audit_path), **pin(audit), 'text': audit},
        'delta': delta, 'author120_complete': '0bc1a1a35839623045a3188e4c5da3941b88ab09',
        'source_constructions': 1, 'native': 0, 'old_comparisons': 0}
with (root / 'INPUT_R1.json').open('x') as out:
    out.write(json.dumps(data, indent=2) + '\n')
metadata = {'schema': 'direct386-N1123-normalization-r1-freeze-v1',
            'status': 'SOURCE_ONLY_UNCOMPILED_CORRECTED_INHERITED_FAILURE',
            'source': {'path': str(source_path), **pin(new)},
            'audit': {'path': str(audit_path), **pin(audit)},
            'delta': pin((root / 'DELTA.json').read_text()),
            'input': pin((root / 'INPUT_R1.json').read_text()),
            'public_arities': [5, 12, 0], 'source_constructions': 1,
            'old_author_comparison_replays': 0, 'native': 0}
with (root / 'METADATA_R1.json').open('x') as out:
    out.write(json.dumps(metadata, indent=2) + '\n')
print(json.dumps(metadata))
