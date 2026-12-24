#!/usr/bin/env python3
"""Read-only source/type comparisons; no Lean import, execution or proof checking."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/472fcb6ef11b/rup_batch/prior119_review')
SOURCE = ROOT / 'source_inputs/sources/OuterElevenNinePriorCanonical.lean.txt'
AUDIT = ROOT / 'source_inputs/sources/CanonicalImportedAudit.lean.txt'
NAMESPACE = 'P196.Actual196NongrowthAdjacency.OuterElevenNinePriorCanonical'


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def pin(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


source = SOURCE.read_text()
audit = AUDIT.read_text()
assert sha(source) == 'a67d5d16175fa85c6df98d43c836094e05bbf99dfe0f5245a2ee0d5d3a313017'
assert sha(audit) == 'ab0c9077d1784c0b32a8e477e53a28df79aef3bebb6761e4d44a82c4e4ac5adb'


def definition(name):
    start = source.index('def ' + name + ' ')
    assignment = source.index(':=', start)
    rest = source[assignment + 2:]
    end = re.search(r'^(/--|private theorem |theorem |def |#print |end )', rest, re.M)
    body = rest[:end.start()].strip() if end else rest.strip()
    return {'header': source[start:assignment], 'body': body}


definitions = {name: definition(name) for name in ['CanonicalClockCases', 'Earlier119Clock']}
endpoint_names = ['canonical_three_preceding_clock_classifier',
                  'actual196_three_preceding_clock_classifier']
audit_headers = []
for match in re.finditer(r'^example\b', audit, re.M):
    audit_headers.append(audit[match.start():audit.index(':=', match.start())])
assert len(audit_headers) == 2
normalize = lambda text: ''.join(text.split())
rows = []
for name, expected in zip(endpoint_names, audit_headers):
    start = source.index('theorem ' + name + '\n')
    header = source[start:source.index(':=', start)]
    expanded = header.replace('theorem ' + name, 'example', 1)
    expanded = expanded.replace('Earlier119Clock t W g',
                                '(' + definitions['Earlier119Clock']['body'] + ')')
    expanded = expanded.replace('CanonicalClockCases u v r A B C W',
                                '(' + definitions['CanonicalClockCases']['body'] + ')')
    assert normalize(expanded) == normalize(expected), name
    rows.append({'name': NAMESPACE + '.' + name,
                 'source_header': header, 'source_header_sha256': sha(header),
                 'expanded_header': expanded, 'audit_header': expected,
                 'audit_header_sha256': sha(expected),
                 'expanded_type_matches_audit': True})

for text in [source, audit]:
    assert re.findall(r'^#print axioms (\S+)', text, re.M) == endpoint_names
source_without_comments = re.sub(r'/-.*?-/', '', source, flags=re.S)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',
                     source_without_comments, re.M)
helper_start = source.index('private theorem canonical_iter_agree')
helper_header = source[helper_start:source.index(':=', helper_start)]

record = {
    'schema': 'p196-prior119-canonical-two-exact-exported-types-v1',
    'status': 'PASSED_TEXTUAL_FULL_TYPE_COMPARISON_NATIVE_PENDING',
    'source': pin(SOURCE), 'audit': pin(AUDIT),
    'namespace': NAMESPACE, 'endpoint_count': 2,
    'definitions': definitions, 'endpoints': rows,
    'private_helper_header': helper_header,
    'actual_row_times': {'U': 't - 6', 'T': 't - 5', 'R': 't - 4', 'Q': 't - 3'},
    'clock_cases': [
        {'clock': '000', 'outer_coefficients_UTR': [1, 2, 5],
         'widths': ['B = A', 'C = A', 'W = A']},
        {'clock': '010', 'outer_coefficients_UTR': [7, 14, 5],
         'widths': ['B = A', 'C = A + 1', 'W = A + 1']},
        {'clock': '100', 'outer_coefficients_UTR': [11, 2, 5],
         'widths': ['B = A + 1', 'C = A + 1', 'W = A + 1']}
    ],
    'native_invocations': 0, 'source_changes': 0,
    'proof_acceptance_claimed': False,
}
path = ROOT / 'canonical_review/exported_types.json'
path.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(pin(path)))
