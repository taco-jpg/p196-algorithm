#!/usr/bin/env python3
"""Source-only head117 canonical/actual contract comparison; never invokes Lean."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/472fcb6ef11b/rup_batch')
HERE = ROOT / 'head117_review'
SOURCE = HERE / 'source_inputs/OuterElevenSevenPriorNongrowth.lean.txt'
AUDIT = HERE / 'source_inputs/ImportedAudit.lean.txt'
OUT = HERE / 'canonical_actual'
API = ROOT / 'prior119_review/canonical_review/imported_api.json'
NAMESPACE = 'P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorNongrowth'
NAMES = ['canonical_head117_three_step_initial_nongrowth',
         'actual196_head117_prior_first_nongrowth']

def pin(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data),
            'sha256': hashlib.sha256(data).hexdigest()}

def normalize(text):
    return ''.join(text.split())

assert pin(SOURCE)['sha256'] == 'f618453e5881e9ec0d432a003a3f24d268d64f3c5131df7956ed6b6455d401d6'
assert pin(AUDIT)['sha256'] == '7035a695b52d45529fcdf861ea3c6e46c59eba1af48d1549a61f793cfe84c170'
assert pin(API)['sha256'] == '9c8ab2162d864b9a44ea49bd6251360e2b1390c42566e118f4ce831fbaf3cb9f'
source, audit = SOURCE.read_text(), AUDIT.read_text()
api = json.loads(API.read_text())

def declaration_header(name, private=False):
    marker = ('private ' if private else '') + 'theorem ' + name
    start = re.search(r'^' + re.escape(marker) + r'\b', source, re.M).start()
    return source[start:source.index(':=', start)]

def header_parts(name):
    header = declaration_header(name)
    tail = header[len('theorem ' + name):].strip()
    groups = []
    while tail.startswith('('):
        depth = 0
        for offset, char in enumerate(tail):
            depth += (char == '(') - (char == ')')
            if depth == 0:
                groups.append(tail[:offset + 1])
                tail = tail[offset + 1:].strip()
                break
    assert tail.startswith(':')
    return header, groups, tail[1:].strip()

example_records = []
for match in re.finditer(r'^example\b', audit, re.M):
    assignment = audit.index(':=', match.start())
    rest = audit[assignment + 2:]
    end = re.search(r'^(?:example|#print)\b', rest, re.M)
    example_records.append({'type': audit[match.start():assignment],
                            'binding': rest[:end.start() if end else None].strip()})
assert len(example_records) == 3
records = []
for audit_index, name in enumerate(NAMES, 1):
    header, groups, result = header_parts(name)
    premises = [group[1:-1].split(':', 1)[1].strip() for group in groups[3:]]
    expected = 'example : ∀ ' + ' '.join(groups[:3]) + ', ' + ' → '.join(premises) + ' → ' + result
    actual = example_records[audit_index]
    assert actual['binding'] == name
    assert normalize(expected) == normalize(actual['type']), name
    records.append({'name': NAMESPACE + '.' + name, 'source_header': header,
                    'data_binders': groups[:3], 'premise_binders': groups[3:],
                    'full_arrow_form': expected, 'actual_audit_type': actual['type'],
                    'audit_binding': actual['binding'],
                    'comparison': 'MATCH_AFTER_WHITESPACE_ONLY',
                    'normalized_type_sha256': hashlib.sha256(normalize(expected).encode()).hexdigest()})

scope = source[source.index('theorem ' + NAMES[0]):source.index('#print axioms')]
without_comments = re.sub(r'/-.*?-/', '', scope, flags=re.S)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s', without_comments, re.M)
assert re.findall(r'^import (.+)$', source, re.M) == ['P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction']
assert 'canonical_columns_agree (orbit n 3)\n    f e (iterPairs q L 3).1 N hf he' in scope
assert '(hrep i (by omega)).symm.trans (hcols i (by omega))' in scope
assert '(LychrelCertificates.orbit_add 196 (t-3) 3).symm' in scope
assert '(orbit 196 (t-3)) u d A L hu hend h0 h1' in scope

record = {
    'schema': 'p196-head117-canonical-actual-source-contract-v1',
    'status': 'SOURCE_CONTRACT_MATCH_NATIVE_PENDING',
    'source': pin(SOURCE), 'audit': pin(AUDIT), 'reused_API_record': pin(API),
    'reviewed_endpoints': records,
    'raw_first_endpoint_body_reviewed_here': False,
    'same_file_consumed_headers': {
        'eleven_width': declaration_header('eleven_width', private=True),
        'three_step_head117_initial_nongrowth': declaration_header('three_step_head117_initial_nongrowth')},
    'reused_public_API_headers': {
        'DecimalDigits.Canonical': api['foundation_headers']['Canonical'],
        'NormalizationBridge.canonical_admissible': api['foundation_headers']['canonical_admissible'],
        'OverflowCarryNormalization.iterPairs_representation': api['foundation_headers']['iterPairs_representation'],
        'DecimalPrefixObstruction.canonical_columns_agree': api['prefix_uniqueness_header'],
        'LychrelCertificates.orbit_add': api['foundation_headers']['orbit_add']},
    'independent_initial_final_widths': True,
    'final_width_at_least_two_is_derived_not_assumed': True,
    'no_added_initial_width_lower_bound': True,
    'actual_predecessor_universally_quantified': True,
    'actual_time_lower_bound': 3,
    'native_invocations': 0, 'source_edits': 0, 'proof_acceptance_claimed': False}
path = OUT / 'exported_types.json'
path.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(pin(path)))
