#!/usr/bin/env python3
"""Static comparison of the first two exported types; never invokes Lean."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/472fcb6ef11b/rup_batch')
HERE = ROOT / 'prior119_consumer3_review'
SOURCE = HERE / 'source_inputs/sources/OuterElevenNineActualSecondCorrelations.lean.txt'
AUDIT = HERE / 'source_inputs/sources/ImportedAudit.lean.txt'
OUT = HERE / 'canonical_actual_review'
NAMES = ['canonical_three_preceding_second_correlations', 'actual196_sharpened_prior119_classifier']
NAMESPACE = 'P196.Actual196NongrowthAdjacency.OuterElevenNineActualSecondCorrelations'

def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()

def pin(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}

source, audit = SOURCE.read_text(), AUDIT.read_text()
assert digest(source) == 'f224e04807438de88dd74000ffaab6808926cae3dd23d2360552d4cc0198920f'
assert digest(audit) == '4a41f06732ec7cdad18a1987c506bcce296e76e2723fa7a38c84c88151ca54f1'
prior_path = ROOT / 'prior119_review/canonical_review/exported_types.json'
api_path = ROOT / 'prior119_consumer/api_inputs/API_HANDOFF.json'
assert pin(prior_path)['sha256'] == 'a74e1b28287f8385acb73c4851b0bff637487005a49d3c7d25155b6935fb100b'
assert pin(api_path)['sha256'] == '3ef930ad668b56073b57ed2f0c6d69cfb02948543d3c39e036977b8c52f357b9'
prior = json.loads(prior_path.read_text())
api = json.loads(api_path.read_text())
triple_defs = api['modules'][0]['definitions']

def source_definition(name):
    start = re.search(r'^def ' + re.escape(name) + r'\b', source, re.M).start()
    assignment = source.index(':=', start)
    rest = source[assignment + 2:]
    end = re.search(r'^(/--|private theorem |theorem |def |#print |end )', rest, re.M)
    return {'header': source[start:assignment], 'body': rest[:end.start()].strip()}

defs = {name: source_definition(name) for name in [
    'CanonicalCorrelatedClockCases', 'CanonicalSharpenedClockCases', 'Earlier119SharpenedSecondClock']}

def wrap_first_forall(text):
    offset = text.index('∀')
    return text[:offset] + '(' + text[offset:] + ')'

def expand_triples(text):
    for suffix in ['000', '010', '100']:
        body = triple_defs['Triples' + suffix].split(':=', 1)[1].strip()
        for variable, actual in [('a', 'columnSum u A 1'), ('b', 'columnSum v B 1'), ('c', 'columnSum r C 1')]:
            body = re.sub(r'\b' + variable + r'\b', actual, body)
        text = text.replace('Triples' + suffix + ' (columnSum u A 1) (columnSum v B 1) (columnSum r C 1)', '(' + body + ')')
    return text

def expand(text):
    actual_body = wrap_first_forall(defs['Earlier119SharpenedSecondClock']['body'])
    text = text.replace('Earlier119SharpenedSecondClock t W g', '(' + actual_body + ')')
    old_body = wrap_first_forall(prior['definitions']['Earlier119Clock']['body'])
    text = text.replace('Earlier119Clock t W g', '(' + old_body + ')')
    for name in ['CanonicalCorrelatedClockCases', 'CanonicalSharpenedClockCases']:
        text = text.replace(name + ' u v r A B C W', '(' + expand_triples(defs[name]['body']) + ')')
    return text.replace('CanonicalClockCases u v r A B C W', '(' + prior['definitions']['CanonicalClockCases']['body'] + ')')

def normalize(text):
    """Remove whitespace and double enclosure only; preserve logical grouping."""
    text = ''.join(text.split())
    while True:
        stack, matching = [], {}
        for i, char in enumerate(text):
            if char == '(':
                stack.append(i)
            elif char == ')':
                assert stack
                matching[stack.pop()] = i
        assert not stack
        removable = next((i for i, j in matching.items() if i + 1 in matching and matching[i + 1] == j - 1), None)
        if removable is None:
            return text
        closing = matching[removable]
        text = text[:removable] + text[removable + 1:closing] + text[closing + 1:]

def header_parts(name):
    start = source.index('theorem ' + name + '\n')
    header = source[start:source.index(':=', start)]
    tail = header[len('theorem ' + name):].strip()
    groups = []
    while tail.startswith('('):
        depth = 0
        for i, char in enumerate(tail):
            depth += (char == '(') - (char == ')')
            if depth == 0:
                groups.append(tail[:i + 1])
                tail = tail[i + 1:].strip()
                break
    assert tail.startswith(':')
    return header, groups, tail[1:].strip()

examples = [audit[m.start():audit.index(':=', m.start())] for m in re.finditer(r'^example\b', audit, re.M)]
assert len(examples) == 3
records = []
for index, name in enumerate(NAMES):
    header, groups, result = header_parts(name)
    data_count = [3, 2][index]
    hypothesis_types = [group[1:-1].split(':', 1)[1].strip() for group in groups[data_count:]]
    expanded = 'example : ∀ ' + ' '.join(groups[:data_count]) + ', ' + ' → '.join(hypothesis_types) + ' → (' + expand(result) + ')'
    left, right = normalize(expanded), normalize(examples[index])
    if left != right:
        offset = next((i for i, (a, b) in enumerate(zip(left, right)) if a != b), min(len(left), len(right)))
        raise AssertionError((name, offset, left[max(0, offset - 80):offset + 160], right[max(0, offset - 80):offset + 160]))
    records.append({'name': NAMESPACE + '.' + name, 'source_header': header,
                    'source_header_sha256': digest(header), 'data_binders': groups[:data_count],
                    'named_premise_binders': groups[data_count:], 'fully_expanded_audit_form': expanded,
                    'actual_audit_example': examples[index],
                    'full_type_comparison': 'MATCH_AFTER_WHITESPACE_AND_REDUNDANT_DOUBLE_ENCLOSURE',
                    'normalized_type_sha256': digest(left)})

generic = defs['CanonicalCorrelatedClockCases']['body']
sharpened = defs['CanonicalSharpenedClockCases']['body']
old = 'Triples100 (columnSum u A 1) (columnSum v B 1) (columnSum r C 1)'
new = '(columnSum u A 1 = 7 ∧ columnSum v B 1 = 9 ∧ columnSum r C 1 = 9)'
assert generic.count(old) == 1
assert normalize(generic.replace(old, new)) == normalize(sharpened)
assert defs['Earlier119SharpenedSecondClock']['body'].startswith('Earlier119Clock t W g ∧')
prefix = source[:source.index('theorem complete119_first_hit_sharpened_prior_classification')]
assert 'canonical_iter_agree' not in prefix and 'have halign (k : Nat)' in prefix
assert 'actual196_after_two_no_head_eleven_sixteen\n      (t-6) u A (by omega) hu hu0' in prefix
without_comments = re.sub(r'/-.*?-/', '', prefix, flags=re.S)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s', without_comments, re.M)
record = {
    'schema': 'p196-prior119-sharpened-canonical-actual-two-exported-types-v1',
    'status': 'PASSED_STATIC_FULL_TYPE_COMPARISONS_NATIVE_PENDING',
    'source': pin(SOURCE), 'audit': pin(AUDIT), 'reviewed_endpoint_count': 2,
    'third_endpoint_reviewed_here': False,
    'reused_prior_types': pin(prior_path), 'reused_correlation_ancestry_API': pin(api_path),
    'definitions': defs, 'endpoints': records,
    'generic_triplet_count': 8, 'actual_retained_triplet_count': 7,
    'only_definition_change': 'Triples100 is replaced by (7,9,9) in the actual sharpened predicate.',
    'old_Earlier119Clock_retained_as_first_conjunct': True,
    'private_cross_module_helper_used': False,
    'native_invocations': 0, 'source_edits': 0, 'proof_acceptance_claimed': False}
path = OUT / 'exported_types.json'
path.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(pin(path)))
