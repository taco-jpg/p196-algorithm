#!/usr/bin/env python3
"""Static source/API checks for the isolation actual binding; no Lean invocation."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/472fcb6ef11b/rup_batch')
HERE = ROOT / 'isolation2_review'
SOURCE = HERE / 'source_inputs/OuterElevenNineHundredIsolation.lean.txt'
AUDIT = HERE / 'source_inputs/ImportedAudit.lean.txt'
SHARP = ROOT / 'prior119_consumer3_review/source_inputs/sources/OuterElevenNineActualSecondCorrelations.lean.txt'
HEAD117 = ROOT / 'head117_review/source_inputs/OuterElevenSevenPriorNongrowth.lean.txt'
FOUNDATION = ROOT / 'prior119_review/api_sources/LychrelDigitSums.lean.txt'
OUT = HERE / 'actual_binding'
NAME = 'actual196_prior119_hundred_isolated'
NS = 'P196.Actual196NongrowthAdjacency.OuterElevenNineHundredIsolation'

def pin(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data),
            'sha256': hashlib.sha256(data).hexdigest()}

for path, expected in [
    (SOURCE, 'a5f605501069ebf4a73da9122d97dbf7424b35ee019b3238081cf7213b24f4cc'),
    (AUDIT, '9c55f75fdb0d4445d7339a35bd31cd0948a3bb4632d10772e417fcbbfab5847e'),
    (SHARP, 'f224e04807438de88dd74000ffaab6808926cae3dd23d2360552d4cc0198920f'),
    (HEAD117, 'f618453e5881e9ec0d432a003a3f24d268d64f3c5131df7956ed6b6455d401d6'),
    (FOUNDATION, 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')]:
    assert pin(path)['sha256'] == expected
source, audit, sharp, head117, foundation = [p.read_text() for p in [SOURCE, AUDIT, SHARP, HEAD117, FOUNDATION]]

def header(text, name):
    start = re.search(r'^theorem ' + re.escape(name) + r'\b', text, re.M).start()
    return text[start:text.index(':=', start)]

def definition(text, name):
    start = re.search(r'^def ' + re.escape(name) + r'\b', text, re.M).start()
    assignment = text.index(':=', start)
    tail = text[assignment + 2:]
    end = re.search(r'^(/--|private theorem |theorem |def |#print |end )', tail, re.M)
    return {'header': text[start:assignment], 'body': tail[:end.start()].strip()}

def normalize(text):
    return ''.join(text.split())

source_header = header(source, NAME)
tail = source_header[len('theorem ' + NAME):].strip()
groups = []
while tail.startswith('('):
    depth = 0
    for index, char in enumerate(tail):
        depth += (char == '(') - (char == ')')
        if depth == 0:
            groups.append(tail[:index + 1])
            tail = tail[index + 1:].strip()
            break
assert tail.startswith(':')
result_type = tail[1:].strip()
isolated = definition(source, 'Earlier119IsolatedClock')
assert result_type == 'Earlier119IsolatedClock t W g'
assert isolated['body'].startswith('Earlier119SharpenedSecondClock t W g ∧')
premises = [g[1:-1].split(':', 1)[1].strip() for g in groups[2:]]
expanded = 'example : ∀ ' + ' '.join(groups[:2]) + ', ' + ' → '.join(premises) + ' → ' + isolated['body']
start = re.search(r'^example\b', audit, re.M).start()
assignment = audit.index(':=', start)
actual_type = audit[start:assignment]
after = audit[assignment + 2:]
binding = after[:re.search(r'^example\b', after, re.M).start()].strip()
assert binding == NAME
assert normalize(expanded) == normalize(actual_type)

start = source.index('theorem ' + NAME)
end = source.index('theorem complete119_first_hit_isolated_prior_classification')
scope = source[start:end]
checks = {
    'original_hfull_retained': 'refine ⟨hfull, ?_⟩' in scope,
    'supplied_u_and_s_introduced': 'intro u A hu cu s D hs' in scope,
    'same_classifier_instantiation': 'hfull.2 u A hu v B hv r C hr' in scope,
    'fixed_middle_orbit_rows': 'canonical_exists (orbit 196 (t-5))' in scope and 'canonical_exists (orbit 196 (t-4))' in scope,
    'two_zero_carry_cases': scope.count('have hzero := hc.1') == 2,
    'same_U_head_and_second': '(t-6) u A (by omega) hu hu0 htrip.1 s D hs\'' in scope,
    'only_predecessor_time_rewrite': 'rw [show (t-6)-3 = t-9 by omega]' in scope}
assert all(checks.values())
without_comments = re.sub(r'/-.*?-/', '', scope, flags=re.S)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s', without_comments, re.M)

record = {
    'schema': 'p196-isolation-actual-binding-source-contract-v1',
    'status': 'SOURCE_CONTRACT_MATCH_NATIVE_PENDING',
    'source': pin(SOURCE), 'audit': pin(AUDIT),
    'endpoint': NS + '.' + NAME, 'source_header': source_header,
    'data_binders': groups[:2], 'premise_binders': groups[2:],
    'exact_isolation_definition': isolated,
    'isolation_expanded_type': expanded, 'actual_audit_type': actual_type,
    'audit_binding': binding, 'comparison': 'MATCH_AFTER_WHITESPACE_ONLY',
    'normalized_type_sha256': hashlib.sha256(normalize(expanded).encode()).hexdigest(),
    'source_contract_checks': checks,
    'consumed_sources': [pin(SHARP), pin(HEAD117), pin(FOUNDATION)],
    'consumed_public_signatures': {
        'P196.Actual196NongrowthAdjacency.OuterElevenNineActualSecondCorrelations.actual196_sharpened_prior119_classifier': header(sharp, 'actual196_sharpened_prior119_classifier'),
        'P196.Actual196NongrowthAdjacency.OuterElevenSevenPriorNongrowth.actual196_head117_prior_first_nongrowth': header(head117, 'actual196_head117_prior_first_nongrowth'),
        'DecimalDigits.canonical_exists': header(foundation, 'canonical_exists'),
        'DecimalDigits.orbit_positive': header(foundation, 'orbit_positive')},
    'consumed_exact_definitions': {
        'Earlier119SharpenedSecondClock': definition(sharp, 'Earlier119SharpenedSecondClock'),
        'CanonicalSharpenedClockCases': definition(sharp, 'CanonicalSharpenedClockCases')},
    'native_invocations': 0, 'source_edits': 0, 'proof_acceptance_claimed': False,
    'first_hit_endpoint_reviewed_here': False,
    'imported_proof_bodies_reproved_or_re_reviewed': False}
path = OUT / 'consumed_types.json'
path.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps(pin(path)))
