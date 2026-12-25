#!/usr/bin/env python3
"""Static source assembly only. No Lean, subprocess, network, or Git operation."""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parent / 'packet/sources/X07WideBMiddleFour.lean.txt'
EXPECTED = 'e4aca9871be1a169cfb543391d093e99c6e192b86d63029aa890e8c7cf7ff345'
STATUS = 'SOURCE_ONLY_NOT_COMPILED_NOT_AUTHORIZED_FOR_NATIVE'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def identity(path):
    data = path.read_bytes()
    return {'path': str(path), 'bytes': len(data), 'sha256': sha(data)}

raw = ORIGINAL.read_bytes()
assert sha(raw) == EXPECTED and len(raw) == 2651
text = raw.decode()
declaration = text.index('theorem four_digit_middle_cases\n')
proof = text.index(' := by\n', declaration) + len(' := by\n')
tail = text.index('\nend X07WideBMiddleFour', proof)
public_statement = text[declaration:proof].encode()
namespace_end = text.index('namespace X07WideBMiddleFour\n') + len('namespace X07WideBMiddleFour\n')
helpers = (HERE / 'helpers.lean.txt').read_text()
body = (HERE / 'proof_body.lean.txt').read_text()
candidate = text[:namespace_end] + '\n' + helpers + text[namespace_end:proof] + body + text[tail:]
target = HERE / 'X07WideBMiddleFour.lean'
target.write_text(candidate)
candidate_bytes = target.read_bytes()
candidate_declaration = candidate.index('theorem four_digit_middle_cases\n')
candidate_proof = candidate.index(' := by\n', candidate_declaration) + len(' := by\n')
assert candidate[candidate_declaration:candidate_proof].encode() == public_statement
assert candidate[candidate.index('\nend X07WideBMiddleFour', candidate_proof):] == text[tail:]
assert re.findall(r'^import\s+(.+)$', candidate, re.M) == ['Std']
assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', candidate)
assert not re.search(r'^set_option\b', candidate, re.M)
assert len(re.findall(r'^private theorem ', helpers, re.M)) == 21
assert len(re.findall(r'\bomega\b', helpers)) == 21
assert not re.search(r'\bomega\b', body)
assert sha(ORIGINAL.read_bytes()) == EXPECTED
receipt = {
    'schema': 'manager85-r57-core-proof-localization-static-v1',
    'status': STATUS,
    'source_author': '57',
    'native_calls': 0,
    'activation_authorized': False,
    'original': identity(ORIGINAL),
    'candidate': identity(target),
    'builder': identity(Path(__file__).resolve()),
    'helpers': identity(HERE / 'helpers.lean.txt'),
    'proof_body': identity(HERE / 'proof_body.lean.txt'),
    'complete_public_statement': {
        'bytes': len(public_statement),
        'sha256': sha(public_statement),
        'byte_identical': True,
        'endpoint': 'X07WideBMiddleFour.four_digit_middle_cases',
        'nat_parameters': 19,
        'explicit_premises': 22,
        'branch_equalities': [19, 19],
    },
    'static_checks': {
        'sole_import': 'Std',
        'private_helper_declarations': 21,
        'omega_only_in_private_helpers': True,
        'public_proof_omega_calls': 0,
        'original_omega_spellings': len(re.findall(r'\bomega\b', text[proof:tail])),
        'original_final_branch_goals_from_source': [19, 19],
        'no_admit_sorry_axiom_unsafe_or_option_change': True,
        'original_and_post_namespace_tail_unchanged': True,
    },
    'evidence_limit': 'Byte/schema checks only; Lean elaboration, strict-warning behavior, proof validity, replay, axioms, performance, and acceptance remain unverified.',
    'original_failure': {
        'provenance': 'Parent-observed native and outer-session results supplied in task message; this static audit did not reread or edit attempt records.',
        'attempt': 'core01_20261225T004305Z',
        'compile_returncode': -9,
        'compile_seconds': 805.872645460,
        'compile_log_bytes': 0,
        'generated_object': False,
        'replay_started': False,
        'audit_started': False,
        'outer_session': 74296,
        'outer_exit': 1,
        'kill_origin': 'UNKNOWN',
        'timeout_or_oom_cause_claimed': False,
    },
    'scope': 'An isolated proof-localization proposal for the same finite local carry theorem. No original input, source ownership, gates, selector, claim, authorization, or failed attempt changed. No P196 or actual196 conclusion is claimed.',
}
(HERE / 'candidate_static_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'status': STATUS, 'candidate': receipt['candidate'], 'receipt': identity(HERE / 'candidate_static_receipt.json')}, indent=2))
