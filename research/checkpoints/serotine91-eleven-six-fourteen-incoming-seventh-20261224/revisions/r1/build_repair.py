from pathlib import Path
import difflib
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
AUTHOR = BASE.parent.parent
WORKSPACE = AUTHOR.parent.parent
FAILED = WORKSPACE / 'research_cache/original_incoming_seventh_074'
MODULE = 'P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh'
SOURCE_REL = 'actual-files/P196/Direct196Nongrowth/ElevenSixFourteenIncomingSeventh.lean'
EVIDENCE = 'modules/00-ElevenSixFourteenIncomingSeventh/evidence/'


def pin_bytes(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def save_json(name, value):
    path = BASE / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


original = (FAILED / SOURCE_REL).read_bytes()
assert pin_bytes(original) == {
    'bytes': 13879,
    'sha256': '7b1a9f9e713b72f9f50d6e6e2225a8325ebb1b32a7a19cfbf8d8c557ab08b482',
}
assert original == (AUTHOR / 'ElevenSixFourteenIncomingSeventh.lean.txt').read_bytes()

edits = [
    {
        'id': 'a5_fourteen_low_carry_split',
        'original_diagnostics': ['147:35'],
        'before': '  have a5Fourteen : a 5 = 14 := by omega\n',
        'after': '  have a5Fourteen : a 5 = 14 := by\n'
                 '    by_cases hzero : carry a 6 = 0 <;> omega\n',
        'existing_bound': 'aLow6Bound : carry a 6 ≤ 1',
    },
    {
        'id': 'f5_cases_low_carry_split',
        'original_diagnostics': ['155:35 first branch', '155:35 second branch'],
        'before': '  have f5Cases : f 5 = 6 ∨ f 5 = 15 := by\n'
                  '    rcases hf4 with hf8 | hf17 <;> omega\n',
        'after': '  have f5Cases : f 5 = 6 ∨ f 5 = 15 := by\n'
                 '    rcases hf4 with hf8 | hf17 <;>\n'
                 '      by_cases hzero : carry f 6 = 0 <;> omega\n',
        'existing_bound': 'fLow6Bound : carry f 6 ≤ 1',
    },
    {
        'id': 'a6_output_upper_low_carry_split',
        'original_diagnostics': ['178:41'],
        'before': '    · have hout : output a 6 ≤ 7 := by omega\n',
        'after': '    · have hout : output a 6 ≤ 7 := by\n'
                 '        by_cases hzero : carry a 7 = 0 <;> omega\n',
        'existing_bound': 'aLow7Bound : carry a 7 ≤ 1',
    },
]

old = original.decode()
new = old
for edit in edits:
    assert new.count(edit['before']) == 1, edit['id']
    new = new.replace(edit['before'], edit['after'], 1)
reversed_source = new
for edit in reversed(edits):
    assert reversed_source.count(edit['after']) == 1, edit['id']
    reversed_source = reversed_source.replace(edit['after'], edit['before'], 1)
assert reversed_source.encode() == original

source_name = 'ElevenSixFourteenIncomingSeventh.r1.lean.txt'
(BASE / source_name).write_text(new)
(BASE / 'SOURCE.diff').write_text(''.join(difflib.unified_diff(
    old.splitlines(keepends=True), new.splitlines(keepends=True),
    fromfile='original_2b24fa8/ElevenSixFourteenIncomingSeventh.lean',
    tofile=source_name,
)))

unchanged_files = ['ImportedAudit.lean.txt', 'ENDPOINTS.json']
for name in unchanged_files:
    (BASE / name).write_bytes((AUTHOR / name).read_bytes())

failed_files = [
    'publication-manifest.json', 'result.json',
    'modules/00-ElevenSixFourteenIncomingSeventh/result.json',
    EVIDENCE + 'compile.json', EVIDENCE + 'compile.log',
    'original_intake_ledger.json', 'FAILURE_FILES.json',
    SOURCE_REL, 'modules/00-ElevenSixFourteenIncomingSeventh/ImportedAudit.lean',
]
failure_pins = {}
for name in failed_files:
    data = (FAILED / name).read_bytes()
    destination = BASE / 'original_failure' / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(data)
    assert destination.read_bytes() == data
    failure_pins[name] = pin_bytes(data)

prior_review = (AUTHOR / 'direct_source_review.json').read_bytes()
prior_provenance = (AUTHOR / 'PROVENANCE.json').read_bytes()
for name, data in [('prior_source_review.json', prior_review),
                   ('prior_source_provenance.json', prior_provenance)]:
    (BASE / name).write_bytes(data)

metadata = json.loads((BASE / 'ENDPOINTS.json').read_text())
names = re.findall(r'^theorem (\w+)', new, re.M)
assert names == ['physical_three_growths_seventh',
                 'actual196_same_predecessors_seventh',
                 'actual196_seventh_restriction']


def header(source, name):
    start = source.index('theorem ' + name) + len('theorem ' + name)
    return source[start:source.index(' := by', start)]


def argument_names(signature):
    depth = 0
    groups = []
    start = None
    for i, char in enumerate(signature):
        if char == '(':
            if depth == 0:
                start = i
            depth += 1
        elif char == ')':
            depth -= 1
            if depth == 0:
                groups.append(signature[start + 1:i])
        elif char == ':' and depth == 0:
            break
    result = []
    for group in groups:
        match = re.match(r'\s*([A-Za-z0-9_ ]+)\s*:', group)
        assert match
        result.extend(match.group(1).split())
    return result


examples = []
for name in names:
    signature = header(new, name)
    assert signature == header(old, name)
    examples.append('example' + signature + ' :=\n  ' + MODULE + '.' + name
                    + ' ' + ' '.join(argument_names(signature)) + '\n')
assert examples == metadata['type_examples']
audit = (metadata['audit_header'] + '\n'.join(examples) + '\n' +
         ''.join('#print axioms ' + name + '\n' for name in metadata['endpoints']))
assert audit.encode() == (BASE / 'ImportedAudit.lean.txt').read_bytes()
assert pin_bytes(audit.encode()) == {
    'bytes': 3142,
    'sha256': '47c8fc6539217dd12888f54a43273162bff48744dbe37d1dcd6332a43e47fb09',
}
assert metadata['audit_layout'] == 'batched'
assert re.findall(r'^import (\S+)', new, re.M) == [
    'P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth']
assert not re.search(r'\b(sorry|admit|native_decide|run_tac|unsafe|by_contra)\b', new)
assert not re.search(r'^\s*axiom\b', new, re.M)
assert new.count('by_cases hzero : carry') == 3
assert new[:new.index(edits[0]['after'])] == old[:old.index(edits[0]['before'])]
assert new[new.index('  have eToU6 :='): ] == old[old.index('  have eToU6 :='): ]

compile_receipt = json.loads((FAILED / (EVIDENCE + 'compile.json')).read_text())
assert compile_receipt['exit_code'] == 1
assert compile_receipt['source_sha256'] == pin_bytes(original)['sha256']
assert compile_receipt['audit_source_sha256'] == pin_bytes(audit.encode())['sha256']
assert compile_receipt['log_sha256'] == failure_pins[EVIDENCE + 'compile.log']['sha256']
log = (FAILED / (EVIDENCE + 'compile.log')).read_text()
locations = re.findall(r'\.lean:(\d+:\d+): error: omega', log)
assert locations == ['147:35', '155:35', '155:35', '178:41']

static_checks = {
    'status': 'PASS_STATIC_EXACT_THREE_SITE_CARRY_SPLIT_FULL3_NO_NATIVE',
    'source': pin_bytes(new.encode()),
    'original_source': pin_bytes(original),
    'audit': pin_bytes(audit.encode()),
    'metadata': pin_bytes((BASE / 'ENDPOINTS.json').read_bytes()),
    'checks': {
        'all_three_replacements_unique': True,
        'reverse_transform_byte_exact': True,
        'all_three_public_signatures_byte_exact': True,
        'all_three_full_examples_regenerated': True,
        'full3_audit_regenerated_byte_exact': True,
        'sole_import_unchanged': True,
        'prior_source_review_and_provenance_preserved': True,
        'nine_original_failure_material_files_preserved_byte_exact': True,
        'four_error_locations_match_actual_log': True,
        'compile_receipt_matches_source_audit_and_log': True,
        'no_placeholder_or_native_tactic': True,
        'no_new_axiom': True,
        'no_new_public_assumption': True,
        'actual_wrappers_and_final_physical_tail_byte_exact': True,
    },
    'original_error_locations': locations,
    'native_executions': 0,
    'compiler_or_kernel_executions': 0,
    'new_inverse_queries': 0,
    'new_orbit_evaluations': 0,
    'ref_mutations': 0,
    'native_acceptance': False,
}
save_json('STATIC_CHECKS.json', static_checks)
save_json('PROVENANCE_R1.json', {
    'status': 'SOURCE_ONLY_NARROW_ORIGINAL_FAILURE_REPAIR_PENDING_ROOT_REVIEW',
    'module': MODULE,
    'original_source_owner': 'f9b937980168491933be13ba9127deeffc5c5be5',
    'original_candidate': '07419947d7b1cc4a03ef7399a2078e02be76dfc7',
    'actual_failure': {
        'carrier_commit': '2b24fa8ea97603bfb2bc2fad9f647e83d2978c9c',
        'run_id': 51815605585,
        'job_id': 160190446332,
        'original_native_executions': 1,
        'accepted_modules': 0,
        'compile_exit_code': 1,
        'compile_seconds': compile_receipt['seconds'],
        'replay_executed': False,
        'audit_executed': False,
        'original_error_locations': locations,
        'preserved_files': failure_pins,
    },
    'repair': {
        'method': 'Explicit zero/nonzero splits on three already-bounded binary carries.',
        'edits': edits,
        'public_signature_changes': 0,
        'audit_changes': 0,
        'metadata_changes': 0,
        'import_changes': 0,
        'actual_wrapper_changes': 0,
        'new_arithmetic_assumptions': 0,
    },
    'source': {'path': source_name, **pin_bytes(new.encode())},
    'audit': {'path': 'ImportedAudit.lean.txt', **pin_bytes(audit.encode())},
    'metadata': {'path': 'ENDPOINTS.json', **pin_bytes((BASE / 'ENDPOINTS.json').read_bytes())},
    'prior_source_review': {'path': 'prior_source_review.json', **pin_bytes(prior_review)},
    'prior_source_provenance': {'path': 'prior_source_provenance.json', **pin_bytes(prior_provenance)},
    'native_executions': 0,
    'compiler_or_kernel_executions': 0,
    'new_inverse_queries': 0,
    'new_orbit_evaluations': 0,
    'remote_requests': 0,
    'ref_mutations': 0,
    'native_acceptance': False,
    'acceptance_boundary': 'The original failure remains unaccepted. This revision has only local static checks; independent root review and a separately authorized original native gate remain required.',
})

freeze = {
    'status': static_checks['status'],
    'revision_directory': str(BASE),
    'files': {str(path.relative_to(BASE)): pin_bytes(path.read_bytes())
              for path in sorted(BASE.rglob('*'))
              if path.is_file() and path.name != 'FREEZE.json'},
    'native_acceptance': False,
}
save_json('FREEZE.json', freeze)
print(json.dumps({
    'status': static_checks['status'],
    'source': freeze['files'][source_name],
    'audit': freeze['files']['ImportedAudit.lean.txt'],
    'metadata': freeze['files']['ENDPOINTS.json'],
    'provenance': freeze['files']['PROVENANCE_R1.json'],
    'static_checks': freeze['files']['STATIC_CHECKS.json'],
    'diff': freeze['files']['SOURCE.diff'],
    'file_count': len(freeze['files']),
}, indent=2))
