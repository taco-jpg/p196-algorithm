from pathlib import Path
import datetime
import difflib
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(__file__).resolve().parent
EVIDENCE = ROOT / 'nonfull_b_sharp_controls_run51705308456/evidence'
original_path = EVIDENCE / 'frozen_packet/sources/P196Research13/BOriginalTime113.lean.txt'
audit_path = ROOT / 'p196_original_time113/BOriginalTime113.ImportedAudit.lean.txt'
log_path = EVIDENCE / 'logs/01_P196Research13.BOriginalTime113_compile.log'
receipt_path = EVIDENCE / 'receipt.json'


def identity(path):
    path = Path(path)
    raw = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}


original = original_path.read_bytes()
audit = audit_path.read_bytes()
log = log_path.read_bytes()
assert hashlib.sha256(original).hexdigest() == '21ec0d010a640ba4eab7971bce4a787cc3338295658247fa741cabef52889400'
assert hashlib.sha256(audit).hexdigest() == 'e084aa62fc049fde885e3a9160886cdf05773d7037dcb669f82f4c46a0e8c4d0'
source = original.decode()
old = '[List.mem_cons,List.mem_singleton]'
new = '[List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]'
assert source.count(old) == 3
candidate = source.replace(old, new)
assert candidate.replace(new, old) == source
declaration_source = re.sub(r'/\-[\s\S]*?\-/', '', source)
names = re.findall(r'^theorem\s+(\S+)', declaration_source, re.M)
assert names == ['actual_102_outer', 'actual_sharp_time113_impossible', 'actual_original_sharp_time_ge119']
for name in names:
    header = lambda body: re.search(r'^theorem ' + re.escape(name) + r'\s+([\s\S]+?) := by\n', body, re.M).group(1)
    assert header(source) == header(candidate), name
assert re.findall(r'^import.*$', source, re.M) == re.findall(r'^import.*$', candidate, re.M)
assert source[source.index('theorem actual_original_sharp_time_ge119'):] == candidate[candidate.index('theorem actual_original_sharp_time_ge119'):]
assert not re.search(r'\b(sorry|admit|native_decide)\b', candidate)
diagnostic = log.decode()
for text in [':55:39: error:', ':71:2: error:', ':94:58: error:', '∈ []']:
    assert text in diagnostic, text

files = [
    ('BOriginalTime113.original.lean.txt', original),
    ('BOriginalTime113.lean.txt', candidate.encode()),
    ('BOriginalTime113.ImportedAudit.lean.txt', audit),
    ('original_compile.log', log),
    ('source.diff', ''.join(difflib.unified_diff(source.splitlines(True), candidate.splitlines(True), fromfile='BOriginalTime113.original.lean.txt', tofile='BOriginalTime113.lean.txt')).encode()),
]
for name, raw in files:
    path = OUT / name
    assert not path.exists(), name
    path.write_bytes(raw)

raw_receipt = json.loads(receipt_path.read_text())
record = {
    'status': 'PROOF_LOCAL_SOURCE_REPAIR_NATIVE_PENDING',
    'prepared_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'original_run_id': 51705308456,
    'original_artifact_id': 17817165879,
    'original_artifact_sha256': '9463cdf64c04d1df06e38b463d6a517649c0ef4221909ded56e35243e4145402',
    'original_receipt': identity(receipt_path),
    'original_aggregate_status': raw_receipt.get('status'),
    'original_failed_source': identity(original_path),
    'original_full_audit': identity(audit_path),
    'original_compile_log': identity(log_path),
    'candidate_source': identity(OUT / 'BOriginalTime113.lean.txt'),
    'candidate_audit': identity(OUT / 'BOriginalTime113.ImportedAudit.lean.txt'),
    'diff': identity(OUT / 'source.diff'),
    'exact_patch': {'old': old, 'new': new, 'occurrences': 3},
    'diagnosed_failures': [
        {'original_line': 55, 'issue': 'h17 still contains singleton equality or empty-list membership'},
        {'original_line': 71, 'issue': 'h2 still contains an empty-list disjunct'},
        {'original_line': 94, 'issue': 'the fourth hp11 branch is a disjunction rather than an equality'}
    ],
    'public_theorem_types_unchanged': names,
    'all_imports_definitions_comments_and_other_proof_tokens_unchanged': True,
    'full_three_endpoint_audit_byte_identical': True,
    'failed_module_is_not_accepted': True,
    'sorryAx_in_failed_compiler_output_is_error_recovery_not_a_verified_result': True,
    'native_processes_in_repair': 0,
    'physical_queries_in_repair': 0,
    'ordinary_orbit_evaluations_in_repair': 0,
    'accepted_stage_repeats': 0,
    'script': identity(Path(__file__)),
}
path = OUT / 'repair_receipt.json'
assert not path.exists()
path.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'candidate': record['candidate_source'], 'audit': record['candidate_audit'], 'log': record['original_compile_log'], 'receipt': identity(path), 'original_receipt_keys': list(raw_receipt)}, indent=2))
