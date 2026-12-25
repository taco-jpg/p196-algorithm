from pathlib import Path
import datetime
import difflib
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(__file__).resolve().parent
original_path = ROOT / 'p196_original_time119/BOriginalTime119.lean.txt'
audit_path = ROOT / 'p196_original_time119/BOriginalTime119.ImportedAudit.lean.txt'
observed_log_path = ROOT / 'nonfull_b_sharp_controls_run51705308456/evidence/logs/01_P196Research13.BOriginalTime113_compile.log'


def identity(path):
    path = Path(path)
    raw = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}


original = original_path.read_bytes()
audit = audit_path.read_bytes()
assert hashlib.sha256(original).hexdigest() == '8149bb664ff6339fc1bcc29a89884ee745e0b6e16feaafc160f0dee09cf15a90'
assert hashlib.sha256(audit).hexdigest() == '7360f729f92354212eec037546a28ffc9632114c88c893716fa390a38abbb2db'
assert identity(observed_log_path)['sha256'] == '627170a8c1b60be3953f0a10efd836e84190273624c96c09acedc21653962120'
source = original.decode()
old = 'simpa only [List.mem_cons,List.mem_singleton] using h\n'
new = 'simpa only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] using h\n'
assert source.count(old) == 1
candidate = source.replace(old, new)
assert candidate.replace(new, old) == source
names = re.findall(r'^theorem\s+(\S+)', re.sub(r'/\-[\s\S]*?\-/', '', source), re.M)
assert names == ['actual_105_outer_ge10', 'actual_sharp_time119_impossible', 'actual_original_sharp_time_ge125', 'actual_original_sharp_from100_time125_window']
for name in names:
    header = lambda body: re.search(r'^theorem ' + re.escape(name) + r'\s+([\s\S]+?) := by\n', body, re.M).group(1)
    assert header(source) == header(candidate), name
assert re.findall(r'^import.*$', source, re.M) == re.findall(r'^import.*$', candidate, re.M)
assert not re.search(r'\b(sorry|admit|native_decide)\b', candidate)
assert '    simp only [List.mem_cons,List.mem_singleton]\n    omega\n' in candidate

files = [
    ('BOriginalTime119.original.lean.txt', original),
    ('BOriginalTime119.lean.txt', candidate.encode()),
    ('BOriginalTime119.ImportedAudit.lean.txt', audit),
    ('source.diff', ''.join(difflib.unified_diff(source.splitlines(True), candidate.splitlines(True), fromfile='BOriginalTime119.original.lean.txt', tofile='BOriginalTime119.lean.txt')).encode()),
]
for name, raw in files:
    path = OUT / name
    assert not path.exists(), name
    path.write_bytes(raw)

record = {
    'status': 'PREDICTIVE_SOURCE_COMPATIBILITY_CORRECTION_NATIVE_PENDING',
    'prepared_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'observed_other_module_run_id': 51705308456,
    'observed_other_module_failure_log': identity(observed_log_path),
    'original_time119_source': identity(original_path),
    'original_time119_full_audit': identity(audit_path),
    'candidate_source': identity(OUT / 'BOriginalTime119.lean.txt'),
    'candidate_audit': identity(OUT / 'BOriginalTime119.ImportedAudit.lean.txt'),
    'diff': identity(OUT / 'source.diff'),
    'exact_patch': {'original_line': 51, 'old': old, 'new': new, 'occurrences': 1},
    'compatibility_reason': 'The exact actual_102_outer disjunction has two equality alternatives. The unrun h0 conversion expands list membership and otherwise retains an empty-list alternative, the same API normalization mismatch observed in Time113.',
    'time119_prior_native_attempts': 0,
    'time119_native_failure_asserted': False,
    'public_theorem_types_unchanged': names,
    'other_simp_site_at_line30_unchanged': True,
    'all_imports_definitions_comments_and_other_proof_tokens_unchanged': True,
    'full_four_endpoint_audit_byte_identical': True,
    'native_processes_in_repair': 0,
    'physical_queries_in_repair': 0,
    'ordinary_orbit_evaluations_in_repair': 0,
    'accepted_stage_repeats': 0,
    'script': identity(Path(__file__)),
}
path = OUT / 'repair_receipt.json'
assert not path.exists()
path.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({'candidate': record['candidate_source'], 'audit': record['candidate_audit'], 'receipt': identity(path)}, indent=2))
