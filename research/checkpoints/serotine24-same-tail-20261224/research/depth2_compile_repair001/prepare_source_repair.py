"""Preserve failed703e and make the single actual Lean deprecation repair."""
from pathlib import Path
import difflib
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/ee28969dc423')
OUT = Path(__file__).resolve().parent
ORIGINAL = ROOT / 'evidence/depth2_gate/source/P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion.lean'
EXPECTED = '703ea3e02342a4e087a239ea399114dbd6af7e37f710334a549b8a980fd45d7f'
SOURCE = OUT / 'P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion.lean'

def digest(data):
    return hashlib.sha256(data).hexdigest()

def keep(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, str(path)
    else:
        path.write_bytes(data)

old = ORIGINAL.read_bytes()
assert digest(old) == EXPECTED
before = b'              apply List.length_eq_zero.mp\n'
after = b'              apply List.length_eq_zero_iff.mp\n'
assert old.count(before) == 1
new = old.replace(before, after, 1)
assert len(new) == len(old) + 4
headers = lambda data: re.findall(rb'^theorem\b.*?:=\s*by\b', data, re.M | re.S)
assert headers(old) == headers(new) and len(headers(new)) == 31
rows = lambda data: data.split(b'def domainRows : List (List Nat) := ', 1)[1].split(b'\n]\n\n', 1)[0] + b'\n]'
assert rows(old) == rows(new)
imports = lambda data: re.findall(rb'^import (\S+)\s*$', data, re.M)
prints = lambda data: re.findall(rb'^#print axioms (\S+)\s*$', data, re.M)
assert imports(old) == imports(new) and prints(old) == prints(new) and len(prints(new)) == 8
patch = ''.join(difflib.unified_diff(old.decode().splitlines(True), new.decode().splitlines(True),
    fromfile='failed703e/EightBulkWidthTwoActualInletPathExclusion.lean.txt',
    tofile='repair001/EightBulkWidthTwoActualInletPathExclusion.lean.txt')).encode()
assert len(re.findall(rb'^@@ ', patch, re.M)) == 1
keep(OUT / 'history/703ea3e02342-failed-source.lean.txt', old)
keep(SOURCE, new)
keep(OUT / 'source_repair.patch', patch)
log = ROOT / 'evidence/depth2_run_51663436079/snapshot/gate/attempts/compile/attempt001/native.log'
assert digest(log.read_bytes()) == '5a8d76c78de67f22650a958d3af776c0d9b2e52209369f864c5f3e220dcfca66'
record = {'schema': 'p196-depth2-single-deprecation-repair-v1',
    'status': 'SOURCE_REPAIR_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE',
    'failed_source': str(ORIGINAL), 'failed_source_sha256': EXPECTED,
    'repaired_source': str(SOURCE), 'repaired_source_sha256': digest(new),
    'repaired_source_bytes': len(new), 'diff_sha256': digest(patch), 'patch_hunks': 1,
    'changed_line': 430, 'before': 'apply List.length_eq_zero.mp',
    'after': 'apply List.length_eq_zero_iff.mp',
    'actual_diagnostic': 'List.length_eq_zero has been deprecated: use List.length_eq_zero_iff instead',
    'actual_failed_run': 51663436079, 'actual_failed_job': 159698007823,
    'actual_failed_head': 'eb1b10c0e5c4b606ae82e5a39f3aeac5faa8c84a',
    'actual_failed_artifact': 17800345329,
    'actual_failed_artifact_sha256': '4ac897d9db165db8c74ee2e2f36e8fa269f6f8fef20bdd9ba0870f9578c9a883',
    'actual_failed_log': str(log), 'actual_failed_log_sha256': digest(log.read_bytes()),
    'all31_theorem_statements_byte_identical': True, 'all8_print_commands_byte_identical': True,
    'literal_domains_byte_identical': True, 'literal_domains_sha256': digest(rows(new)),
    'imports_byte_identical': True, 'native_processes_launched': 0,
    'old_proofs_rebuilt': 0, 'old_proofs_replayed': 0, 'graph_queries': 0, 'proof_credit': 0}
keep(OUT / 'source_repair.json', (json.dumps(record, indent=2, sort_keys=True) + '\n').encode())
assert digest(ORIGINAL.read_bytes()) == EXPECTED
print(json.dumps({'source_sha256': digest(new), 'source_bytes': len(new),
    'patch_sha256': digest(patch), 'repair_record_sha256': digest((OUT/'source_repair.json').read_bytes()),
    'native_processes_launched': 0}))
