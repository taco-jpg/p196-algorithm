from pathlib import Path
import hashlib, json, re

root = Path(__file__).resolve().parent
original_path = root.parent / 'saved104_hosted/restored/sources/P196/PaperQuadraticParity/Saved104/Certificates.lean.txt'
original = original_path.read_text()
assert hashlib.sha256(original.encode()).hexdigest() == 'bf64653f4ac06b58d6b41c07ac052ca56c066719045e1a7cbd9d8fa8064b132a'
(root / 'original_timeout_Certificates.lean.txt').write_text(original)
start = original.index('  have hcases :')
end = original.index('\ntheorem certificate_support', start)
old_dispatch = original[start:end]
branches = re.findall(r'^  · (.+)$', old_dispatch, re.M)
assert len(branches) == 176
assert sum(x == 'decide +kernel' for x in branches) == 72
assert sum(x.startswith('exact dual_') for x in branches) == 104
for i, body in enumerate(branches):
    assert body == 'decide +kernel' or body == f'exact dual_{i:03d}'
dispatch = '  match hval : i with\n' + ''.join(f'  | {i} => {body}\n' for i, body in enumerate(branches)) + '  | n + 176 => omega\n'
repaired = original[:start] + dispatch + original[end:]
theorems = list(re.finditer(r'^theorem (\w+)', repaired, re.M))
assert len(theorems) == 7
for k in reversed(range(len(theorems))):
    insertion = theorems[k+1].start() if k+1 < len(theorems) else repaired.index('end PaperQuadraticParity.Saved104')
    preceding = repaired[:insertion].rstrip()
    if preceding.endswith('-/'):
        insertion = preceding.rfind('/--')
        assert insertion >= 0
    repaired = repaired[:insertion] + f'#check {theorems[k].group(1)}\n\n' + repaired[insertion:]
statement = re.compile(r'^theorem (\w+)([\s\S]*?) :=', re.M)
before = statement.findall(original)
after = statement.findall(repaired)
assert before == after and len(before) == 7
assert len(re.findall(r'exact dual_\d{3}', repaired)) == 104
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', repaired)
target = root / 'Certificates.lean.txt'
target.write_text(repaired)
receipt = {
  'status': 'UNCOMPILED_STATEMENT_PRESERVING_REPAIR',
  'original_source_sha256': hashlib.sha256(original.encode()).hexdigest(),
  'repaired_source_sha256': hashlib.sha256(repaired.encode()).hexdigest(),
  'repaired_source_bytes': len(repaired.encode()),
  'theorem_statements_byte_identical': [name for name, _ in before],
  'accepted_dual_lemmas_reused': 104,
  'unchanged_singleton_gauge_branches': 72,
  'change': 'Replace the 176-way omega disjunction and rcases dispatch with direct exhaustive Nat pattern matching; preserve all branch proofs; add seven public type progress markers.',
  'actual_original_failure': {'run': 51664807033, 'job': 159703432590, 'artifact': 17800768218, 'artifact_sha256': '26647c06604bc1487d52e5a3913cc3203286754ee443e0867772327d5cca07ed', 'stage': 'compile', 'elapsed_seconds': 1200.015687014, 'timeout': True, 'exit_code': -9, 'compile_log_bytes': 0, 'compiled_object': None},
  'cause': 'Original log gives no failed command location. Dispatch complexity is a performance hypothesis, not a demonstrated mathematical gap.',
  'native_commands': 0,
}
(root / 'REPAIR.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
