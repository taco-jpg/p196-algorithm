from pathlib import Path
import datetime
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
source_path = HERE / 'BThirteenthBackwardResidueSearch.lean.txt'
audit_path = HERE / 'BThirteenthBackwardResidueSearch.ImportedAudit.lean.txt'
source = source_path.read_text()
audit = audit_path.read_text()
names = ['inverse_residue_word_complete', 'actual_late_residue_path_entry']
examples = re.findall(r'\bexample\s+([\s\S]+?) :=\n', audit)
assert len(examples) == len(names)
type_rows = []
for name, example in zip(names, examples):
    match = re.search(r'\btheorem ' + re.escape(name) + r'\s+([\s\S]+?) := by\n', source)
    assert match, name
    header = match.group(1)
    assert re.sub(r'\s+', '', header) == re.sub(r'\s+', '', example), name
    assert '#print axioms P196Research13.BThirteenthBackwardResidueSearch.' + name in audit
    type_rows.append({'endpoint': name, 'complete_type_matches': True})

word_path = ROOT / 'p196_thirteenth_actual_zero_word/BThirteenthActualZeroWord.lean.txt'
word = word_path.read_text()
assert hashlib.sha256(word_path.read_bytes()).hexdigest() == '40685fb65de8b16defbe516e8e6ddca39a474e1e47c185a37ba69fc21292e7cc'
constructor = '''| step {a : Nat} {xs : List Nat} {ss us ts : List State}
      (hb : PortsBounded ss) (hs : PhysicalStep ss a us 0)
      (hp : BoundedZeroWordPath xs us ts) :
      BoundedZeroWordPath (a :: xs) ss ts'''
assert constructor in word
assert '| @step a xs ss us ts hb hs hp ih =>' in source
residue_path = ROOT / 'p196_thirteenth_backward_residue/BThirteenthBackwardResidue.lean.txt'
assert hashlib.sha256(residue_path.read_bytes()).hexdigest() == '885c2a7a0dcc3f1f56c0da5ebfd6585bd1a0826221a5224aa4d62735982c873f'
zero_path = ROOT / 'p196_thirteenth_backward_zero/BThirteenthBackwardZeroSpec.lean.txt'
assert hashlib.sha256(zero_path.read_bytes()).hexdigest() == 'e20cd782ea0ed59ed2f142565b2e5093b46d99dc2511808e2417d7ca6a88175e'
assert 'theorem inverse_feed_complete (ss ts : List State) (a y : Nat)' in zero_path.read_text()
assert '(inverseFeed v.1 0).map fun w => (w.2,residueStep v.2 w.1)' in source
assert '(a,ss.map norm),inverse_feed_complete ss us a 0 hb hs,rfl' in source
assert 'rw [actual_late_ordinary_rewind t h d xs ht hcan hprefix] at hv' in source

def identity(path):
    raw = path.read_bytes()
    return {'path': str(path.relative_to(ROOT)), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}

receipt = {
    'status': 'INDEPENDENT_SOURCE_API_FULL_TYPE_REVIEW_PASS_NATIVE_PENDING',
    'reviewer': '/root/nonfull_b_math',
    'reviewed_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source': identity(source_path),
    'audit': identity(audit_path),
    'review_script': identity(Path(__file__)),
    'type_checks': type_rows,
    'exact_dependency_sources': [identity(word_path), identity(residue_path), identity(zero_path)],
    'mathematical_checks': [
        'The recursive inverse starts at the terminal ports and processes the labelled suffix before its first coefficient; this is exactly List.foldr rewindResidue.',
        'Each physical step reuses inverse_feed_complete with the same bounded source ports, output zero, input coefficient and complete target ports.',
        'The step constructor order agrees with the new exact BoundedZeroWordPath declaration.',
        'The original canonical source half is shared with the physical word; the second theorem uses the corrected actual_late_ordinary_rewind without an independent residue or source word.',
        'No graph closure, finite mask completeness, original196 exclusion or native acceptance follows from this source review.'
    ],
    'native_processes': 0,
    'physical_queries': 0,
    'ordinary_orbit_evaluations': 0,
    'source_changes': 0,
    'audit_changes': 0,
}
out = HERE / 'independent_source_review.json'
assert not out.exists()
out.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'status': receipt['status'], 'receipt': identity(out), 'source': receipt['source'], 'audit': receipt['audit']}, indent=2))
