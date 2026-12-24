"""Prepare a restricted original fourteen-port certificate from saved-edge evidence."""
from pathlib import Path
import hashlib, json, difflib

ROOT = Path('/workspace/scratch/4b38b451f007')
BASE = ROOT / 'p196_fourteenth_zero_prefix'
OUT = Path(__file__).resolve().parent
OLD = 'BFourteenthZeroPrefix'
NEW = 'BFourteenthComplementaryRejectedPrefix'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

original_defs = (BASE / (OLD + 'Defs.lean.txt')).read_text()
defs = original_defs.replace(OLD, NEW)
defs = defs.replace('00100100011000 with original source prefix [2,17,0] and target',
    '11000100011000 with source prefix [9,15,c], c in {1,10,3,12}, and target')
defs = defs.replace('[0,0,1,0,0,1,0,0,0,1,1,0,0,0]',
    '[1,1,0,0,0,1,0,0,0,1,1,0,0,0]')
defs = defs.replace('if j = 2 ∨ j = 5 ∨ j = 9 ∨ j = 10 then 1 else 0',
    'if j = 0 ∨ j = 1 ∨ j = 5 ∨ j = 9 ∨ j = 10 then 1 else 0')
defs = defs.replace('[[2,17,0]]', '[[9,15,1],[9,15,10],[9,15,3],[9,15,12]]')
defs = defs.replace('if g = 0 then [2] else if g = 1 then [17]\n  else if g = 2 then [0]',
    'if g = 0 then [9] else if g = 1 then [15]\n  else if g = 2 then [1,10,3,12]')

original_actual = (BASE / (OLD + 'Actual.lean.txt')).read_text()
actual = original_actual.replace(OLD, NEW)
actual = actual.replace('The zero-third-coefficient nongrowth obstruction is bound to fourteen complete original rows.',
    'Four rejected complementary growth prefixes are bound to fourteen complete original rows.')
start = actual.index('  have hp\' : wordPrefix (q 0) 3 = [2,17,0]')
end = actual.index('  by_cases h0 : i = 0', start)
actual = actual[:start] + '''  have hall : source14Prefixes.all (fun w =>
      decide (w.getD 0 0 = 9 ∧ w.getD 1 0 = 15 ∧
        w.getD 2 0 ∈ [1,10,3,12])) = true := by
    decide +kernel
  have hh := of_decide_eq_true (List.all_eq_true.mp hall _ hp)
  have hv0 : q 0 0 = 9 :=
    (ZeroGapBWhole.prefix_value (q 0) 3 (wordPrefix (q 0) 3)
      rfl 0 (by decide)).trans hh.1
  have hv1 : q 0 1 = 15 :=
    (ZeroGapBWhole.prefix_value (q 0) 3 (wordPrefix (q 0) 3)
      rfl 1 (by decide)).trans hh.2.1
  have hv2 : q 0 2 ∈ [1,10,3,12] := by
    rw [ZeroGapBWhole.prefix_value (q 0) 3 (wordPrefix (q 0) 3)
      rfl 2 (by decide)]
    exact hh.2.2
''' + actual[end:]
actual = actual.replace('    simp [inputs14,hv2]', '    simpa [inputs14] using hv2')

files = {}
for suffix, source, original in [('Defs',defs,original_defs),('Actual',actual,original_actual)]:
    path = OUT / (NEW + suffix + '.lean.txt')
    path.write_text(source)
    audit = (BASE / (OLD + suffix + '.ImportedAudit.lean.txt')).read_text().replace(OLD,NEW)
    ap = OUT / (NEW + suffix + '.ImportedAudit.lean.txt')
    ap.write_text(audit)
    (OUT / (suffix + '.source_delta.diff')).write_text(''.join(difflib.unified_diff(
        original.splitlines(True),source.splitlines(True),fromfile=OLD+suffix,tofile=NEW+suffix)))
    files[path.name] = {'sha256':sha(path),'bytes':path.stat().st_size}
    files[ap.name] = {'sha256':sha(ap),'bytes':ap.stat().st_size}

assert 'Bool.and_eq_true.mpr' not in defs + actual
assert all(bad not in defs+actual for bad in ['sorry','admit','native_decide'])
receipt = {'status':'COMPLETE_SOURCE_PENDING_NATIVE', 'new_modules':2,'full_type_audit_endpoints':5,
    'source_prefixes':[[9,15,1],[9,15,10],[9,15,3],[9,15,12]],
    'clock':[1,1,0,0,0,1,0,0,0,1,1,0,0,0], 'target_first_four':[11,11,0,0],
    'native_processes':0,'new_physical_transitions':0,'new_inverse_queries':0,
    'source_files':files,
    'baseline_sources':{str(p.relative_to(ROOT)):sha(p) for p in [
        BASE/(OLD+'Defs.lean.txt'),BASE/(OLD+'Actual.lean.txt')]},
    'saved_projection':{'path':'p196_fifteenth_correlated_history/saved_fourteenth_projection.json',
        'sha256':sha(ROOT/'p196_fifteenth_correlated_history/saved_fourteenth_projection.json')},
    'scope':'Full original14 rows; arbitrary sufficiently wide canonical-admissible columns and complete successor joins. No centre, parity, modular or actual196 premise in generic exclusion.'}
(OUT/'source_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
