"""Render exact saved five-root literals and generic completeness; no query."""
from pathlib import Path
import hashlib
import json

O = Path(__file__).resolve().parent
rows = json.loads((O / 'terminal_labels.json').read_text())


def state_literal(code):
    h, lo, hi, delay = code & 1, (code >> 1) & 1, (code >> 2) & 1, (code >> 4) - 1
    assert code & 8
    assert h | (lo << 1) | (hi << 2) | 8 | ((delay + 1) << 4) == code
    assert delay == -1 if h == 0 else 0 <= delay < 10
    return f'⟨{h},{lo},{hi},{delay},true⟩'


records = []
for row in rows:
    ports = ','.join(state_literal(x) for x in bytes.fromhex(row['ports_hex']))
    records.append('  { label := ' + str(row['terminal_label']) +
                   ', forwardId := ' + str(row['forward_id']) +
                   ', originalRootId := ' + str(row['global_root_id']) +
                   ', centreDigit := ' + str(row['centre_digit']) +
                   ', ports := [' + ports + '] }')
literal = '[\n' + ',\n'.join(records) + '\n]'
source = '''import P196Research13.BThirteenthBackwardZeroSpec

/-! Exact selected-terminal labels and ancestor enumeration.
The five records are saved data, not a claim of global terminal coverage.
The generic theorem retains the complete normalized source ports and the
same terminal record. No selected numerical run or Lean gate is claimed. -/
namespace P196Research13.BThirteenthSelectedFive
open Agent107.FoldedTransducer
open Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthBackwardZero
set_option autoImplicit false
set_option Elab.async false

structure SelectedRoot where
  label : Nat
  forwardId : Nat
  originalRootId : Nat
  centreDigit : Nat
  ports : List State
deriving DecidableEq

def selectedRoots : List SelectedRoot := ''' + literal + '''

def selectedAncestors (n : Nat) : List (SelectedRoot × List State) :=
  selectedRoots.flatMap fun root =>
    (backwardZeros n root.ports).map fun ss => (root,ss)

theorem selected_roots_exact : selectedRoots = ''' + literal + ''' := by
  rfl

theorem selected_ancestor_complete
    (root : SelectedRoot) (hr : root ∈ selectedRoots)
    (n : Nat) (ss ts : List State)
    (ht : ts.map norm = root.ports) (hp : BoundedZeroPath n ss ts) :
    (root,ss.map norm) ∈ selectedAncestors n := by
  have hm := inverse_zero_path_complete hp
  rw [ht] at hm
  unfold selectedAncestors
  apply List.mem_flatMap.mpr
  refine ⟨root,hr,?_⟩
  exact List.mem_map.mpr ⟨ss.map norm,hm,rfl⟩

#print axioms selected_roots_exact
#print axioms selected_ancestor_complete
end P196Research13.BThirteenthSelectedFive
'''
audit = '''import P196Research13.BThirteenthSelectedFiveSpec
open Agent107.FoldedTransducer
open Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthBackwardZero
open P196Research13.BThirteenthSelectedFive
set_option autoImplicit false
set_option Elab.async false

example : selectedRoots = ''' + literal + ''' :=
  selected_roots_exact

example (root : SelectedRoot) (hr : root ∈ selectedRoots)
    (n : Nat) (ss ts : List State)
    (ht : ts.map norm = root.ports) (hp : BoundedZeroPath n ss ts) :
    (root,ss.map norm) ∈ selectedAncestors n :=
  selected_ancestor_complete root hr n ss ts ht hp

#print axioms P196Research13.BThirteenthSelectedFive.selected_roots_exact
#print axioms P196Research13.BThirteenthSelectedFive.selected_ancestor_complete
'''
out = []
for name, body in [('BThirteenthSelectedFiveSpec.lean.txt', source),
                   ('BThirteenthSelectedFiveSpec.ImportedAudit.lean.txt', audit)]:
    path = O / name
    assert not path.exists()
    path.write_text(body)
    out.append({'path': name, 'bytes': path.stat().st_size,
                'sha256': hashlib.sha256(path.read_bytes()).hexdigest()})
receipt = {'status': 'SOURCE_ONLY_NATIVE_PENDING', 'module': 'P196Research13.BThirteenthSelectedFiveSpec',
           'endpoints': 2, 'terminal_records': 5, 'full_port_literals': 65,
           'labels_sha256': hashlib.sha256((O / 'terminal_labels.json').read_bytes()).hexdigest(),
           'dependency_source_sha256': 'e20cd782ea0ed59ed2f142565b2e5093b46d99dc2511808e2417d7ca6a88175e',
           'full_key_and_centre_correlations_preserved': True,
           'terminal_validity_or_global_coverage_asserted': False,
           'numerical_queries': 0, 'native_processes': 0, 'files': out}
(O / 'lean_source_manifest.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
