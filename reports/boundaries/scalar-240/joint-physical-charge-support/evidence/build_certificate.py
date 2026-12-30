from pathlib import Path
import argparse
import json, hashlib

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description='Regenerate the retained row239 certificate in an explicit scratch directory; this does not compile Lean.')
parser.add_argument('--input', type=Path, default=root / 'input-row239.json')
parser.add_argument('--output-dir', type=Path, required=True)
args = parser.parse_args()
input_file = args.input.resolve()
output_dir = args.output_dir.resolve()
certificate = json.loads(input_file.read_text())
cells = certificate['cells']
assert len(cells) == 23
assert certificate['sourceRow'] == 239
assert certificate['targetRow'] == 0
assert certificate['width'] == 23
assert certificate['clock'] == 0
assert certificate['prescribedSourceCharge'] == 3
assert all(c['i'] == j for j, c in enumerate(cells))
assert all(c['names'][7] == f'x_0_{j}' for j, c in enumerate(cells))

# The lists below are proof targets only. Lean recomputes each actual transition
# from joinedRows and checks both complete cache recurrences before using them.
physical_rows = [
    [q,l,(q+l)%10,(q+l)//10,h,(q+h)%10,(q+h)//10,
     (q+l)%10+(q+h)%10]
    for q in range(19) for l in range(2) for h in range(2)
]
layers = []
for j, cell in enumerate(cells):
    physical = [row for row in physical_rows
                if all((cell['inputMasks'][k] >> row[k]) & 1 for k in range(8))]
    layers.append([
        (row, r, (r + (1 if j % 2 == 0 else 10) * row[0]) % 11)
        for r in range(11) for row in physical
    ])

def source(cell):
    row, r, _ = cell
    return row[1] + 2 * row[6] + 4 * r

def target(cell):
    row, _, r = cell
    return row[3] + 2 * row[4] + 4 * r

forward = [list(range(4))]
for layer in layers:
    forward.append([target(cell) for cell in layer if source(cell) in forward[-1]])
backward = [[] for _ in range(24)]
backward[23] = [12,13,14,15]
for j in range(22, -1, -1):
    backward[j] = [source(cell) for cell in layers[j]
                   if target(cell) in backward[j+1]]

def mask(values):
    result = 0
    for value in values:
        result |= 1 << value
    return result

assert [format(mask(s), 'x') for s in forward] == certificate['forwardHex']
assert [format(mask(s), 'x') for s in backward] == certificate['backwardHex']
for j, cell in enumerate(cells):
    supported = [row for row in layers[j]
                 if source(row) in forward[j] and target(row) in backward[j+1]]
    computed = [mask([row[0][k] for row in supported]) for k in range(8)]
    assert computed == cell['supportedMasks']

def literal(value):
    return json.dumps(value, separators=(',',':'), ensure_ascii=False)

def rows_literal(rows):
    return '[\n' + ',\n'.join('  ' + literal(row) for row in rows) + '\n]'

preamble = '''import P196.Boundaries.Scalar240.Charges.JointChargeSupport

/-!
Exact finite certificate for the frozen width23 clock-zero row239 filter.
The original joined physical relation and the same-tuple modulo11 lift are
imported. Every forward/backward cache step is checked by kernel reduction
from the full input masks. The final support masks and exclusions are then
bound back to JointChargeSupport.supportedValues.

The frozen cursor is not advanced. These are necessary finite-domain
consequences conditional on the supplied domains and source charge, not a
cap-cycle witness, a global construction exclusion, or a P196 conclusion.
-/
namespace W20ScalarT240.Row239JointCertificate

open Agent2Exterior

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def width : Nat := 23
def sourceRow : Nat := 239
def targetRow : Nat := 0
def prescribedSourceCharge : Nat := 3
def physicalStarts : List Nat := List.range 4
def physicalEnds : List Nat := List.range 4
'''
parts = [preamble]
parts.append('def originalCursorDomainSha256 : String := ' + literal(certificate['originalCursorDomainSha256']) + '\n')
parts.append('def tupleFields : List String := ' + literal(certificate['tupleFields']) + '\n')
for name, key, kind in [
    ('variableIds', 'ids', 'Nat'),
    ('variableNames', 'names', 'String'),
    ('inputMasks', 'inputMasks', 'Nat'),
    ('expectedMasks', 'supportedMasks', 'Nat'),
]:
    parts.append(f'def {name} : List (List {kind}) := ' + rows_literal([c[key] for c in cells]) + '\n')
frame = certificate['savedTopFrame']
parts.append('def savedFrameVariable : Nat := ' + str(frame['variable']) + '\n')
parts.append('def savedFrameNext : Nat := ' + str(frame['next']) + '\n')
parts.append('def savedFrameValues : List Nat := ' + literal(frame['values']) + '\n')
parts.append('def excludedTarget8 : List Nat := ' + literal(certificate['directChanges'][0]['removed']) + '\n')
parts.append('def excludedTarget9 : List Nat := ' + literal(certificate['directChanges'][1]['removed']) + '\n')
parts.append('private def forwardCache : List (List Nat) := ' + rows_literal(forward) + '\n')
parts.append('private def backwardCache : List (List Nat) := ' + rows_literal(backward) + '\n')

proofs = r'''
/-- All eight frozen masks are retained without projecting either carry. -/
def allowed (j k v : Nat) : Bool :=
  ((inputMasks.getD j []).getD k 0).testBit v

private def fCache (j : Nat) : List Nat := forwardCache.getD j []
private def bCache (j : Nat) : List Nat := backwardCache.getD j []

private def cacheCheckB : Bool :=
  decide (fCache 0 = JointChargeSupport.startStates physicalStarts) &&
  decide (bCache width =
    JointChargeSupport.endStates physicalEnds prescribedSourceCharge) &&
  (List.range width).all fun j =>
    decide (N228OddRowSupport.advance
      JointChargeSupport.source JointChargeSupport.target
      (JointChargeSupport.layer allowed j) (fCache j) = fCache (j + 1)) &&
    decide (N228OddRowSupport.retreat
      JointChargeSupport.source JointChargeSupport.target
      (JointChargeSupport.layer allowed j) (bCache (j + 1)) = bCache j)

private theorem cache_check_verified : cacheCheckB = true := by decide +kernel

private theorem cache_boundary :
    fCache 0 = JointChargeSupport.startStates physicalStarts ∧
    bCache width =
      JointChargeSupport.endStates physicalEnds prescribedSourceCharge := by
  have h := cache_check_verified
  simp only [cacheCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem cache_step (j : Nat) (hj : j < width) :
    N228OddRowSupport.advance JointChargeSupport.source JointChargeSupport.target
      (JointChargeSupport.layer allowed j) (fCache j) = fCache (j + 1) ∧
    N228OddRowSupport.retreat JointChargeSupport.source JointChargeSupport.target
      (JointChargeSupport.layer allowed j) (bCache (j + 1)) = bCache j := by
  have h := cache_check_verified
  simp only [cacheCheckB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hs := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hs

private theorem forward_from_cache (first n : Nat) (hn : first + n ≤ width) :
    N228OddRowSupport.forward JointChargeSupport.source JointChargeSupport.target
      (N228OddRowSupport.chainLayers (JointChargeSupport.layer allowed) first n)
      (fCache first) = fCache (first + n) := by
  induction n generalizing first with
  | zero => simp only [N228OddRowSupport.chainLayers,
      N228OddRowSupport.forward, Nat.add_zero]
  | succ n ih =>
      simp only [N228OddRowSupport.chainLayers, N228OddRowSupport.forward]
      rw [(cache_step first (by omega)).1]
      exact (ih (first + 1) (by omega)).trans (congrArg fCache (by omega))

private theorem forward_cache_valid (j : Nat) (hj : j ≤ width) :
    N228OddRowSupport.forward JointChargeSupport.source JointChargeSupport.target
      (N228OddRowSupport.chainLayers (JointChargeSupport.layer allowed) 0 j)
      (JointChargeSupport.startStates physicalStarts) = fCache j := by
  have h := forward_from_cache 0 j (by omega)
  rw [cache_boundary.1] at h
  simpa only [Nat.zero_add] using h

private theorem backward_from_cache (first n : Nat) (hn : first + n = width) :
    N228OddRowSupport.backward JointChargeSupport.source JointChargeSupport.target
      (N228OddRowSupport.chainLayers (JointChargeSupport.layer allowed) first n)
      (JointChargeSupport.endStates physicalEnds prescribedSourceCharge) =
      bCache first := by
  induction n generalizing first with
  | zero =>
      have he : first = width := by omega
      subst first
      simpa only [N228OddRowSupport.chainLayers, N228OddRowSupport.backward]
        using cache_boundary.2.symm
  | succ n ih =>
      simp only [N228OddRowSupport.chainLayers, N228OddRowSupport.backward]
      rw [ih (first + 1) (by omega)]
      exact (cache_step first (by omega)).2

private theorem backward_cache_valid (j : Nat) (hj : j ≤ width) :
    N228OddRowSupport.backward JointChargeSupport.source JointChargeSupport.target
      (N228OddRowSupport.chainLayers (JointChargeSupport.layer allowed) j (width - j))
      (JointChargeSupport.endStates physicalEnds prescribedSourceCharge) =
      bCache j :=
  backward_from_cache j (width - j) (by omega)

private def checkedRows (j : Nat) : List JointChargeSupport.Cell :=
  (JointChargeSupport.layer allowed j).filter fun cell => decide
    (JointChargeSupport.source cell ∈ fCache j ∧
      JointChargeSupport.target cell ∈ bCache (j + 1))

private def checkedValues (j : Nat) (k : Fin 8) : List Nat :=
  (checkedRows j).map fun cell => cell.physical.getD k.val 0

private theorem checkedValues_eq_supported (j : Nat) (hj : j < width) (k : Fin 8) :
    checkedValues j k = JointChargeSupport.supportedValues
      width prescribedSourceCharge allowed physicalStarts physicalEnds j k := by
  unfold checkedValues checkedRows JointChargeSupport.supportedValues
    N228OddRowSupport.supportedRows
  rw [forward_cache_valid j (by omega), backward_cache_valid (j + 1) (by omega)]

private def valueMask (values : List Nat) : Nat :=
  values.foldl (fun mask value => mask ||| (1 <<< value)) 0

private def fields : List (Fin 8) := [0,1,2,3,4,5,6,7]

private def checkedMasks : List (List Nat) :=
  (List.range width).map fun j =>
    fields.map fun k => valueMask (checkedValues j k)

private theorem checked_masks_verified : checkedMasks = expectedMasks := by
  decide +kernel

/-- Support masks computed by the imported original layered-path filter. -/
def supportedMasks : List (List Nat) :=
  (List.range width).map fun j => fields.map fun k => valueMask
    (JointChargeSupport.supportedValues width prescribedSourceCharge
      allowed physicalStarts physicalEnds j k)

/-- Full184-entry equality, with every internal transition recomputed in Lean. -/
theorem supported_masks_eq : supportedMasks = expectedMasks := by
  calc
    supportedMasks = checkedMasks := by
      unfold supportedMasks checkedMasks
      apply List.map_congr_left
      intro j hj
      apply List.map_congr_left
      intro k _hk
      rw [← checkedValues_eq_supported j (List.mem_range.mp hj) k]
    _ = expectedMasks := checked_masks_verified

def target8Values : List Nat := JointChargeSupport.supportedValues
  width prescribedSourceCharge allowed physicalStarts physicalEnds 8 (7 : Fin 8)

def target9Values : List Nat := JointChargeSupport.supportedValues
  width prescribedSourceCharge allowed physicalStarts physicalEnds 9 (7 : Fin 8)

private theorem target8_check :
    excludedTarget8.all (fun v => decide (v ∉ checkedValues 8 (7 : Fin 8))) = true := by
  decide +kernel

private theorem target9_check :
    excludedTarget9.all (fun v => decide (v ∉ checkedValues 9 (7 : Fin 8))) = true := by
  decide +kernel

/-- The eight removed odd values are absent from the exact joint support. -/
theorem target8_exclusions (v : Nat) (hv : v ∈ excludedTarget8) :
    v ∉ target8Values := by
  have h : v ∉ checkedValues 8 (7 : Fin 8) :=
    of_decide_eq_true (List.all_eq_true.mp target8_check v hv)
  unfold target8Values
  rw [← checkedValues_eq_supported 8 (by decide) (7 : Fin 8)]
  exact h

/-- Values1 and12 are absent from the exact second affected target field. -/
theorem target9_exclusions (v : Nat) (hv : v ∈ excludedTarget9) :
    v ∉ target9Values := by
  have h : v ∉ checkedValues 9 (7 : Fin 8) :=
    of_decide_eq_true (List.all_eq_true.mp target9_check v hv)
  unfold target9Values
  rw [← checkedValues_eq_supported 9 (by decide) (7 : Fin 8)]
  exact h

theorem target8_mask : (supportedMasks.getD 8 []).getD 7 0 = 480597 := by
  rw [supported_masks_eq]
  decide +kernel

theorem target9_mask : (supportedMasks.getD 9 []).getD 7 0 = 520189 := by
  rw [supported_masks_eq]
  decide +kernel

/-- The frozen source is exactly the original239-to0 clock-zero edge. -/
theorem source_scope_checked :
    width = 23 ∧ sourceRow = 239 ∧ targetRow = 0 ∧
    clock sourceRow = 0 ∧ advance sourceRow = 0 ∧
    (sourceRow + 1) % 240 = targetRow ∧
    phaseCharge (paritySign width) sourceRow % 11 =
      (prescribedSourceCharge : Int) := by decide +kernel

theorem input_shape_checked :
    inputMasks.length = 23 ∧ expectedMasks.length = 23 ∧
    inputMasks.all (fun row => decide (row.length = 8)) = true ∧
    expectedMasks.all (fun row => decide (row.length = 8)) = true ∧
    variableIds.length = 23 ∧ variableNames.length = 23 := by decide +kernel

theorem target_bindings_checked :
    (variableIds.getD 8 []).getD 7 0 = 8 ∧
    (variableNames.getD 8 []).getD 7 "" = "x_0_8" ∧
    (variableIds.getD 9 []).getD 7 0 = 9 ∧
    (variableNames.getD 9 []).getD 7 "" = "x_0_9" := by decide +kernel

#print axioms supported_masks_eq
#print axioms target8_exclusions
#print axioms target9_exclusions
#print axioms target8_mask
#print axioms target9_mask
#print axioms source_scope_checked
#print axioms input_shape_checked
#print axioms target_bindings_checked

end W20ScalarT240.Row239JointCertificate
'''
parts.append(proofs)
source_file = output_dir / 'P196/Boundaries/Scalar240/ClosingEdge239/Row239JointCertificate.lean'
source_file.parent.mkdir(parents=True, exist_ok=True)
source_file.write_text('\n'.join(parts))
record = {
    'source': str(source_file),
    'source_sha256': hashlib.sha256(source_file.read_bytes()).hexdigest(),
    'input_sha256': hashlib.sha256(input_file.read_bytes()).hexdigest(),
    'status': 'UNCOMPILED Lean source; concrete cache targets independently match frozen JSON set masks',
    'forward_lengths': list(map(len, forward)),
    'backward_lengths': list(map(len, backward)),
    'layer_lengths': list(map(len, layers)),
    'kernel_checks': '46 cache steps plus boundaries,184 output masks, exact target exclusions',
    'new_search': False,
}
(output_dir/'manifest.json').write_text(json.dumps(record, indent=2)+'\n')
print(json.dumps(record, indent=2))
