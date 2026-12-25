"""Assemble the original-state zero-path interface from reviewed private helpers."""
from pathlib import Path
import hashlib,json
root=Path('/workspace/scratch/4b38b451f007');out=root/'p196_thirteenth_actual_backward_zero'
a=(root/'p196_thirteenth_actual_search_adapter/BThirteenthActualSearch.lean.txt').read_text()
b=(root/'p196_thirteenth_actual_backward_boundary/BThirteenthActualBackwardBoundary.lean.txt').read_text()
assert hashlib.sha256(a.encode()).hexdigest()=='c350fa8b24964dd8a761f2559b666afb8e1e305e83f88e3db066d35491b7ff30'
assert hashlib.sha256(b.encode()).hexdigest()=='44e8ec0b3c94508540d4c16ad4ad5ebd9dd4b92bf51789fd06ac320e2cf37f96'
width=b[b.index('private theorem width13_lower'):b.index('private theorem actual_port_domain')]
port=b[b.index('private theorem actual_port_domain'):b.index('private theorem odd_actual_tail_domain')]
step=a[a.index('private theorem actual13_step'):a.index('private theorem actual13_input')]
header='''import P196Research13.BThirteenthBackwardZeroSpec
import P196Research13.BThirteenthActualSearch

/-! Every one of the SAME original thirteen rows is retained through the
m zero-output columns at positions2 throughm+1. The resulting backward path
uses the exact boundary ports at2 andm+2. No physical census, complete-graph
claim, additional carry assumption, or independent predecessor is introduced.
New source remains pending native verification. -/
namespace P196Research13.BThirteenthActualBackwardZero
open DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthActualSearch
open P196Research13.BThirteenthBackwardBoundary
open P196Research13.BThirteenthBackwardZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

'''
text=header+width+port+step
text+='''private theorem actual_ports_bounded (k : Nat) (q : Nat → Nat → Nat) (i : Nat)
    (ha : ∀ j, j < 13 → Admissible (width13 k j) (q j)) (hi : i ≤ k) :
    PortsBounded (ports13 k q i) := by
  have h (j : Nat) (hj : j < 13) :
      norm (state13 k q j i) ∈ portStates (state13 k q j i).overflow := by
    exact actual_port_domain (width13 k j) (q j) i (ha j hj)
      (by have := width13_lower k j; omega)
  intro s hs
  simp only [ports13,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
'''
for j in range(13):text+=f'  · exact h {j} (by decide)\n'
premises='''(m : Nat) (q : Nat → Nat → Nat)
    (ha : ∀ j, j < 13 → Admissible (width13 (m + 2) j) (q j))
    (hn : ∀ j, j < 13 → ∀ i, i < width13 (m + 2) (j + 1) →
      nextColumns (q j) (width13 (m + 2) j) i = q (j + 1) i)
    (hp : wordPrefix (q 13) (m + 4) = ZeroGapB.target m 11)'''
text+='''
/-- All m original zero-output steps, with every source port bounded. -/
theorem actual_thirteen_zero_path '''+premises+''' :
    BoundedZeroPath m (ports13 (m + 2) q 2) (ports13 (m + 2) q (m + 2)) := by
  have hz (i : Nat) (hlo : 2 ≤ i) (hhi : i < m + 2) : q 13 i = 0 := by
    have h := exported_target_letter (q 13) m i hp (by omega)
    simpa only [if_neg (by omega : ¬ i < 2),if_pos hhi] using h
  have hpath : ∀ (n i : Nat), 2 ≤ i → i + n = m + 2 →
      BoundedZeroPath n (ports13 (m + 2) q i) (ports13 (m + 2) q (m + 2)) := by
    intro n
    induction n with
    | zero =>
        intro i hlo heq
        have hi : i = m + 2 := by omega
        subst i
        exact BoundedZeroPath.refl _
    | succ n ih =>
        intro i hlo heq
        have hi : i < m + 2 := by omega
        have hstep := actual13_step (m + 2) q ha hn i hi
        rw [hz i hlo hi] at hstep
        exact BoundedZeroPath.step (actual_ports_bounded (m + 2) q i ha (by omega))
          hstep (ih (i + 1) (by omega) (by omega))
  exact hpath m 2 (by omega) (by omega)

/-- The same outer boundary occurs in the complete backward zero list of the
same inner boundary. This is a necessary condition, not a closure theorem. -/
theorem actual_backward_zero_membership '''+premises+''' :
    (ports13 (m + 2) q 2).map norm ∈
      backwardZeros m ((ports13 (m + 2) q (m + 2)).map norm) := by
  exact inverse_zero_path_complete (actual_thirteen_zero_path m q ha hn hp)

#print axioms actual_thirteen_zero_path
#print axioms actual_backward_zero_membership
end P196Research13.BThirteenthActualBackwardZero
'''
p=out/'BThirteenthActualBackwardZero.lean.txt';assert not p.exists();p.write_text(text)
audit='''import P196Research13.BThirteenthActualBackwardZero
open DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthActualSearch
open P196Research13.BThirteenthBackwardZero
open P196Research13.BThirteenthActualBackwardZero
set_option autoImplicit false

'''
common='''∀ (m : Nat) (q : Nat → Nat → Nat),
    (∀ j, j < 13 → Admissible (width13 (m + 2) j) (q j)) →
    (∀ j, j < 13 → ∀ i, i < width13 (m + 2) (j + 1) →
      nextColumns (q j) (width13 (m + 2) j) i = q (j + 1) i) →
    wordPrefix (q 13) (m + 4) = ZeroGapB.target m 11 →
    '''
audit+='example : '+common+'''BoundedZeroPath m (ports13 (m + 2) q 2) (ports13 (m + 2) q (m + 2)) :=
  actual_thirteen_zero_path

'''
audit+='example : '+common+'''(ports13 (m + 2) q 2).map norm ∈
      backwardZeros m ((ports13 (m + 2) q (m + 2)).map norm) :=
  actual_backward_zero_membership

#print axioms actual_thirteen_zero_path
#print axioms actual_backward_zero_membership
'''
(out/'BThirteenthActualBackwardZero.ImportedAudit.lean.txt').write_text(audit)
rows=[]
for p in sorted(out.glob('*')):
 if p.is_file():
  b=p.read_bytes();rows.append({'path':p.name,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()})
receipt={'status':'COMPLETE_SOURCE_NATIVE_PENDING','public_endpoints':2,'private_source_reuse':{'actual13_step':'Exact c350fa8b private proof; no public alias exists in its frozen source','width13_lower_and_actual_port_domain':'Exact 44e8ec0b private proofs; new use covers every i throughm+2'},'native_processes':0,'physical_queries':0,'files':rows}
(out/'source_manifest.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
