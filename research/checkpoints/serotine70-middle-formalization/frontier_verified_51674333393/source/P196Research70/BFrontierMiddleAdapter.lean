import P196Research70.BMiddlePaddedValue

/-!
Arbitrary-width consumer of the accepted padded-middle contract.
The caller supplies the original B parameter and original canonical predecessor.
Digit agreement is bounded by the full width; middle reversal retains padding.
This checkpoint is excluded from the verified source tree until its own strict
compilation, same-object kernel replay, and imported axiom audit have succeeded.
-/
namespace P196Research70.BFrontierMiddleAdapter

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection Direct196Overflow
open P196Research13.BMiddleActual

set_option autoImplicit false
set_option Elab.async false

theorem actual_B_frontier_middle_contract (t L m : Nat) (d e : Nat → Nat)
    (ht : 110 ≤ t) (hwidth : 2 * m + 9 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11)
    (he : Canonical (orbit 196 (t - 1)) e L) :
    let c : Nat := L - 2 * (m + 4)
    1 ≤ c ∧ L = 2 * (m + 4) + c ∧
      ∃ h : MiddleHistory t m c d,
        (∀ i, i < L → h.source i = e i) ∧
        (∀ i, i < c → d (m + 4 + i) =
          output (fun j => columnSum h.source L (m + 4 + j)) i) ∧
        value (fun i => d (m + 4 + i)) c =
          value (fun i => h.source (m + 4 + i)) c +
            value (reflected (fun i => h.source (m + 4 + i)) c) c := by
  dsimp only
  let c : Nat := L - 2 * (m + 4)
  have hc : 1 ≤ c := by
    dsimp [c]
    omega
  have hL : L = 2 * (m + 4) + c := by
    dsimp [c]
    omega
  have hcan' : Canonical (orbit 196 t) d (2 * (m + 4) + c) := by
    simpa only [← hL] using hcan
  have hp' : wordPrefix (columnSum d (2 * (m + 4) + c)) (m + 4) =
      ZeroGapB.target m 11 := by
    simpa only [← hL] using hp
  obtain ⟨h, hdigit, hvalue⟩ :=
    P196Research70.BMiddlePaddedValue.actual_B_padded_middle_contract
      t m c d (by omega) hc hcan' hp'
  refine ⟨hc, hL, h, ?_, ?_, hvalue⟩
  · intro i hi
    have hu := SevenColumnKernel.PalindromeBridge.canonical_unique
      h.canonical_source he
    exact hu.2 i (by omega)
  · simpa only [← hL] using hdigit

#print axioms actual_B_frontier_middle_contract

end P196Research70.BFrontierMiddleAdapter
