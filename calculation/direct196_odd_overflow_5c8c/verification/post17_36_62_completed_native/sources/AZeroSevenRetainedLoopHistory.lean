import P196.Direct196Overflow.FirstHitEarlierHistory
import P196.Direct196Overflow.AZeroAlternatingFiveFour

/-!
The original EarlierAHistory witnesses supply one growing R row of width
L-4 and its SAME canonical P successor of width L-3.

At a first G4 exit k, the retained I14/G7 route reaches SevenRetained at
k+3. The fixed six-column entry reaches its alternating P-input loop at
k+9. The thirteen inputs end at k+21. The original first-exit room
2*k < L-2 supplies this entire R interval once 23 <= k.

The literal alternating interval is retained as an explicit hypothesis.
SevenRetained alone does not imply it, nor does this theorem classify all
ZeroUpper continuations. No new predecessor or independent carry is chosen.
-/
namespace Direct196Overflow.AZeroSevenRetainedLoopHistory
open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

private theorem first_exit_room
    (L k : Nat) (_hk : 23 ≤ k) (_hroom : 2*k < L-2) :
    (k+9)+12 < L-4 := by
  omega

/-- The selected original R/P history cannot realize the fixed loop after
its six-column entry. Both canonical rows and their complete map are kept;
the first-exit room is the original H-width room, not a substituted cut. -/
theorem selected_history_cannot_follow_fixed_loop
    (t L k : Nat) (r p : Nat → Nat)
    (_ht : 110 ≤ t)
    (hr : Canonical (orbit 196 (t-10)) r (L-4))
    (_hp : Canonical (orbit 196 (t-9)) p (L-3))
    (hcr : DecimalDigits.carry (columnSum r (L-4)) (L-4) = 1)
    (hrp : ∀ i, i < L-3 →
      nextColumns (columnSum r (L-4)) (L-4) i = columnSum p (L-3) i)
    (hk : 23 ≤ k) (hroom : 2*k < L-2)
    (hfixed : ∀ i, i < 13 →
      columnSum p (L-3) (k+9+i) = if i%2 = 0 then 5 else 4) : False := by
  have har : Admissible (L-4) (columnSum r (L-4)) :=
    NormalizationBridge.canonical_admissible _ _ _ hr
  have hfit : (k+9)+12 < L-4 := first_exit_room L k hk hroom
  apply AZeroAlternatingFiveFour.physical_growing_successor_cannot_alternate_five_four
    (L-4) (columnSum r (L-4)) (k+9) har hfit hcr
  intro i hi
  have hpi : (k+9)+i < L-3 := by omega
  exact (hrp ((k+9)+i) hpi).trans (hfixed i hi)

#print axioms selected_history_cannot_follow_fixed_loop
end Direct196Overflow.AZeroSevenRetainedLoopHistory
