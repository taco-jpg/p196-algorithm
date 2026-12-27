import P196.Agent104P620Witness.ActualPrefix

/-!
The exact initial five-column word [5,1,16,4,0] already forces width at
least seven. This removes an unnecessary width premise from consumers of
the actual low-fifth-zero branch. Only admissible reflection and middle
parity are used; no inverse query or orbit calculation is performed.
-/
namespace Actual196BSecondNongrowingRootOneLowFifthZeroWidth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem five_one_sixteen_four_zero_width
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : wordPrefix q 5 = [5,1,16,4,0]) : 7 ≤ L := by
  have h0 := congrArg (fun w : List Nat => w.headD 0) hp
  have h1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have h2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have h3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  have h4 := congrArg (fun w : List Nat => w.getD 4 0) hp
  change q 0 = 5 at h0
  change q 1 = 1 at h1
  change q 2 = 16 at h2
  change q 3 = 4 at h3
  change q 4 = 0 at h4
  by_cases hbig : 7 ≤ L
  · exact hbig
  · have hc : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by
      have hpos := ha.1
      omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · have heven := ha.2.2.2.2 0 (by decide) (by decide)
      change q 0 % 2 = 0 at heven
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 1 at hs
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 2 at hs
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 3 at hs
      omega
    · have hs := ha.2.2.2.1 0 (by decide)
      change q 0 = q 4 at hs
      omega
    · have hs := ha.2.2.2.1 1 (by decide)
      change q 1 = q 4 at hs
      omega

theorem actual_five_one_sixteen_four_zero_width
    (t L : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,1,16,4,0]) : 7 ≤ L :=
  five_one_sixteen_four_zero_width (columnSum d L) L
    (canonical_admissible _ _ _ hd) hp

#print axioms five_one_sixteen_four_zero_width
#print axioms actual_five_one_sixteen_four_zero_width

end Actual196BSecondNongrowingRootOneLowFifthZeroWidth
