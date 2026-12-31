import P196.Direct196Overflow.BActualFourEighteenFiveHighBlock

/-!
SOURCE_ONLY_UNCOMPILED.
Remove both guards from the reviewed actual-D cap using original quantitative
width bounds and symmetry of the SAME canonical row. Canonical does not
constrain digits outside their width; no outside-support claim is used.
No original seed, orbit row, inverse row, or provider theorem is recomputed.
-/
namespace Direct196Overflow.BActualFourEighteenFiveHighBlockAll
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection DecimalWidthGrowth
open SevenColumnKernel.PalindromeBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem ten_columns_of_head
    (q : Nat → Nat) (n : Nat) (three : 3≤n) (ad : Admissible n q)
    (head : wordPrefix q 7=[4,18,5,12,5,12,7]) : 10≤n := by
  have v0 : q 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have v1 : q 1=18 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have v2 : q 2=5 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have v3 : q 3=12 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have v4 : q 4=5 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have v5 : q 5=12 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) head
  have v6 : q 6=7 :=
    congrArg (fun xs : List Nat => xs.getD 6 0) head
  have widthCases :
      10≤n ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases widthCases with large | n3 | n4 | n5 | n6 | n7 | n8 | n9
  · exact large
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=2 by omega,v0,v2] at mirror
    omega
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=3 by omega,v0,v3] at mirror
    omega
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=4 by omega,v0,v4] at mirror
    omega
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=5 by omega,v0,v5] at mirror
    omega
  · have mirror := ad.2.2.2.1 0 (by omega)
    rw [show n-1-0=6 by omega,v0,v6] at mirror
    omega
  · have mirror := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=6 by omega,v1,v6] at mirror
    omega
  · have mirror := ad.2.2.2.1 2 (by omega)
    rw [show n-1-2=6 by omega,v2,v6] at mirror
    omega

/-- The high-side head is absent from every canonical actual196 row.
The old clock and width guards are consequences of the same row, not inputs. -/
theorem actual_four_eighteen_five_high_block_impossible
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[4,18,5,12,5,12,7]) :
    False := by
  obtain ⟨e,W,canE,lower,upper⟩ := numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ := canonical_unique can canE
  have three : 3≤n := by omega
  have ad : Admissible n (columnSum d n) :=
    canonical_admissible _ _ _ can
  have room : 10≤n :=
    ten_columns_of_head (columnSum d n) n three ad head
  have clock : 3≤t := by omega
  exact Direct196Overflow.BActualFourEighteenFiveHighBlock.actual_four_eighteen_five_high_block_impossible
    t n d clock room can head

#print axioms actual_four_eighteen_five_high_block_impossible
end Direct196Overflow.BActualFourEighteenFiveHighBlockAll
