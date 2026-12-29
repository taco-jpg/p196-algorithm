import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-! SOURCE_ONLY_UNCOMPILED. The actual18,17 branch has a unique nongrowing
predecessor. Every original same-witness map and relation is retained.
The finite formula concerns coefficients0..18, not decimal digits. -/
namespace P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem eighteen_seventeen_nongrowing_inverse
    (b c : Nat) (hb : b<2) (hc : c<2) :
    noOverflowPred [18,17,3+9*b,3+9*c] 0 0 =
      [[9,8,11+5*b,11-10*b+4*c]] := by
  have bs : b=0 ∨ b=1 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases bs with rfl | rfl <;> rcases cs with rfl | rfl <;> decide

theorem actual_eighteen_seventeen_incoming
    (k W b c : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hb : b<2) (hc : c<2)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[18,17,3+9*b,3+9*c]) :
    ∃ e K, SameNongrowingFourStep k W d e K
      [18,17,3+9*b,3+9*c] [9,8,11+5*b,11-10*b+4*c] ∧
      6≤W ∧ W≠7 ∧ (W=6 → b=0 ∧ c=0) := by
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[18,17,3+9*b,3+9*c] →
      DecimalDigits.carry q K=0 := by
    intro q K ad _room image
    have head := congrArg (fun xs : List Nat => xs.getD 0 0) image
    change nextColumns q K 0=18 at head
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨e,K,can,width,next,join,zero,rel⟩ :=
    actual_nongrowing_four_relation k W 18 17 (3+9*b) (3+9*c)
      d hW hcanon hprefix mode
  have mem := rel.mem_noOverflowPred
  have word : wordPrefix (columnSum e K) 4=[9,8,11+5*b,11-10*b+4*c] := by
    simpa only [eighteen_seventeen_nongrowing_inverse b c hb hc,List.mem_singleton] using mem
  have ad := canonical_admissible _ _ _ can
  have current := canonical_admissible _ _ _ hcanon
  have out1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have out3 := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  change columnSum d W 1=17 at out1
  change columnSum d W 3=3+9*c at out3
  have src2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have src3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change columnSum e K 2=11+5*b at src2
  change columnSum e K 3=11-10*b+4*c at src3
  have six : 6≤W := by
    by_cases large : 6≤W
    · exact large
    · have mirror := current.2.2.2.1 1 (by omega)
      rw [show W-1-1=3 by omega,out1,out3] at mirror
      omega
  have notSeven : W≠7 := by
    intro seven
    have even := ad.2.2.2.2 3 (by omega) (by omega)
    rw [src3] at even
    omega
  have small : W=6 → b=0 ∧ c=0 := by
    intro sixEq
    have mirror := ad.2.2.2.1 2 (by omega)
    rw [show K-1-2=3 by omega,src2,src3] at mirror
    omega
  exact ⟨e,K,⟨can,width,next,join,zero,hprefix,word,rel⟩,six,notSeven,small⟩

end P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming

#print axioms P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming.eighteen_seventeen_nongrowing_inverse
#print axioms P196.Actual196NongrowthAdjacency.EighteenSeventeenIncoming.actual_eighteen_seventeen_incoming
