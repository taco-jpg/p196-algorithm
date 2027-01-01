import P196.Actual196FiveFourteenNineNineGrowingRestriction

/-!
A port constraint on the SAME genuine growing predecessor of [5,14,9,9].
The actual tail already supplies the lower bound13 on the fifth output.
This constrains matched lower/reflected carries without excluding either
retained source-value range or assigning GrowingLow to an earlier word.
-/
namespace Actual196FiveFourteenGrowingFifthPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FiveFourteenNineNineGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem large_fifth_matching_ports
    (C B z n : Nat) (hC : C<19) (hz : z<2) (hn : n<2)
    (hy : SevenColumn.carry C n=z)
    (he : B=SevenColumn.lowDigit C 1+SevenColumn.lowDigit 18 z)
    (hB : 13≤B) :
    SevenColumn.carry C 1=z ∧
    ((z=0 ∧ 4≤C ∧ C≤8 ∧ B=C+9) ∨
     (z=1 ∧ 13≤C ∧ C≤18 ∧ B=C)) ∧
    (B=18 → z=1) := by
  by_cases hz0 : z=0
  · rw [hz0] at hy he
    have hsum : C+n<10 := by
      unfold SevenColumn.carry at hy
      omega
    have hC9 : C≠9 := by
      intro h9
      rw [h9] at he
      change B=8 at he
      omega
    have hC8 : C≤8 := by omega
    have hlow : SevenColumn.lowDigit C 1=C+1 :=
      Nat.mod_eq_of_lt (by omega)
    have hcarry : SevenColumn.carry C 1=0 := by
      exact Nat.div_eq_of_lt (by omega)
    change B=SevenColumn.lowDigit C 1+8 at he
    rw [hlow] at he
    have hBvalue : B=C+9 := by omega
    have hC4 : 4≤C := by omega
    refine ⟨hcarry.trans hz0.symm,Or.inl ⟨hz0,hC4,hC8,hBvalue⟩,?_⟩
    intro h18
    omega
  · have hz1 : z=1 := by omega
    rw [hz1] at hy he
    have hsum : 10≤C+n := by
      unfold SevenColumn.carry at hy
      omega
    have hC9 : C≠9 := by
      intro h9
      rw [h9] at he
      change B=9 at he
      omega
    have hC10 : 10≤C := by omega
    have hlow : SevenColumn.lowDigit C 1=C-9 := by
      unfold SevenColumn.lowDigit
      omega
    have hcarry : SevenColumn.carry C 1=1 := by
      unfold SevenColumn.carry
      omega
    change B=SevenColumn.lowDigit C 1+9 at he
    rw [hlow] at he
    have hBvalue : B=C := by omega
    refine ⟨hcarry.trans hz1.symm,
      Or.inr ⟨hz1,by omega,by omega,hBvalue⟩,?_⟩
    intro _h18
    exact hz1

theorem same_actual_five_fourteen_growing_fifth_ports
    (t L K : Nat) (d e : Nat → Nat)
    (hL : 6≤L)
    (he : Canonical (orbit 196 (t-1)) e K)
    (hw : nextWidth (columnSum e K) K=L)
    (hmap : ∀ i, i<L →
      nextColumns (columnSum e K) K i=columnSum d L i)
    (hg : DecimalDigits.carry (columnSum e K) K=1)
    (hp : wordPrefix (columnSum d L) 4=[5,14,9,9])
    (hB : 13≤columnSum d L 4) :
    5≤K ∧ K+1=L ∧
    wordPrefix (columnSum e K) 4=[14,18,0,18] ∧
    DecimalDigits.carry (columnSum e K) 5=
      DecimalDigits.carry (columnSum e K) (K-4) ∧
    ((DecimalDigits.carry (columnSum e K) (K-4)=0 ∧
       4≤columnSum e K 4 ∧ columnSum e K 4≤8 ∧
       columnSum d L 4=columnSum e K 4+9) ∨
     (DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
       13≤columnSum e K 4 ∧ columnSum e K 4≤18 ∧
       columnSum d L 4=columnSum e K 4)) ∧
    (columnSum d L 4=18 →
      DecimalDigits.carry (columnSum e K) (K-4)=1) := by
  obtain ⟨hK,hKL,hprefix⟩ := same_actual_five_fourteen_growing_prefix
    t L K d e hL he hw hmap hg hp
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hq0 : q 0=14 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
  have hq1 : q 1=18 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
  have hq2 : q 2=0 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
  have hq3 : q 3=18 := congrArg (fun xs : List Nat => xs.getD 3 0) hprefix
  have hlower4 : DecimalDigits.carry q 4=1 := by
    simp only [DecimalDigits.carry,hq0,hq1,hq2,hq3]
    all_goals decide +kernel
  have hC : q 4<19 := by
    have hb := ha.2.2.1 4 (by omega)
    omega
  have hz : DecimalDigits.carry q (K-4)<2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    omega
  have hn : DecimalDigits.carry q (K-1-4)<2 := by
    have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1-4) (by omega)
    omega
  have href := (folded_carry_transition q K 4 (by omega) ha.2.2.2.1).2
  have hreverse : SevenColumn.carry (q 4) (DecimalDigits.carry q (K-1-4))=
      DecimalDigits.carry q (K-4) := by
    exact href.symm
  have hsym : q (K-4)=q 3 := by
    have hh := ha.2.2.2.1 3 (by omega)
    have hi : K-1-3=K-4 := by omega
    simpa only [hi] using hh.symm
  have hemit := folded_emission_overflow q K 4 (by omega) hg
  have hpoint : nextColumns q K 4=columnSum d L 4 := hmap 4 (by omega)
  have hout : columnSum d L 4=
      SevenColumn.lowDigit (q 4) 1+
      SevenColumn.lowDigit 18 (DecimalDigits.carry q (K-4)) := by
    rw [hpoint] at hemit
    simpa only [extended,show 4<K from by omega,
      show K-4<K from by omega,if_true,output,
      hlower4,hsym,hq3,SevenColumn.lowDigit] using hemit
  have hports := large_fifth_matching_ports (q 4) (columnSum d L 4)
    (DecimalDigits.carry q (K-4)) (DecimalDigits.carry q (K-1-4))
    hC hz hn hreverse hout hB
  have hlower5 : DecimalDigits.carry q 5=
      DecimalDigits.carry q (K-4) := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=_
    rw [hlower4]
    exact hports.1
  exact ⟨hK,hKL,hprefix,hlower5,hports.2.1,hports.2.2⟩

end Actual196FiveFourteenGrowingFifthPorts

#print axioms Actual196FiveFourteenGrowingFifthPorts.same_actual_five_fourteen_growing_fifth_ports
