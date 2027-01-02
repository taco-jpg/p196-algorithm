import Lean
import P196.Actual196TwoFourteenPZeroAOneFiveFiveThree
import P196.Actual196TwoFourteenPZeroAOneTenFourteenZero

/-!
Continue the surviving z=0 terminal C9 predecessor [4,9,15,9].
Both incoming modes remain. The SAME nongrowing predecessor reaches the
accepted actual [1,2,8,17] history; the genuine growing predecessor has
prefix [13,5,9,9]. Existing scalar inverses, source-nine boundary and
OneTwoEightSeventeen history retain their original proof credit.
-/
namespace Actual196FourNineFifteenNineHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TwoFourteenPZeroAOne

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "nineIncomingPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneNineNineEleven
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

macro "nineIncomingBoundary%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneTenFourteenZero
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

private theorem four_nine_fifteen_nine_growing_source
    (s : List Nat) (h : OverflowTail [9,15,9] s 13 1 1) :
    s=[5,9,9] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,_hr,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAc⟩ := growing_source_balance 4 5 1 A z w
    (by decide) (by decide) (by decide) hA hz hw hy0 he0 hy1
  rw [hAc,hAeq] at he1
  rw [hAeq] at hy1
  obtain ⟨hz0,hw1,hB9,hBc⟩ :=
    (nineIncomingPrior% five_fifteen_source_boundary) z B w
      hz hB hw hy1 he1
  have hr1 : r=1 := by
    rw [hB9,hw1] at hy2
    simp only [SevenColumn.carry] at hy2
    omega
  rw [hAc,hBc,hB9,hr1] at he2
  have hC9 : C=9 := by
    have hdiv := Nat.mod_add_div C 10
    simp only [SevenColumn.lowDigit] at he2
    omega
  have hA5 : A=5 := by
    simpa only [hz0,Nat.mul_zero,Nat.add_zero] using hAeq
  cases tail2
  rw [hs0,hs1,hs2,hA5,hB9,hC9]

private theorem four_nine_fifteen_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,9,15,9] s 0 0) :
    s=[2,4,17,14] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hz0,hAc⟩ := nongrowing_inverse_unique 4 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  have hA2 : A=2 := by simpa using hAeq
  have hz0' : z=0 := by simpa using hz0
  rw [hAc,hz0'] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hB4,hw1,hBc⟩ := nine_zero_ports B w hB hw hy1 he1
  rw [hBc,hw1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCeq,hr1,hCc⟩ := nongrowing_inverse_unique 15 C 0 1 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 he2
  have hC17 : C=17 := by simpa using hCeq
  have hr1' : r=1 := by simpa using hr1
  rw [hCc,hr1'] at tail2
  obtain ⟨D,v,_s4,hs3,hD,hv,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hD14,_hv0,_hDc⟩ :=
    (nineIncomingBoundary% nine_lower_one_one_boundary) D v hD hv hy3 he3
  cases tail3
  rw [hs0,hs1,hs2,hs3,hA2,hB4,hC17,hD14]

private theorem two_four_seventeen_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,4,17,14] s 0 0) :
    s=[1,2,8,17] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hz0,hAc⟩ := nongrowing_inverse_unique 2 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  have hA1 : A=1 := by simpa using hAeq
  have hz0' : z=0 := by simpa using hz0
  rw [hAc,hz0'] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,hw0,hBc⟩ := nongrowing_inverse_unique 4 B 0 0 w
    (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  have hB2 : B=2 := by simpa using hBeq
  have hw0' : w=0 := by simpa using hw0
  rw [hBc,hw0'] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCeq,hr1,hCc⟩ := nongrowing_inverse_unique 17 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 he2
  have hC8 : C=8 := by simpa using hCeq
  have hr1' : r=1 := by simpa using hr1
  rw [hCc,hr1'] at tail2
  obtain ⟨D,v,_s4,hs3,hD,hv,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDeq,_hv0,_hDc⟩ := nongrowing_inverse_unique 14 D 0 1 v
    (by decide) (by decide) (by decide) hD (by decide) hv hy3 he3
  have hD17 : D=17 := by simpa using hDeq
  cases tail3
  rw [hs0,hs1,hs2,hs3,hA1,hB2,hC8,hD17]

def FourNineFifteenNineHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  6≤L ∧ ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[2,4,17,14] ∧
      NoOverflow [4,9,15,9] (wordPrefix (columnSum e K) 4) 0 0 ∧
      ∃ (f : Nat → Nat) (H : Nat),
        SameNongrowingFourStep (t-1) K e f H [2,4,17,14] [1,2,8,17] ∧
        6≤H ∧ OneTwoEightSeventeenEarlierHistory ((t-1)-1) H f) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[13,5,9,9] ∧
      OverflowTail [9,15,9] (segment (columnSum e K) 1 3) 13 1 1))

theorem actual_four_nine_fifteen_nine_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,9,15,9]) :
    FourNineFifteenNineHistory t L d := by
  have hL6 : 6≤L := by
    by_cases h6 : 6≤L
    · exact h6
    · have hL5 : L=5 := by omega
      have ha := canonical_admissible _ _ _ hd
      have hcenter := ha.2.2.2.2 2 (by omega) (by omega)
      have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
      change columnSum d L 2=15 at h2
      rw [h2] at hcenter
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hm⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 5≤K := by omega
  have hip := (image_four q K L d (by omega) hm).trans hp
  by_cases ho : DecimalDigits.carry q K=0
  · have hKL : K=L := by simpa [nextWidth,ho] using hw
    have hno := nongrowing_prefix q K 4 [4,9,15,9] ha (by omega) ho hip
    have hs := four_nine_fifteen_nine_nongrowing_source _ hno
    have hmode : ∀ s J, Admissible J s → 4≤J →
        wordPrefix (nextColumns s J) 4=[2,4,17,14] →
        DecimalDigits.carry s J=0 := by
      intro s J had hJ hprefix
      exact short_forward_nongrowing 2 [4,17,14] (by decide) (by decide)
        ((nineIncomingPrior% two_four_seventeen_growing_impossible) 14)
        s J had (by change 4≤J; omega) hprefix
    obtain ⟨f,H,hf,hHK,hw2,hm2,ho2,hno2⟩ :=
      actual_nongrowing_four_relation (t-1) K 2 4 17 14 e
        (by omega) he hs hmode
    have hfs := two_four_seventeen_fourteen_nongrowing_source _ hno2
    have hnext := actual_one_two_eight_seventeen_earlier_history
      ((t-1)-1) H f (by omega) hf hfs
    exact ⟨hL6,e,K,he,hK,hw,hm,Or.inl
      ⟨ho,hKL,hs,hno,f,H,⟨hf,hHK,hw2,hm2,ho2,hs,hfs,hno2⟩,by omega,hnext⟩⟩
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K=1 := by omega
    have hKL : K+1=L := by simpa [nextWidth,ho1] using hw
    obtain ⟨h0,htail⟩ := growing_four_frame 4 9 15 9
      (by decide) (by decide) q K ha (by omega) ho1 hip
    have hs := four_nine_fifteen_nine_growing_source _ htail
    have h1 := congrArg (fun s : List Nat => s.getD 0 0) hs
    have h2 := congrArg (fun s : List Nat => s.getD 1 0) hs
    have h3 := congrArg (fun s : List Nat => s.getD 2 0) hs
    change q 1=5 at h1
    change q 2=9 at h2
    change q 3=9 at h3
    have hsource : wordPrefix q 4=[13,5,9,9] := by
      rw [prefix_four,h0,h1,h2,h3]
    exact ⟨hL6,e,K,he,hK,hw,hm,Or.inr ⟨ho1,hKL,hsource,htail⟩⟩

end Actual196FourNineFifteenNineHistory

#print axioms Actual196FourNineFifteenNineHistory.actual_four_nine_fifteen_nine_history
