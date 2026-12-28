import P196.Direct196Nongrowth.K3NotNineThreeNongrowingNineEightCorrelatedProfile

namespace Direct196Nongrowth.K3NotNineThreeNongrowingNineEightCorrelatedProfile.FullAudit
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open Direct196Nongrowth.K3NotNineThreeNongrowingNineEightCorrelatedProfile
set_option autoImplicit false
set_option Elab.async false

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    ((ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1∈[0,2,3,9,14]) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
    columnSum g W 0=11 →
    carry (columnSum p L) L=0 →
    carry (T (columnSum p L) L) L=0 →
    carry (R (columnSum p L) L) L=0 →
    columnSum g W 1=9 → columnSum p L 1=8 →
    let u := columnSum p L
    let G := columnSum g W
    let h := carry u (L-3)
    let k := carry (T u L) (L-3)
    let j := carry (R u L) (L-3)
    T u L 1=17 ∧ R u L 1=14 ∧
    carry u 2=0 ∧ carry (T u L) 2=1 ∧ carry (R u L) 2=1 ∧
    carry u (L-2)=1 ∧ carry (T u L) (L-2)=0 ∧
    carry (R u L) (L-2)=1 ∧
    (u 2=9 ∨ u 2=12 ∨ u 2=13 ∨ u 2=14) ∧
    h≤1 ∧ k≤1 ∧ j≤1 ∧
    carry u 3=u 2/10 ∧ carry (T u L) 3=(T u L 2+1)/10 ∧
    carry (R u L) 3=1 ∧
    (G 2≠3 ∧ G 2≠8 ∧ G 2≠12 ∧ G 2≠17 ∧ G 2≠18) ∧
    ((u 2=9 ∧ T u L 2=9 ∧ R u L 2=9 ∧ G 2=0 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=4 ∧ R u L 2=9 ∧ G 2=0 ∧ h=0 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=4 ∧ R u L 2=10 ∧ G 2=1+j ∧ h=0 ∧ k=1) ∨
    (u 2=12 ∧ T u L 2=5 ∧ R u L 2=11 ∧ G 2=4 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=5 ∧ R u L 2=12 ∧ G 2=5+j ∧ h=1 ∧ k=1) ∨
    (u 2=13 ∧ T u L 2=6 ∧ R u L 2=13 ∧ G 2=7 ∧ h=0 ∧ k=0 ∧ j=0) ∨
    (u 2=13 ∧ T u L 2=6 ∧ R u L 2=14 ∧ G 2=9+j ∧ h=0 ∧ k=1) ∨
    (u 2=13 ∧ T u L 2=7 ∧ R u L 2=15 ∧ G 2=11 ∧ h=1 ∧ k=0 ∧ j=0) ∨
    (u 2=13 ∧ T u L 2=7 ∧ R u L 2=16 ∧ G 2=13+j ∧ h=1 ∧ k=1) ∨
    (u 2=14 ∧ T u L 2=8 ∧ R u L 2=17 ∧ G 2=15+j ∧ h=0 ∧ k=0) ∨
    (u 2=14 ∧ T u L 2=9 ∧ R u L 2=9 ∧ G 2=0 ∧ h=1 ∧ k=0 ∧ j=1)) ∧
    (G 2=9 → u 2=13 ∧ T u L 2=6 ∧ R u L 2=14 ∧
      carry u 3=1 ∧ carry (T u L) 3=0 ∧ carry (R u L) 3=1 ∧
      h=0 ∧ k=1 ∧ j=0) ∧
    ∃ (a : Nat → Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
      carry (columnSum a N) N=1 ∧
      (∀ m, m<L → nextColumns (columnSum a N) N m=u m) ∧
      columnSum a N 1=7+9*backCarry (columnSum a N) N 1 ∧
      carry (columnSum a N) 2=backCarry (columnSum a N) N 1 ∧
      columnSum a N 2=(u 2-7)+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 := by
  exact global_not_nine_three_nongrowing_nine_eight_correlated_profile t ell W d e g hCommon hK3

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)
    (p : Nat → Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)
    (hEleven : columnSum g W 0=11)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hGNine : columnSum g W 1=9) (hUEight : columnSum p L 1=8) :
    let u := columnSum p L
    let G := columnSum g W
    let h := carry u (L-3)
    let k := carry (T u L) (L-3)
    let j := carry (R u L) (L-3)
    T u L 1=17 ∧ R u L 1=14 ∧
    carry u 2=0 ∧ carry (T u L) 2=1 ∧ carry (R u L) 2=1 ∧
    carry u (L-2)=1 ∧ carry (T u L) (L-2)=0 ∧
    carry (R u L) (L-2)=1 ∧
    (u 2=9 ∨ u 2=12 ∨ u 2=13 ∨ u 2=14) ∧
    h≤1 ∧ k≤1 ∧ j≤1 ∧
    carry u 3=u 2/10 ∧ carry (T u L) 3=(T u L 2+1)/10 ∧
    carry (R u L) 3=1 ∧
    (G 2≠3 ∧ G 2≠8 ∧ G 2≠12 ∧ G 2≠17 ∧ G 2≠18) ∧
    ((u 2=9 ∧ T u L 2=9 ∧ R u L 2=9 ∧ G 2=0 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=4 ∧ R u L 2=9 ∧ G 2=0 ∧ h=0 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=4 ∧ R u L 2=10 ∧ G 2=1+j ∧ h=0 ∧ k=1) ∨
    (u 2=12 ∧ T u L 2=5 ∧ R u L 2=11 ∧ G 2=4 ∧ h=1 ∧ k=0 ∧ j=1) ∨
    (u 2=12 ∧ T u L 2=5 ∧ R u L 2=12 ∧ G 2=5+j ∧ h=1 ∧ k=1) ∨
    (u 2=13 ∧ T u L 2=6 ∧ R u L 2=13 ∧ G 2=7 ∧ h=0 ∧ k=0 ∧ j=0) ∨
    (u 2=13 ∧ T u L 2=6 ∧ R u L 2=14 ∧ G 2=9+j ∧ h=0 ∧ k=1) ∨
    (u 2=13 ∧ T u L 2=7 ∧ R u L 2=15 ∧ G 2=11 ∧ h=1 ∧ k=0 ∧ j=0) ∨
    (u 2=13 ∧ T u L 2=7 ∧ R u L 2=16 ∧ G 2=13+j ∧ h=1 ∧ k=1) ∨
    (u 2=14 ∧ T u L 2=8 ∧ R u L 2=17 ∧ G 2=15+j ∧ h=0 ∧ k=0) ∨
    (u 2=14 ∧ T u L 2=9 ∧ R u L 2=9 ∧ G 2=0 ∧ h=1 ∧ k=0 ∧ j=1)) ∧
    (G 2=9 → u 2=13 ∧ T u L 2=6 ∧ R u L 2=14 ∧
      carry u 3=1 ∧ carry (T u L) 3=0 ∧ carry (R u L) 3=1 ∧
      h=0 ∧ k=1 ∧ j=0) ∧
    ∃ (a : Nat → Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
      carry (columnSum a N) N=1 ∧
      (∀ m, m<L → nextColumns (columnSum a N) N m=u m) ∧
      columnSum a N 1=7+9*backCarry (columnSum a N) N 1 ∧
      carry (columnSum a N) 2=backCarry (columnSum a N) N 1 ∧
      columnSum a N 2=(u 2-7)+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 := by
  exact (global_not_nine_three_nongrowing_nine_eight_correlated_profile t ell W d e g hCommon hK3).2
    p L hHistory hEleven hcU hcT hcR hGNine hUEight

#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingNineEightCorrelatedProfile.global_not_nine_three_nongrowing_nine_eight_correlated_profile
end Direct196Nongrowth.K3NotNineThreeNongrowingNineEightCorrelatedProfile.FullAudit
