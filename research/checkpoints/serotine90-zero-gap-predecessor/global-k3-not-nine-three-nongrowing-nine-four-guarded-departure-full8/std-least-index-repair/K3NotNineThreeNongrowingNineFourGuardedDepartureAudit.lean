import P196.Direct196Nongrowth.K3NotNineThreeNongrowingNineFourGuardedDeparture

-- SOURCE_ONLY_UNCOMPILED: literal complete original8 and conditional17 callers.
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false

example (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (((ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=9 →
      columnSum p L 1=4 →
      columnSum p L 2=9 ∧ T (columnSum p L) L 2=9 ∧
      R (columnSum p L) L 2=9 ∧ columnSum g W 2=9 ∧
      carry (columnSum p L) (L-3)=1 ∧
      carry (T (columnSum p L) L) (L-3)=1 ∧
      carry (R (columnSum p L) L) (L-3)=1) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=9 →
      columnSum p L 1=4 →
      ∃ (a : Nat → Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        ∃ j, (3≤j ∧ j+1<L ∧
        columnSum p L j=14 ∧ T (columnSum p L) L j=9 ∧
        R (columnSum p L) L j=9 ∧ columnSum g W j=9 ∧
        backCarry (columnSum p L) L (j+1)=1 ∧
        backCarry (T (columnSum p L) L) L (j+1)=1 ∧
        backCarry (R (columnSum p L) L) L (j+1)=1 ∧
        carry (columnSum p L) (j+1)=1 ∧
        carry (T (columnSum p L) L) (j+1)=0 ∧
        carry (R (columnSum p L) L) (j+1)=0 ∧
        (∀ k, 2≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9)) ∧
          columnSum a N (j-1)=6+9*backCarry (columnSum a N) N (j-1) ∧
          carry (columnSum a N) j=backCarry (columnSum a N) N (j-1) ∧
          columnSum a N j=8+9*backCarry (columnSum a N) N j ∧
          carry (columnSum a N) (j+1)=backCarry (columnSum a N) N j) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=9 →
      columnSum p L 1=4 →
      ∃ (a : Nat → Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        ∃ j, ((3≤j ∧ j+1<L ∧
        columnSum p L j=14 ∧ T (columnSum p L) L j=9 ∧
        R (columnSum p L) L j=9 ∧ columnSum g W j=9 ∧
        backCarry (columnSum p L) L (j+1)=1 ∧
        backCarry (T (columnSum p L) L) L (j+1)=1 ∧
        backCarry (R (columnSum p L) L) L (j+1)=1 ∧
        carry (columnSum p L) (j+1)=1 ∧
        carry (T (columnSum p L) L) (j+1)=0 ∧
        carry (R (columnSum p L) L) (j+1)=0 ∧
        (∀ k, 2≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9)) ∧
          columnSum a N (j-1)=6+9*backCarry (columnSum a N) N (j-1) ∧
          carry (columnSum a N) j=backCarry (columnSum a N) N (j-1) ∧
          columnSum a N j=8+9*backCarry (columnSum a N) N j ∧
          carry (columnSum a N) (j+1)=backCarry (columnSum a N) N j) ∧ 2*j+1≤L ∧
      ∃ q, j<q ∧ 2*q+1≤L ∧ columnSum g W q≠9 ∧
        (∀ k, 1≤k → k<q → columnSum g W k=9) ∧ carry (columnSum g W) q=1 ∧
        ((backCarry (columnSum g W) W q=0 ∧
          (columnSum g W q=4 ∨ columnSum g W q=5 ∨ columnSum g W q=6 ∨ columnSum g W q=7) ∧
          columnSum e ell 1=1 ∧ (∀ k, 2≤k → k<q → columnSum e ell k=9) ∧
          columnSum e ell q=columnSum g W q+10 ∧
          carry (columnSum g W) (q+1)=0 ∧ carry (columnSum e ell) q=0 ∧
          carry (nextColumns (columnSum e ell) ell) q=0 ∧ backCarry (columnSum e ell) ell q=1 ∧
          backCarry (nextColumns (columnSum e ell) ell) ell q=1 ∧
          nextColumns (columnSum e ell) ell q+20=2*columnSum e ell q+backCarry (columnSum e ell) ell (q+1)) ∨
         (backCarry (columnSum g W) W q=1 ∧
          (columnSum g W q=10 ∨ columnSum g W q=11 ∨ columnSum g W q=13 ∨ columnSum g W q=14 ∨
            columnSum g W q=15 ∨ columnSum g W q=16 ∨ columnSum g W q=18) ∧
          columnSum e ell 1=2 ∧ (∀ k, 2≤k → k<q → columnSum e ell k=0) ∧
          columnSum e ell q+9=columnSum g W q ∧
          carry (columnSum g W) (q+1)=1 ∧ carry (columnSum e ell) q=0 ∧
          carry (nextColumns (columnSum e ell) ell) q=0)) := by
  exact Direct196Nongrowth.K3NotNineThreeNongrowingNineFourGuardedDeparture.global_not_nine_three_nongrowing_nine_four_guarded_departure t ell W d e g hCommon hK3

example (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)
    (p : Nat → Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)
    (hEleven : columnSum g W 0=11)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hGNine : columnSum g W 1=9) (hUFour : columnSum p L 1=4) :
    ∃ (a : Nat → Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        ∃ j, ((3≤j ∧ j+1<L ∧
        columnSum p L j=14 ∧ T (columnSum p L) L j=9 ∧
        R (columnSum p L) L j=9 ∧ columnSum g W j=9 ∧
        backCarry (columnSum p L) L (j+1)=1 ∧
        backCarry (T (columnSum p L) L) L (j+1)=1 ∧
        backCarry (R (columnSum p L) L) L (j+1)=1 ∧
        carry (columnSum p L) (j+1)=1 ∧
        carry (T (columnSum p L) L) (j+1)=0 ∧
        carry (R (columnSum p L) L) (j+1)=0 ∧
        (∀ k, 2≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9)) ∧
          columnSum a N (j-1)=6+9*backCarry (columnSum a N) N (j-1) ∧
          carry (columnSum a N) j=backCarry (columnSum a N) N (j-1) ∧
          columnSum a N j=8+9*backCarry (columnSum a N) N j ∧
          carry (columnSum a N) (j+1)=backCarry (columnSum a N) N j) ∧ 2*j+1≤L ∧
      ∃ q, j<q ∧ 2*q+1≤L ∧ columnSum g W q≠9 ∧
        (∀ k, 1≤k → k<q → columnSum g W k=9) ∧ carry (columnSum g W) q=1 ∧
        ((backCarry (columnSum g W) W q=0 ∧
          (columnSum g W q=4 ∨ columnSum g W q=5 ∨ columnSum g W q=6 ∨ columnSum g W q=7) ∧
          columnSum e ell 1=1 ∧ (∀ k, 2≤k → k<q → columnSum e ell k=9) ∧
          columnSum e ell q=columnSum g W q+10 ∧
          carry (columnSum g W) (q+1)=0 ∧ carry (columnSum e ell) q=0 ∧
          carry (nextColumns (columnSum e ell) ell) q=0 ∧ backCarry (columnSum e ell) ell q=1 ∧
          backCarry (nextColumns (columnSum e ell) ell) ell q=1 ∧
          nextColumns (columnSum e ell) ell q+20=2*columnSum e ell q+backCarry (columnSum e ell) ell (q+1)) ∨
         (backCarry (columnSum g W) W q=1 ∧
          (columnSum g W q=10 ∨ columnSum g W q=11 ∨ columnSum g W q=13 ∨ columnSum g W q=14 ∨
            columnSum g W q=15 ∨ columnSum g W q=16 ∨ columnSum g W q=18) ∧
          columnSum e ell 1=2 ∧ (∀ k, 2≤k → k<q → columnSum e ell k=0) ∧
          columnSum e ell q+9=columnSum g W q ∧
          carry (columnSum g W) (q+1)=1 ∧ carry (columnSum e ell) q=0 ∧
          carry (nextColumns (columnSum e ell) ell) q=0)) := by
  exact (Direct196Nongrowth.K3NotNineThreeNongrowingNineFourGuardedDeparture.global_not_nine_three_nongrowing_nine_four_guarded_departure
    t ell W d e g hCommon hK3).2
    p L hHistory hEleven hcU hcT hcR hGNine hUFour

#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingNineFourGuardedDeparture.global_not_nine_three_nongrowing_nine_four_guarded_departure
