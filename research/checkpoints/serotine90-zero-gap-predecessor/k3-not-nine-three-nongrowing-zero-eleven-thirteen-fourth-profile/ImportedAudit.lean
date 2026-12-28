import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenThirteenFourthProfile

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenThirteenFourthProfile
set_option autoImplicit false
set_option Elab.async false

/-! Literal full8 result and complete SAME-witness full18 application.
SOURCE_ONLY_UNCOMPILED; all guards are supplied by the original frame. -/

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (
    (
    ((ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2≠9 ∧
        (columnSum p L 2=10 ∨ columnSum p L 2=11)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      (columnSum p L 2=10 → columnSum g W 2=4 ∨ columnSum g W 2=5 ∨
        columnSum g W 2=6 ∨ columnSum g W 2=7 ∨ columnSum g W 2=10) ∧
      (columnSum p L 2=11 → columnSum g W 2=11 ∨ columnSum g W 2=13 ∨
        columnSum g W 2=14 ∨ columnSum g W 2=15 ∨ columnSum g W 2=16) ∧
      (columnSum e ell 2=1 ∨ columnSum e ell 2=2 ∨
        columnSum e ell 2=4 ∨ columnSum e ell 2=5 ∨
        columnSum e ell 2=6 ∨ columnSum e ell 2=7)
    ) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum p L 2=11 →
      (4≤columnSum p L 3 ∧ columnSum p L 3≤15) ∧
      columnSum g W 2≠11 ∧
      (columnSum g W 2=13 ∨ columnSum g W 2=14 ∨
        columnSum g W 2=15 ∨ columnSum g W 2=16)
    ) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum p L 2=11 →
      columnSum g W 2=13 →
      T (columnSum p L) L 2=2 ∧
      R (columnSum p L) L 2=6 ∧
      carry (columnSum p L) 3=1 ∧
      carry (T (columnSum p L) L) 3=0 ∧
      carry (R (columnSum p L) L) 3=0 ∧
      backCarry (columnSum p L) L 3=0 ∧
      backCarry (T (columnSum p L) L) L 3=1 ∧
      backCarry (R (columnSum p L) L) L 3=0 ∧
      columnSum e ell 2=4 ∧
      columnSum e ell 3=9 ∧
      nextColumns (columnSum e ell) ell 3=9 ∧
      carry (columnSum e ell) 3=0 ∧
      carry (nextColumns (columnSum e ell) ell) 3=0 ∧
      backCarry (columnSum e ell) ell 3=1 ∧
      backCarry (nextColumns (columnSum e ell) ell) ell 3=1 ∧
      carry (columnSum e ell) 4=0 ∧
      carry (nextColumns (columnSum e ell) ell) 4=0 ∧
      backCarry (columnSum e ell) ell 4=1 ∧
      backCarry (nextColumns (columnSum e ell) ell) ell 4=1 ∧
      (
        (columnSum p L 3=5 ∧ T (columnSum p L) L 3=11 ∧
          R (columnSum p L) L 3=2 ∧ columnSum g W 3=5 ∧
          carry (columnSum p L) 4=0 ∧
          carry (T (columnSum p L) L) 4=1 ∧
          carry (R (columnSum p L) L) 4=0 ∧
          backCarry (columnSum p L) L 4=0 ∧
          backCarry (T (columnSum p L) L) L 4=0 ∧
          backCarry (R (columnSum p L) L) L 4=1 ∧
          carry (columnSum g W) 4=0 ∧
          backCarry (columnSum g W) W 3=0) ∨
        (columnSum p L 3=6 ∧ T (columnSum p L) L 3=13 ∧
          R (columnSum p L) L 3=7 ∧ columnSum g W 3=14 ∧
          carry (columnSum p L) 4=0 ∧
          carry (T (columnSum p L) L) 4=1 ∧
          carry (R (columnSum p L) L) 4=0 ∧
          backCarry (columnSum p L) L 4=0 ∧
          backCarry (T (columnSum p L) L) L 4=1 ∧
          backCarry (R (columnSum p L) L) L 4=0 ∧
          carry (columnSum g W) 4=1 ∧
          backCarry (columnSum g W) W 3=1)
      ) ∧
      ∃ (a : Nat → Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧
        4≤N ∧ nextWidth (columnSum a N) N=L ∧
        (∀ i, i<L → nextColumns (columnSum a N) N i=columnSum p L i) ∧
        carry (columnSum a N) N=1 ∧
        columnSum a N 2=5+9*backCarry (columnSum a N) N 2 ∧
        carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
        (columnSum p L 3=5 →
          (columnSum a N 3=0 ∧ carry (columnSum a N) 4=0 ∧
            backCarry (columnSum a N) N 3=0) ∨
          (columnSum a N 2=14 ∧ columnSum a N 3=9 ∧
            carry (columnSum a N) 3=1 ∧ carry (columnSum a N) 4=1 ∧
            backCarry (columnSum a N) N 2=1 ∧
            backCarry (columnSum a N) N 3=1 ∧
            backCarry (columnSum a N) N 4=1)) ∧
        (columnSum p L 3=6 →
          columnSum a N 3=1+9*backCarry (columnSum a N) N 3 ∧
          carry (columnSum a N) 4=backCarry (columnSum a N) N 3) :=
  global_not_nine_three_nongrowing_zero_eleven_thirteen_fourth_profile t ell W d e g hCommon hK3

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)

    (p : Nat → Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)
    (hEleven : columnSum g W 0=11)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hZero : columnSum g W 1=0)
    (hUEleven : columnSum p L 2=11)
    (hGThirteen : columnSum g W 2=13) :
      T (columnSum p L) L 2=2 ∧
      R (columnSum p L) L 2=6 ∧
      carry (columnSum p L) 3=1 ∧
      carry (T (columnSum p L) L) 3=0 ∧
      carry (R (columnSum p L) L) 3=0 ∧
      backCarry (columnSum p L) L 3=0 ∧
      backCarry (T (columnSum p L) L) L 3=1 ∧
      backCarry (R (columnSum p L) L) L 3=0 ∧
      columnSum e ell 2=4 ∧
      columnSum e ell 3=9 ∧
      nextColumns (columnSum e ell) ell 3=9 ∧
      carry (columnSum e ell) 3=0 ∧
      carry (nextColumns (columnSum e ell) ell) 3=0 ∧
      backCarry (columnSum e ell) ell 3=1 ∧
      backCarry (nextColumns (columnSum e ell) ell) ell 3=1 ∧
      carry (columnSum e ell) 4=0 ∧
      carry (nextColumns (columnSum e ell) ell) 4=0 ∧
      backCarry (columnSum e ell) ell 4=1 ∧
      backCarry (nextColumns (columnSum e ell) ell) ell 4=1 ∧
      (
        (columnSum p L 3=5 ∧ T (columnSum p L) L 3=11 ∧
          R (columnSum p L) L 3=2 ∧ columnSum g W 3=5 ∧
          carry (columnSum p L) 4=0 ∧
          carry (T (columnSum p L) L) 4=1 ∧
          carry (R (columnSum p L) L) 4=0 ∧
          backCarry (columnSum p L) L 4=0 ∧
          backCarry (T (columnSum p L) L) L 4=0 ∧
          backCarry (R (columnSum p L) L) L 4=1 ∧
          carry (columnSum g W) 4=0 ∧
          backCarry (columnSum g W) W 3=0) ∨
        (columnSum p L 3=6 ∧ T (columnSum p L) L 3=13 ∧
          R (columnSum p L) L 3=7 ∧ columnSum g W 3=14 ∧
          carry (columnSum p L) 4=0 ∧
          carry (T (columnSum p L) L) 4=1 ∧
          carry (R (columnSum p L) L) 4=0 ∧
          backCarry (columnSum p L) L 4=0 ∧
          backCarry (T (columnSum p L) L) L 4=1 ∧
          backCarry (R (columnSum p L) L) L 4=0 ∧
          carry (columnSum g W) 4=1 ∧
          backCarry (columnSum g W) W 3=1)
      ) ∧
      ∃ (a : Nat → Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧
        4≤N ∧ nextWidth (columnSum a N) N=L ∧
        (∀ i, i<L → nextColumns (columnSum a N) N i=columnSum p L i) ∧
        carry (columnSum a N) N=1 ∧
        columnSum a N 2=5+9*backCarry (columnSum a N) N 2 ∧
        carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
        (columnSum p L 3=5 →
          (columnSum a N 3=0 ∧ carry (columnSum a N) 4=0 ∧
            backCarry (columnSum a N) N 3=0) ∨
          (columnSum a N 2=14 ∧ columnSum a N 3=9 ∧
            carry (columnSum a N) 3=1 ∧ carry (columnSum a N) 4=1 ∧
            backCarry (columnSum a N) N 2=1 ∧
            backCarry (columnSum a N) N 3=1 ∧
            backCarry (columnSum a N) N 4=1)) ∧
        (columnSum p L 3=6 →
          columnSum a N 3=1+9*backCarry (columnSum a N) N 3 ∧
          carry (columnSum a N) 4=backCarry (columnSum a N) N 3) :=
  (global_not_nine_three_nongrowing_zero_eleven_thirteen_fourth_profile t ell W d e g hCommon hK3).2
    p L hHistory hEleven hcU hcT hcR hZero hUEleven hGThirteen

#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenThirteenFourthProfile.global_not_nine_three_nongrowing_zero_eleven_thirteen_fourth_profile
