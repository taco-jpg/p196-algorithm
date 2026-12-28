import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenContinuation

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroElevenFourthProfile
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenScalarSupport
open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
open P196.Direct196Nongrowth.GrowingMatchedOffset

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Direct196Nongrowth.K3NotNineThreeNongrowingZeroSixteenContinuation

/-! Complete imported full8, full16, full17 applications. SOURCE_ONLY_UNCOMPILED. -/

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
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=16 →
    let u := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    ∃ (a : Nat→Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
      carry (columnSum a N) N=1 ∧
      (∀ i, i<L → nextColumns (columnSum a N) N i=u i) ∧
      columnSum a N 2=5+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
      columnSum a N 3=6+9*backCarry (columnSum a N) N 3 ∧
      carry (columnSum a N) 4=backCarry (columnSum a N) N 3 ∧
      columnSum a N 4=8+9*backCarry (columnSum a N) N 4 ∧
      carry (columnSum a N) 5=backCarry (columnSum a N) N 4 ∧
      u 2=11 ∧ T u L 2=3 ∧ R u L 2=7 ∧
      u 3=11 ∧ T u L 3=4 ∧ R u L 3=9 ∧ G 3=9 ∧
      u 4=14 ∧ T u L 4=9 ∧ R u L 4=9 ∧ G 4=9 ∧
      carry u 3=1 ∧ carry (T u L) 3=0 ∧ carry (R u L) 3=0 ∧
      backCarry u L 3=1 ∧ backCarry (T u L) L 3=0 ∧ backCarry (R u L) L 3=1 ∧
      carry u 4=1 ∧ carry (T u L) 4=0 ∧ carry (R u L) 4=0 ∧
      backCarry u L 4=1 ∧ backCarry (T u L) L 4=1 ∧ backCarry (R u L) L 4=1 ∧
      carry u 5=1 ∧ carry (T u L) 5=0 ∧ carry (R u L) 5=0 ∧
      backCarry u L 5=0 ∧ backCarry (T u L) L 5=1 ∧ backCarry (R u L) L 5=1 ∧
      E 2=7 ∧ carry E 2=0 ∧ carry E 3=0 ∧ carry E 4=0 ∧ carry E 5=0 ∧
      backCarry E ell 3=0 ∧
      carry G 3=1 ∧ carry G 4=1 ∧ carry G 5=1 ∧
      ((E 3=6 ∧ E 4=9 ∧
        backCarry G W 3=0 ∧ backCarry G W 4=0 ∧ backCarry G W 5=0 ∧
        backCarry E ell 4=1 ∧ backCarry E ell 5=1) ∨
       (E 3=7 ∧ E 4=0 ∧
        backCarry G W 3=1 ∧ backCarry G W 4=1 ∧ backCarry G W 5=1 ∧
        backCarry E ell 4=0 ∧ backCarry E ell 5≤1)) :=
  global_not_nine_three_nongrowing_zero_sixteen_continuation t ell W d e g hCommon hK3

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)
    (p : Nat→Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)
    (hEleven : columnSum g W 0=11)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hZero : columnSum g W 1=0) :
    columnSum g W 2=16 →
    let u := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    ∃ (a : Nat→Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
      carry (columnSum a N) N=1 ∧
      (∀ i, i<L → nextColumns (columnSum a N) N i=u i) ∧
      columnSum a N 2=5+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
      columnSum a N 3=6+9*backCarry (columnSum a N) N 3 ∧
      carry (columnSum a N) 4=backCarry (columnSum a N) N 3 ∧
      columnSum a N 4=8+9*backCarry (columnSum a N) N 4 ∧
      carry (columnSum a N) 5=backCarry (columnSum a N) N 4 ∧
      u 2=11 ∧ T u L 2=3 ∧ R u L 2=7 ∧
      u 3=11 ∧ T u L 3=4 ∧ R u L 3=9 ∧ G 3=9 ∧
      u 4=14 ∧ T u L 4=9 ∧ R u L 4=9 ∧ G 4=9 ∧
      carry u 3=1 ∧ carry (T u L) 3=0 ∧ carry (R u L) 3=0 ∧
      backCarry u L 3=1 ∧ backCarry (T u L) L 3=0 ∧ backCarry (R u L) L 3=1 ∧
      carry u 4=1 ∧ carry (T u L) 4=0 ∧ carry (R u L) 4=0 ∧
      backCarry u L 4=1 ∧ backCarry (T u L) L 4=1 ∧ backCarry (R u L) L 4=1 ∧
      carry u 5=1 ∧ carry (T u L) 5=0 ∧ carry (R u L) 5=0 ∧
      backCarry u L 5=0 ∧ backCarry (T u L) L 5=1 ∧ backCarry (R u L) L 5=1 ∧
      E 2=7 ∧ carry E 2=0 ∧ carry E 3=0 ∧ carry E 4=0 ∧ carry E 5=0 ∧
      backCarry E ell 3=0 ∧
      carry G 3=1 ∧ carry G 4=1 ∧ carry G 5=1 ∧
      ((E 3=6 ∧ E 4=9 ∧
        backCarry G W 3=0 ∧ backCarry G W 4=0 ∧ backCarry G W 5=0 ∧
        backCarry E ell 4=1 ∧ backCarry E ell 5=1) ∨
       (E 3=7 ∧ E 4=0 ∧
        backCarry G W 3=1 ∧ backCarry G W 4=1 ∧ backCarry G W 5=1 ∧
        backCarry E ell 4=0 ∧ backCarry E ell 5≤1)) :=
  (global_not_nine_three_nongrowing_zero_sixteen_continuation t ell W d e g hCommon hK3).2
    p L hHistory hEleven hcU hcT hcR hZero

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)
    (p : Nat→Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)
    (hEleven : columnSum g W 0=11)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hZero : columnSum g W 1=0)
    (hGSixteen : columnSum g W 2=16) :
    let u := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    ∃ (a : Nat→Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
      carry (columnSum a N) N=1 ∧
      (∀ i, i<L → nextColumns (columnSum a N) N i=u i) ∧
      columnSum a N 2=5+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
      columnSum a N 3=6+9*backCarry (columnSum a N) N 3 ∧
      carry (columnSum a N) 4=backCarry (columnSum a N) N 3 ∧
      columnSum a N 4=8+9*backCarry (columnSum a N) N 4 ∧
      carry (columnSum a N) 5=backCarry (columnSum a N) N 4 ∧
      u 2=11 ∧ T u L 2=3 ∧ R u L 2=7 ∧
      u 3=11 ∧ T u L 3=4 ∧ R u L 3=9 ∧ G 3=9 ∧
      u 4=14 ∧ T u L 4=9 ∧ R u L 4=9 ∧ G 4=9 ∧
      carry u 3=1 ∧ carry (T u L) 3=0 ∧ carry (R u L) 3=0 ∧
      backCarry u L 3=1 ∧ backCarry (T u L) L 3=0 ∧ backCarry (R u L) L 3=1 ∧
      carry u 4=1 ∧ carry (T u L) 4=0 ∧ carry (R u L) 4=0 ∧
      backCarry u L 4=1 ∧ backCarry (T u L) L 4=1 ∧ backCarry (R u L) L 4=1 ∧
      carry u 5=1 ∧ carry (T u L) 5=0 ∧ carry (R u L) 5=0 ∧
      backCarry u L 5=0 ∧ backCarry (T u L) L 5=1 ∧ backCarry (R u L) L 5=1 ∧
      E 2=7 ∧ carry E 2=0 ∧ carry E 3=0 ∧ carry E 4=0 ∧ carry E 5=0 ∧
      backCarry E ell 3=0 ∧
      carry G 3=1 ∧ carry G 4=1 ∧ carry G 5=1 ∧
      ((E 3=6 ∧ E 4=9 ∧
        backCarry G W 3=0 ∧ backCarry G W 4=0 ∧ backCarry G W 5=0 ∧
        backCarry E ell 4=1 ∧ backCarry E ell 5=1) ∨
       (E 3=7 ∧ E 4=0 ∧
        backCarry G W 3=1 ∧ backCarry G W 4=1 ∧ backCarry G W 5=1 ∧
        backCarry E ell 4=0 ∧ backCarry E ell 5≤1)) :=
  (global_not_nine_three_nongrowing_zero_sixteen_continuation t ell W d e g hCommon hK3).2
    p L hHistory hEleven hcU hcT hcR hZero hGSixteen

#print axioms global_not_nine_three_nongrowing_zero_sixteen_continuation
