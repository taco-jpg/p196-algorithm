import P196.Direct196Nongrowth.K3NotNineThreeNongrowingNineSevenGuardedDeparture

namespace Direct196Nongrowth.K3NotNineThreeNongrowingNineSevenGuardedDepartureAudit
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (ExistingHeadRefinement t ell W d e g ∧
    ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
    columnSum g W 0=11 →
    carry (columnSum p L) L=0 →
    carry (T (columnSum p L) L) L=0 →
    carry (R (columnSum p L) L) L=0 →
    columnSum g W 1=9 → columnSum p L 1=7 →
    let u := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    let V := nextColumns E ell
    T u L 1=14 ∧ R u L 1=9 ∧
    carry u 2=0 ∧ carry (T u L) 2=1 ∧ carry (R u L) 2=0 ∧
    carry u (L-2)=0 ∧ carry (T u L) (L-2)=1 ∧
    carry (R u L) (L-2)=1 ∧ (u 2=7 ∨ u 2=8 ∨ u 2=9) ∧
    ∃ (a : Nat → Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
      carry (columnSum a N) N=1 ∧
      (∀ k, k<L → nextColumns (columnSum a N) N k=u k) ∧
      columnSum a N 1=6+9*backCarry (columnSum a N) N 1 ∧
      carry (columnSum a N) 2=backCarry (columnSum a N) N 1 ∧
      columnSum a N 2=(u 2-6)+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
      ((G 2≠9 ∧
        (G 2=0 ∨ G 2=1 ∨ G 2=2 ∨ G 2=4 ∨ G 2=5 ∨ G 2=6 ∨
         G 2=7 ∨ G 2=10 ∨ G 2=11 ∨ G 2=13 ∨ G 2=14 ∨
         G 2=15 ∨ G 2=16)) ∨
       (G 2=9 ∧ ((u 2=7 ∧ T u L 2=14 ∧ R u L 2=9 ∧
          carry u 3=0 ∧ carry (T u L) 3=1 ∧ carry (R u L) 3=0 ∧
          carry u (L-3)=0 ∧ carry (T u L) (L-3)=0 ∧
          carry (R u L) (L-3)=1) ∨
         (u 2=8 ∧ T u L 2=16 ∧ R u L 2=14 ∧
          carry u 3=0 ∧ carry (T u L) 3=1 ∧ carry (R u L) 3=1 ∧
          carry u (L-3)=0 ∧ carry (T u L) (L-3)=1 ∧
          carry (R u L) (L-3)=1)) ∧
        (∃ q, 2<q ∧ 2*q+1≤L ∧ G q≠9 ∧
      (∀ k, 1≤k → k<q → G k=9) ∧ carry G q=1 ∧
      ((backCarry G W q=0 ∧
        (G q=4 ∨ G q=5 ∨ G q=6 ∨ G q=7) ∧
        E 1=1 ∧ (∀ k, 2≤k → k<q → E k=9) ∧ E q=G q+10 ∧
        carry G (q+1)=0 ∧ carry E q=0 ∧ carry V q=0 ∧
        backCarry E ell q=1 ∧ backCarry V ell q=1 ∧
        V q+20=2*E q+backCarry E ell (q+1)) ∨
       (backCarry G W q=1 ∧
        (G q=10 ∨ G q=11 ∨ G q=13 ∨ G q=14 ∨
          G q=15 ∨ G q=16 ∨ G q=18) ∧
        E 1=2 ∧ (∀ k, 2≤k → k<q → E k=0) ∧ E q+9=G q ∧
        carry G (q+1)=1 ∧ carry E q=0 ∧ carry V q=0))))) := by
  exact Direct196Nongrowth.K3NotNineThreeNongrowingNineSevenGuardedDeparture.global_not_nine_three_nongrowing_nine_seven_guarded_departure t ell W d e g hCommon hK3

example
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g)
    (p : Nat → Nat) (L : Nat) (hHistory : EarlierHistory t W g p L)
    (hEleven : columnSum g W 0=11)
    (hcU : carry (columnSum p L) L=0)
    (hcT : carry (T (columnSum p L) L) L=0)
    (hcR : carry (R (columnSum p L) L) L=0)
    (hGNine : columnSum g W 1=9)
    (hUSeven : columnSum p L 1=7) :
    let u := columnSum p L
    let G := columnSum g W
    let E := columnSum e ell
    let V := nextColumns E ell
    T u L 1=14 ∧ R u L 1=9 ∧
    carry u 2=0 ∧ carry (T u L) 2=1 ∧ carry (R u L) 2=0 ∧
    carry u (L-2)=0 ∧ carry (T u L) (L-2)=1 ∧
    carry (R u L) (L-2)=1 ∧ (u 2=7 ∨ u 2=8 ∨ u 2=9) ∧
    ∃ (a : Nat → Nat) (N : Nat),
      Canonical (orbit 196 (t-7)) a N ∧ L=N+1 ∧
      carry (columnSum a N) N=1 ∧
      (∀ k, k<L → nextColumns (columnSum a N) N k=u k) ∧
      columnSum a N 1=6+9*backCarry (columnSum a N) N 1 ∧
      carry (columnSum a N) 2=backCarry (columnSum a N) N 1 ∧
      columnSum a N 2=(u 2-6)+9*backCarry (columnSum a N) N 2 ∧
      carry (columnSum a N) 3=backCarry (columnSum a N) N 2 ∧
      ((G 2≠9 ∧
        (G 2=0 ∨ G 2=1 ∨ G 2=2 ∨ G 2=4 ∨ G 2=5 ∨ G 2=6 ∨
         G 2=7 ∨ G 2=10 ∨ G 2=11 ∨ G 2=13 ∨ G 2=14 ∨
         G 2=15 ∨ G 2=16)) ∨
       (G 2=9 ∧ ((u 2=7 ∧ T u L 2=14 ∧ R u L 2=9 ∧
          carry u 3=0 ∧ carry (T u L) 3=1 ∧ carry (R u L) 3=0 ∧
          carry u (L-3)=0 ∧ carry (T u L) (L-3)=0 ∧
          carry (R u L) (L-3)=1) ∨
         (u 2=8 ∧ T u L 2=16 ∧ R u L 2=14 ∧
          carry u 3=0 ∧ carry (T u L) 3=1 ∧ carry (R u L) 3=1 ∧
          carry u (L-3)=0 ∧ carry (T u L) (L-3)=1 ∧
          carry (R u L) (L-3)=1)) ∧
        (∃ q, 2<q ∧ 2*q+1≤L ∧ G q≠9 ∧
      (∀ k, 1≤k → k<q → G k=9) ∧ carry G q=1 ∧
      ((backCarry G W q=0 ∧
        (G q=4 ∨ G q=5 ∨ G q=6 ∨ G q=7) ∧
        E 1=1 ∧ (∀ k, 2≤k → k<q → E k=9) ∧ E q=G q+10 ∧
        carry G (q+1)=0 ∧ carry E q=0 ∧ carry V q=0 ∧
        backCarry E ell q=1 ∧ backCarry V ell q=1 ∧
        V q+20=2*E q+backCarry E ell (q+1)) ∨
       (backCarry G W q=1 ∧
        (G q=10 ∨ G q=11 ∨ G q=13 ∨ G q=14 ∨
          G q=15 ∨ G q=16 ∨ G q=18) ∧
        E 1=2 ∧ (∀ k, 2≤k → k<q → E k=0) ∧ E q+9=G q ∧
        carry G (q+1)=1 ∧ carry E q=0 ∧ carry V q=0))))) := by
  exact (Direct196Nongrowth.K3NotNineThreeNongrowingNineSevenGuardedDeparture.global_not_nine_three_nongrowing_nine_seven_guarded_departure t ell W d e g hCommon hK3).2
    p L hHistory hEleven hcU hcT hcR hGNine hUSeven

#print axioms Direct196Nongrowth.K3NotNineThreeNongrowingNineSevenGuardedDeparture.global_not_nine_three_nongrowing_nine_seven_guarded_departure
end Direct196Nongrowth.K3NotNineThreeNongrowingNineSevenGuardedDepartureAudit
