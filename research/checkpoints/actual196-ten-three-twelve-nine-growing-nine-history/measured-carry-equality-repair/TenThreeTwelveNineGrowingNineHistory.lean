import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenThreeTwelveNineThreeGrowingHistory

/-! SOURCE_ONLY_UNCOMPILED.
Extend the SAME two growing witnesses in the terminal-nine case.
The original two history records remain intact; no predecessor is selected.
The sixth neutral choice is fixed by the accepted generic output bound. -/
namespace P196.Actual196NongrowthAdjacency.TenThreeTwelveNineGrowingNineHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)
open P196.Actual196NongrowthAdjacency.TenThreeTwelveNineThreeGrowingHistory
set_option autoImplicit false
set_option Elab.async false

macro "growingNineBound[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FiveSevenSevenSixthGrowingBounds
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

def GrowingGrowingNineHistory
    (t W : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat) : Prop :=
  GrowingGrowingHistory t W 9 d e K f J ∧
  11≤J ∧ 12≤K ∧ 13≤W ∧
  ∃ x y z w s,
    SecondGrowingPorts (columnSum f J) J x y z w s ∧
    FirstGrowingPorts (columnSum e K) K 0 1 1 0 ∧
    wordPrefix (columnSum e K) 6=[9,13,8,10,11,7] ∧
    wordPrefix (columnSum f J) 6=[18,4+9*x,4+9*y,6+9*z,5+9*w,2+9*s] ∧
    DecimalDigits.carry (columnSum e K) 6=0 ∧
    DecimalDigits.carry (columnSum f J) 6=s ∧
    (J=11 → s=0)

theorem refine_same_growing_growing_nine
    (t W : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat)
    (history : GrowingGrowingHistory t W 9 d e K f J) :
    GrowingGrowingNineHistory t W d e K f J := by
  have retained := history
  rcases history with
    ⟨initial,previous,_clock,oneMoreF,oldWideF,oldWideE,oldWideW,
      n,first,_emission,_oldLow6,_oldHigh6,x,y,z,w,s,second,_oldCenter⟩
  rcases initial with
    ⟨rowE,_can,_positive,oneMoreE,_initialWideE,_initialWideW,
      _Ypositive,_Ybound,word,_oldPorts⟩
  rcases rowE with ⟨ce,_widthE,mapE,modeE⟩
  rcases previous with ⟨cf,_widthF,mapF,modeF⟩
  let q := columnSum e K
  let p := columnSum f J
  have adE : Admissible K q := canonical_admissible _ _ _ ce
  have adF : Admissible J p := canonical_admissible _ _ _ cf
  have keptFirst := first
  have keptSecond := second
  rcases first with ⟨_aBit,_bBit,_cBit,_nBit,sourceE,lowerE,upperE,_tailE⟩
  rcases second with ⟨_xBit,_yBit,_zBit,wBit,sBit,sourceF,lowerF,upperF,_tailF⟩
  have q4 : q 4=11 := congrArg (fun xs : List Nat => xs.getD 4 0) sourceE
  have qLow5 : DecimalDigits.carry q 5=1 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) lowerE
  have qHigh4 : DecimalDigits.carry q (K-4)=1 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) upperE
  have qHigh5 : DecimalDigits.carry q (K-5)=n :=
    congrArg (fun xs : List Nat => xs.getD 5 0) upperE
  have ninth : nextColumns q K 5=2+7 :=
    (mapE 5 (by omega)).trans
      (congrArg (fun xs : List Nat => xs.getD 5 0) word)
  obtain ⟨qSixth,qLow6⟩ := growing_actual_interior_balance q K 5 2 7 1
    adE (by decide) (by omega) modeE (by decide) (by decide) (by decide)
    q4 qLow5 (by rw [show K-5+1=K-4 by omega,qHigh4]) ninth
  rw [qHigh5] at qSixth qLow6
  have p4 : p 4=5+9*w :=
    congrArg (fun xs : List Nat => xs.getD 4 0) sourceF
  have pLow5 : DecimalDigits.carry p 5=w :=
    congrArg (fun xs : List Nat => xs.getD 5 0) lowerF
  have pHigh4 : DecimalDigits.carry p (J-4)=w :=
    congrArg (fun xs : List Nat => xs.getD 4 0) upperF
  have pHigh5 : DecimalDigits.carry p (J-5)=s :=
    congrArg (fun xs : List Nat => xs.getD 5 0) upperF
  have outputF : nextColumns p J 5=q 5 := mapF 5 (by omega)
  have sixthBound := growingNineBound[output_bound] p J 5 5 w (q 5)
    adF (by decide) (by omega) modeF p4 pLow5 pHigh4 outputF
  have nZero : n=0 := by omega
  have q5 : q 5=7 := by omega
  have qLowSix : DecimalDigits.carry q 6=0 := qLow6.trans nZero
  rw [nZero] at keptFirst
  have seventh : nextColumns p J 5=5+2 := by simpa only [q5] using outputF
  obtain ⟨pSixth,pLow6⟩ := growing_actual_interior_balance p J 5 5 2 w
    adF (by decide) (by omega) modeF (by decide) (by decide) wBit
    p4 pLow5 (by rw [show J-5+1=J-4 by omega,pHigh4]) seventh
  rw [pHigh5] at pSixth pLow6
  have sourceSixE : wordPrefix q 6=[9,13,8,10,11,7] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=[9,13,8,10,11,7]
    have extension := congrArg (fun xs : List Nat => xs ++ [q 5]) sourceE
    change [q 0,q 1,q 2,q 3,q 4,q 5]=[9,13,8,10,11,q 5] at extension
    simpa only [q5] using extension
  have sourceSixF :
      wordPrefix p 6=[18,4+9*x,4+9*y,6+9*z,5+9*w,2+9*s] := by
    change [p 0,p 1,p 2,p 3,p 4,p 5]=[18,4+9*x,4+9*y,6+9*z,5+9*w,2+9*s]
    have extension := congrArg (fun xs : List Nat => xs ++ [p 5]) sourceF
    change [p 0,p 1,p 2,p 3,p 4,p 5]=
      [18,4+9*x,4+9*y,6+9*z,5+9*w,p 5] at extension
    simpa only [pSixth] using extension
  have wideE : 12≤K := by
    apply Nat.le_of_not_lt
    intro small
    rcases (show K=10 ∨ K=11 by omega) with ten | eleven
    · have reflected := adE.2.2.2.1 4 (by omega)
      rw [show K-1-4=5 by omega,q4,q5] at reflected
      omega
    · have even := adE.2.2.2.2 5 (by omega) (by omega)
      rw [q5] at even
      omega
  have center : J=11 → s=0 := by
    intro eleven
    have even := adF.2.2.2.2 5 (by omega) (by omega)
    rw [pSixth] at even
    omega
  exact ⟨retained,(by omega),wideE,(by omega),
    x,y,z,w,s,keptSecond,keptFirst,sourceSixE,sourceSixF,qLowSix,pLow6,center⟩

#print axioms refine_same_growing_growing_nine
end P196.Actual196NongrowthAdjacency.TenThreeTwelveNineGrowingNineHistory
