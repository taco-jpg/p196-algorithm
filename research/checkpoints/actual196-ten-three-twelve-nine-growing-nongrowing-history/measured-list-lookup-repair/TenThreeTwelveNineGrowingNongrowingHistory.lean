import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenThreeTwelveNineThreeGrowingHistory
import P196.Direct196Overflow.BTenEighteenZeroNineReturn

/-! SOURCE_ONLY_UNCOMPILED.
Terminal seven/nine after a supplied G edge and a supplied NG edge.
Both original witnesses and complete column maps are retained.
Every scalar inverse below reuses an accepted supplier. -/
namespace P196.Actual196NongrowthAdjacency.TenThreeTwelveNineGrowingNongrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)
open P196.Actual196NongrowthAdjacency.TenThreeTwelveNineThreeGrowingHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

macro "gnFront[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NineFourteenTenThreeReturnFrontier
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "gnCell[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let owner := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "gnPrefix[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let owner := `Direct196Overflow.ZeroGapASecondActual
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem nongrowing_six_columns
    (p : Nat → Nat) (J a b c n u : Nat)
    (abit : a<2) (bbit : b<2) (cbit : c<2) (nbit : n<2) (ubit : u<2)
    (ad : Admissible J p) (room : 6≤J) (mode : DecimalDigits.carry p J=0)
    (image : wordPrefix (nextColumns p J) 6=
      [9,13,8+9*a,1+9*b,2+9*c,7-2*u+9*n]) :
    wordPrefix p 6=[4,16,13+5*a,10*(1-a)+4*b,10*b+(1+a+9*c)/2,
      10*((1+a+9*c)%2)+(7-2*u+9*n-b)/2] ∧
    [DecimalDigits.carry p 0,DecimalDigits.carry p 1,
      DecimalDigits.carry p 2,DecimalDigits.carry p 3,
      DecimalDigits.carry p 4,DecimalDigits.carry p 5,
      DecimalDigits.carry p 6]=[0,0,1,1,1-a,b,(1+a+9*c)%2] ∧
    [DecimalDigits.carry p J,DecimalDigits.carry p (J-1),
      DecimalDigits.carry p (J-2),DecimalDigits.carry p (J-3),
      DecimalDigits.carry p (J-4),DecimalDigits.carry p (J-5),
      DecimalDigits.carry p (J-6)]=
      [0,1,1,1-a,b,(1+a+9*c)%2,(7-2*u+9*n-b)%2] := by
  have y0 : nextColumns p J 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have cell0 := gnFront[ng_cell] p J 0 0 0 9
    ad (by omega) mode rfl mode y0
  obtain ⟨p0,low1,high1⟩ := gnFront[ng_0_0_9] _ _ _ cell0
  have y1 : nextColumns p J 1=13 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) image
  have cell1 := gnCell[ng_cell] p J 1 0 1 13
    ad (by omega) mode low1 high1 y1
  obtain ⟨p1,high2,low2⟩ := gnCell[ng_old_inverse] _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  change p 1=16 at p1
  change DecimalDigits.carry p (J-2)=1 at high2
  change DecimalDigits.carry p 2=1 at low2
  have y2 : nextColumns p J 2=8+9*a :=
    congrArg (fun xs : List Nat => xs.getD 2 0) image
  have cell2 := gnCell[ng_cell] p J 2 1 1 (8+9*a)
    ad (by omega) mode low2 high2 y2
  obtain ⟨raw2,far3,low3⟩ := gnCell[ng_old_inverse] _ _ _ _ _ _ cell2
    (by omega) (by omega) (by omega) (by decide)
  have p2 : p 2=13+5*a := by
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> simpa using raw2
  have high3 : DecimalDigits.carry p (J-3)=1-a := by
    rcases (show a=0 ∨ a=1 by omega) with rfl | rfl <;> simpa using far3
  have y3 : nextColumns p J 3=1+9*b :=
    congrArg (fun xs : List Nat => xs.getD 3 0) image
  have cell3 := gnCell[ng_cell] p J 3 1 (1-a) (1+9*b)
    ad (by omega) mode low3 high3 y3
  obtain ⟨raw3,far4,low4⟩ := gnCell[ng_old_inverse] _ _ _ _ _ _ cell3
    (by omega) (by omega) (by omega) (by decide)
  have p3 : p 3=10*(1-a)+4*b := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> simpa using raw3
  have high4 : DecimalDigits.carry p (J-4)=b := by
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> simpa using far4
  have y4 : nextColumns p J 4=2+9*c :=
    congrArg (fun xs : List Nat => xs.getD 4 0) image
  have cell4 := gnCell[ng_cell] p J 4 (1-a) b (2+9*c)
    ad (by omega) mode low4 high4 y4
  obtain ⟨p4,high5,low5⟩ := gnCell[ng_old_inverse] _ _ _ _ _ _ cell4
    (by omega) (by omega) (by omega) (by omega)
  have sub4 : 2+9*c-(1-a)=1+a+9*c := by omega
  rw [sub4] at p4 high5
  have y5 : nextColumns p J 5=7-2*u+9*n :=
    congrArg (fun xs : List Nat => xs.getD 5 0) image
  have cell5 := gnCell[ng_cell] p J 5 b ((1+a+9*c)%2) (7-2*u+9*n)
    ad (by omega) mode low5 high5 y5
  obtain ⟨p5,high6,low6⟩ := gnCell[ng_old_inverse] _ _ _ _ _ _ cell5
    (by omega) (by omega) (by omega) bbit
  refine ⟨?_,?_,?_⟩
  · change [p 0,p 1,p 2,p 3,p 4,p 5]=_
    rw [p0,p1,p2,p3,p4,p5]
  · change [0,DecimalDigits.carry p 1,DecimalDigits.carry p 2,
      DecimalDigits.carry p 3,DecimalDigits.carry p 4,
      DecimalDigits.carry p 5,DecimalDigits.carry p 6]=_
    rw [low1,low2,low3,low4,low5,low6]
  · rw [mode,high1,high2,high3,high4,high5,high6]

def GrowingNongrowingTerminalHistory
    (t W u : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat) : Prop :=
  GrowingIncomingHistory t W (9-2*u) d e K ∧
  PreviousColumnRow (t-1) K e f J 0 ∧ u<2 ∧ J=K ∧ 11≤K ∧ 12≤W ∧
  ∃ a b c n,
    FirstGrowingPorts (columnSum e K) K a b c n ∧
    wordPrefix (columnSum e K) 6=
      [9,13,8+9*a,1+9*b,2+9*c,7-2*u+9*n] ∧
    DecimalDigits.carry (columnSum e K) 6=n ∧
    wordPrefix (columnSum f J) 6=
      [4,16,13+5*a,10*(1-a)+4*b,10*b+(1+a+9*c)/2,
       10*((1+a+9*c)%2)+(7-2*u+9*n-b)/2] ∧
    [DecimalDigits.carry (columnSum f J) 0,DecimalDigits.carry (columnSum f J) 1,
      DecimalDigits.carry (columnSum f J) 2,DecimalDigits.carry (columnSum f J) 3,
      DecimalDigits.carry (columnSum f J) 4,DecimalDigits.carry (columnSum f J) 5,
      DecimalDigits.carry (columnSum f J) 6]=[0,0,1,1,1-a,b,(1+a+9*c)%2] ∧
    [DecimalDigits.carry (columnSum f J) J,DecimalDigits.carry (columnSum f J) (J-1),
      DecimalDigits.carry (columnSum f J) (J-2),DecimalDigits.carry (columnSum f J) (J-3),
      DecimalDigits.carry (columnSum f J) (J-4),DecimalDigits.carry (columnSum f J) (J-5),
      DecimalDigits.carry (columnSum f J) (J-6)]=
      [0,1,1,1-a,b,(1+a+9*c)%2,(7-2*u+9*n-b)%2] ∧
    (K=11 → n=1)

theorem refine_same_growing_nongrowing_terminal
    (t W u : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) (J : Nat)
    (ubit : u<2)
    (history : GrowingIncomingHistory t W (9-2*u) d e K)
    (previous : PreviousColumnRow (t-1) K e f J 0) :
    GrowingNongrowingTerminalHistory t W u d e K f J := by
  have retained := history
  have retainedPrevious := previous
  rcases history with
    ⟨rowE,_can,_positive,oneMore,oldWide,_currentWide,_Ypositive,_Ybound,word,
      a,b,c,n,ports,_oldEmission,_oldLow6,_oldHigh6,_oldCenter⟩
  rcases rowE with ⟨ce,_widthE,mapE,modeE⟩
  rcases previous with ⟨cf,widthF,mapF,modeF⟩
  have sameWidth : J=K := by simpa [nextWidth,modeF] using widthF
  let q := columnSum e K
  let p := columnSum f J
  have adE : Admissible K q := canonical_admissible _ _ _ ce
  have adF : Admissible J p := canonical_admissible _ _ _ cf
  have keptPorts := ports
  rcases ports with ⟨abit,bbit,cbit,nbit,sourceE,lowerE,upperE,_tailE⟩
  have q3 : q 3=1+9*b :=
    congrArg (fun xs : List Nat => xs.getD 3 0) sourceE
  have q4 : q 4=2+9*c :=
    congrArg (fun xs : List Nat => xs.getD 4 0) sourceE
  have low5 : DecimalDigits.carry q 5=c :=
    congrArg (fun xs : List Nat => xs.getD 5 0) lowerE
  have high4 : DecimalDigits.carry q (K-4)=c :=
    congrArg (fun xs : List Nat => xs.getD 4 0) upperE
  have high5 : DecimalDigits.carry q (K-5)=n :=
    congrArg (fun xs : List Nat => xs.getD 5 0) upperE
  have output : nextColumns q K 5=2+(7-2*u) := by
    have original := (mapE 5 (by omega)).trans
      (congrArg (fun xs : List Nat => xs.getD 5 0) word)
    change nextColumns q K 5=9-2*u at original
    omega
  obtain ⟨q5,low6⟩ := growing_actual_interior_balance q K 5 2 (7-2*u) c
    adE (by decide) (by omega) modeE (by omega) (by omega) cbit
    q4 low5 (by rw [show K-5+1=K-4 by omega,high4]) output
  rw [high5] at q5 low6
  have sourceSixE : wordPrefix q 6=
      [9,13,8+9*a,1+9*b,2+9*c,7-2*u+9*n] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    have extension := congrArg (fun xs : List Nat => xs ++ [q 5]) sourceE
    change [q 0,q 1,q 2,q 3,q 4,q 5]=[9,13,8+9*a,1+9*b,2+9*c,q 5] at extension
    simpa only [q5] using extension
  have imageF := (gnPrefix[prefix_congr] (nextColumns p J) q K 6
    (by omega) mapF).trans sourceSixE
  obtain ⟨sourceF,lowerF,upperF⟩ :=
    nongrowing_six_columns p J a b c n u abit bbit cbit nbit ubit
      adF (by omega) modeF imageF
  have wide : 11≤K := by
    apply Nat.le_of_not_lt
    intro small
    rcases (show K=9 ∨ K=10 by omega) with nine | ten
    · have reflected := adE.2.2.2.1 3 (by omega)
      rw [show K-1-3=5 by omega,q3,q5] at reflected
      omega
    · have reflected := adE.2.2.2.1 4 (by omega)
      rw [show K-1-4=5 by omega,q4,q5] at reflected
      omega
  have center : K=11 → n=1 := by
    intro eleven
    have even := adE.2.2.2.2 5 (by omega) (by omega)
    rw [q5] at even
    omega
  exact ⟨retained,retainedPrevious,ubit,sameWidth,wide,(by omega),
    a,b,c,n,keptPorts,sourceSixE,low6,sourceF,lowerF,upperF,center⟩

#print axioms refine_same_growing_nongrowing_terminal
end P196.Actual196NongrowthAdjacency.TenThreeTwelveNineGrowingNongrowingHistory
