import P196.NeutralNineCap.EightBulkThirteenPredecessors
import P196.NeutralNineCap.EightBulkRootCharge
import P196.PaperMod11.Words

/-! An actual same-prefix carry obstruction in the root13 branch.
The local obstruction retains the complete physical root and return.
The matched-copy consequence also retains the leading bulk collar at n=0.
No matched prefix is assumed for arbitrary returning caps. -/
namespace NeutralNineCap.EightBulkThirteenMatchedTail

open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

private theorem first (c : Nat) (hc : c≤1) :
    evenTail [9,1,13,9,0,1,1,4] c 1 0=
      [10+(9+c)/10,5,3,10,1,2,5,5] := by
  have hq : (9+c)/10≤1 := by omega
  have hm : (1+(9+c)/10)%10=1+(9+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (1+(9+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have ha : 1+(9+c)/10+9=10+(9+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hm,hd,ha]

/-- The actual root13 corridor requires exit0 immediately before phase1's
coefficient5; this complete root suffix would instead force that exit1. -/
theorem no_returning_full_nine_one_thirteen (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[9,1,13,9,0,1,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hr : word 0++R 0=(P++[9])++[1,13,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨_,Q1,_,_,hQ1,hcQ1,_,_,_,_⟩ :=
    EightBulkThirteenPredecessors.returning_full_thirteen_correlated
      k R hk h (P++[9]) 1 hr
  change X 0=P++[9,1,13,9,0,1,1,4] at hroot
  let c := exitCarry P (C 0)
  have hc : c≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro a ha
    apply hW.source_bounded 0 (by decide) a
    rw [hroot]
    exact List.mem_append_left [9,1,13,9,0,1,1,4] ha)
  let q := (9+c)/10
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [1,13,9,0,1,1,4] 9 (C 0) 1 0 9
  have h1 : X 1=P1++[10+q,5,3,10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [9,1,13,9,0,1,1,4] c 1 0=X 1++[5] at he
    rw [first c hc] at he
    have hh : (P1++[10+q,5,3,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hp : Q1=P1++[10+q] := by
    have he : Q1++[5,3,10,1,2,5]=(P1++[10+q])++[5,3,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right he
  have hcarry : (10+q+exitCarry P1 0)/10=0 := by
    rw [hp,exit_append] at hcQ1
    simpa only [exitCarry] using hcQ1
  omega

private theorem collar_copies_last (n : Nat) :
    ∃ P, word 0++copies (word 0) n=P++[9] := by
  induction n with
  | zero => exact ⟨[0,16,5,8,3,11,14],rfl⟩
  | succ n ih =>
      obtain ⟨P,hP⟩ := ih
      refine ⟨word 0++P,?_⟩
      simp only [copies_succ,hP,List.append_assoc]

/-- Arbitrarily many whole bulk copies cannot precede this root13 tail.
The initially free coefficient is constrained by the true closing charge,
then the actual first-window carry gives the contradiction. -/
theorem no_returning_copies_thirteen_tail (k n : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (a : Nat) (hroot : R 0=copies (word 0) n++[a,13,9,0,1,1,4]) : False := by
  have hr : word 0++R 0=(word 0++copies (word 0) n)++[a,13,9,0,1,1,4] := by
    simp only [hroot,List.append_assoc]
  have ha := (EightBulkThirteenPredecessors.returning_full_thirteen_corridor
    k R hk h (word 0++copies (word 0) n) a hr).1
  have hp : paritySign (copies (word 0) n).length=1 :=
    sign_copies_even (word 0) (by decide) n
  have hparity : paritySign (R 0).length= -1 := by
    rw [hroot,List.length_append,paritySign_add,hp]
    rfl
  have hA : alternatingSum (word 0)= -22 := by decide
  have hcopies : alternatingSum (copies (word 0) n)=(n:Int)*(-22) := by
    simpa only [hA] using alternating_copies_even (word 0) (by decide) n
  have hcharge := EightBulkRootCharge.returning_right_cap_root_charge k R hk h
  rw [hparity,hroot,alternatingSum_append,hcopies,hp] at hcharge
  simp only [alternatingSum,Int.one_mul,Int.sub_zero] at hcharge
  have ha1 : a=1 := by
    rcases ha with ha|ha
    · exact ha
    · rw [ha] at hcharge
      omega
  obtain ⟨P,hP⟩ := collar_copies_last n
  apply no_returning_full_nine_one_thirteen k R hk h P
  calc
    word 0++R 0=(word 0++copies (word 0) n)++[1,13,9,0,1,1,4] := by
      simp only [hroot,ha1,List.append_assoc]
    _=(P++[9])++[1,13,9,0,1,1,4] := by rw [hP]
    _=P++[9,1,13,9,0,1,1,4] := by
      simp only [List.append_assoc,List.singleton_append]

#print axioms no_returning_full_nine_one_thirteen
#print axioms no_returning_copies_thirteen_tail
end NeutralNineCap.EightBulkThirteenMatchedTail
