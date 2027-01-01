import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
import Lean.PrivateName

/-! Four new raw g4/b9 obstruction proofs extracted from c3caa7.
Only accepted pre514 project inputs are required. The exact residual
and accepted private helper are bound explicitly. This module does not
assert the physical selected-K2 exclusion or original196 entry. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyEightNineExclusionRaw

macro "ffba_phase48_nine_raw_reverse_digits_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))

def phase48ThirteenResidual (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[2+exitCarry B 1])
    (((13+exitCarry B.reverse 0)%10)::(digits B.reverse 0).reverse)

private theorem phase48_nine_one_factor
    (E : List Nat) (hE1 : exitCarry E.reverse 0=1) :
    phase48ThirteenResidual (9::E)=
      4::List.zipWith (·+·) (digits E 1++[2+exitCarry E 1])
        (0::(digits E.reverse 0).reverse) := by
  have hrev : exitCarry (9::E).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hE1,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (9::E).reverse 0).reverse =
      0::(digits E.reverse 0).reverse := by
    simpa only [hE1,Nat.reduceAdd,Nat.reduceMod] using
      (ffba_phase48_nine_raw_reverse_digits_cons 9 E 0)
  simp only [phase48ThirteenResidual,hhi,hrev,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,
    Nat.reduceDiv,Nat.zero_add]

private theorem phase48_nine_head_eighteen
    (e a r s : Nat) (he : e≤18) (hr : r≤1) (hs : s≤1)
    (hEr : (e+r)/10=1) (hAr : (a+s)/10=1)
    (hhead : a=(e+1)%10) : e=18 := by
  have haBound : a≤9 := by omega
  have ha9 : a=9 := by omega
  have he9 : 9≤e := by omega
  have hmod : (e+1)%10=e-9 := by omega
  rw [hmod] at hhead
  omega

private theorem phase48_aligned_high_head_bound
    (f u : Nat) (hf : f≤18) (hu : u≤1)
    (hcarry : (f+u)/10=1) :
    f%10+(f+u)%10≤17 := by
  by_cases hsmall : f<10
  · have hfm : f%10=f := Nat.mod_eq_of_lt hsmall
    have hsum : f+u=10 := by omega
    rw [hfm,hsum]
    simp only [Nat.reduceMod,Nat.add_zero]
    omega
  · have hfm : f%10=f-10 := by omega
    have hsum : (f+u)%10=f+u-10 := by omega
    rw [hfm,hsum]
    omega

theorem phase48_nine_one_impossible
    (F E A : List Nat)
    (hF : bounded F) (hE : bounded E) (hA : bounded A)
    (hF1 : exitCarry F.reverse 1=1)
    (hE1 : exitCarry E.reverse 0=1)
    (hA1 : exitCarry A.reverse 0=1)
    (hEword : E=N152CarrySeparation.NeutralRunInverse.aligned F 0 1)
    (hmap : phase48ThirteenResidual (9::E)=(4::A)++[4]) : False := by
  have hEne : E≠[] := by
    intro hnil
    have hh := hE1
    rw [hnil] at hh
    change (0 : Nat)=1 at hh
    omega
  have hAne : A≠[] := by
    intro hnil
    have hh := hA1
    rw [hnil] at hh
    change (0 : Nat)=1 at hh
    omega
  have hFne : F≠[] := by
    intro hnil
    apply hEne
    simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,List.reverse_nil,List.zipWith_nil_left] using hEword
  obtain ⟨e,D,hEc⟩ := List.exists_cons_of_ne_nil hEne
  obtain ⟨a,K,hAc⟩ := List.exists_cons_of_ne_nil hAne
  obtain ⟨f,J,hFc⟩ := List.exists_cons_of_ne_nil hFne
  have hD : bounded D := by
    intro x hx
    apply hE x
    rw [hEc]
    exact List.mem_cons_of_mem e hx
  have hK : bounded K := by
    intro x hx
    apply hA x
    rw [hAc]
    exact List.mem_cons_of_mem a hx
  have hJ : bounded J := by
    intro x hx
    apply hF x
    rw [hFc]
    exact List.mem_cons_of_mem f hx
  have he : e≤18 := hE e (by rw [hEc]; exact List.mem_cons_self)
  have hf : f≤18 := hF f (by rw [hFc]; exact List.mem_cons_self)
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hs : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hu : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hEr : (e+exitCarry D.reverse 0)/10=1 := by
    simpa only [hEc,List.reverse_cons,exit_append,exitCarry] using hE1
  have hAr : (a+exitCarry K.reverse 0)/10=1 := by
    simpa only [hAc,List.reverse_cons,exit_append,exitCarry] using hA1
  have hFr : (f+exitCarry J.reverse 1)/10=1 := by
    simpa only [hFc,List.reverse_cons,exit_append,exitCarry] using hF1
  have hcut :
      List.zipWith (·+·) (digits E 1++[2+exitCarry E 1])
        (0::(digits E.reverse 0).reverse)=A++[4] := by
    have hh := congrArg List.tail hmap
    rw [phase48_nine_one_factor E hE1] at hh
    simpa only [List.cons_append,List.tail_cons] using hh
  have hhead : a=(e+1)%10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut
    simpa only [hEc,hAc,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.add_zero] using hh.symm
  have he18 := phase48_nine_head_eighteen e a
    (exitCarry D.reverse 0) (exitCarry K.reverse 0) he hr hs hEr hAr hhead
  have heAligned : e=f%10+(f+exitCarry J.reverse 1)%10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hEword
    simpa only [hEc,hFc,aligned_cons,List.headD_cons,Nat.add_zero] using hh
  have he17 := phase48_aligned_high_head_bound f
    (exitCarry J.reverse 1) hf hu hFr
  omega

#print axioms phase48_nine_one_impossible
end PhaseFortyEightNineExclusionRaw
end UniformCapLeftTailDynamics
