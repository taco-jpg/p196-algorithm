import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
import P196.UniformCapLeftTailDynamics.ShiftedNinePrefix
import Lean.PrivateName

/-! Extract the existing uncompiled literal14/6 bridge and phase46
neutral9 following-carry theorem into their exact early accepted closure.
No physical wrapper or original196 entry is asserted. All four proof
bodies retain their statements and complete residual equations. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortySixNineObstructionRaw

macro "ffba_phase46_nine_raw_reverse_digits_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))

def phase46TenResidual (O : List Nat) : List Nat :=
  List.zipWith (·+·) (digits O 1++[4+exitCarry O 1])
    (exitCarry O.reverse 1::(digits O.reverse 1).reverse)

private theorem reverse_one_nine_residual (D : List Nat) (p : Nat) :
    (List.zipWith (·+·) (digits D 1++[p])
      (9::(digits D.reverse 1).reverse)).reverse =
    List.zipWith (·+·) (digits D.reverse 1++[9])
      (p::(digits D 1).reverse) := by
  have hlen : (digits D 1++[p]).length =
      (9::(digits D.reverse 1).reverse).length := by
    simp [digits_length]
  rw [List.reverse_zipWith hlen]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  rw [List.zipWith_comm]
  congr 1
  funext a b
  exact Nat.add_comm _ _

private theorem shifted_nine_fourteen_bridge
    (D : List Nat) (hD : bounded D) :
    ShiftedNinePrefix.word (14::D.reverse) 6 =
      10::(List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
        (9::(digits D.reverse 1).reverse)).reverse := by
  have hf : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hm : (14+exitCarry D 1)%10=4+exitCarry D 1 := by omega
  rw [reverse_one_nine_residual]
  simp only [ShiftedNinePrefix.word,List.reverse_cons,List.reverse_reverse,
    digits_append,digits,exitCarry,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,
    List.zipWith_cons_cons,hm,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
    Nat.zero_add]

private theorem phase46_nine_zero_factor
    (D : List Nat) (hD0 : exitCarry D.reverse 1=0) :
    phase46TenResidual (9::D)=
      0::List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
        (9::(digits D.reverse 1).reverse) := by
  have hrev : exitCarry (9::D).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hD0,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (9::D).reverse 1).reverse =
      9::(digits D.reverse 1).reverse := by
    simpa only [hD0,Nat.add_zero,Nat.reduceMod] using
      (ffba_phase46_nine_raw_reverse_digits_cons 9 D 1)
  simp only [phase46TenResidual,hhi,hrev,digits,exitCarry,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceMod,
    Nat.reduceDiv,Nat.zero_add]

theorem phase46_nine_zero_following
    (D R : List Nat) (hD : bounded D) (hR : bounded R)
    (hD0 : exitCarry D.reverse 1=0)
    (hmap : phase46TenResidual (9::D)=0::R) :
    phase46TenResidual (9::D)=0::R ∧ exitCarry R.reverse 1=1 := by
  let F := List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
    (9::(digits D.reverse 1).reverse)
  have hcat : 0::F=0::R := by
    simpa only [F] using (phase46_nine_zero_factor D hD0).symm.trans hmap
  have hF : F=R := (List.cons.inj hcat).2
  have hbridge : ShiftedNinePrefix.word (14::D.reverse) 6=10::R.reverse := by
    have hstep := shifted_nine_fourteen_bridge D hD
    change ShiftedNinePrefix.word (14::D.reverse) 6=10::F.reverse at hstep
    rw [hF] at hstep
    exact hstep
  have hsource : bounded (14::D.reverse) := by
    intro x hx
    rcases List.mem_cons.mp hx with hx14|hxD
    · rcases hx14 with rfl
      decide
    · exact hD x (List.mem_reverse.mp hxD)
  have hsource0 : exitCarry (14::D.reverse) 0=0 := by
    simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hD0
  have htarget : bounded (ShiftedNinePrefix.word (14::D.reverse) 6) := by
    intro x hx
    rw [hbridge] at hx
    rcases List.mem_cons.mp hx with hx10|hxR
    · rcases hx10 with rfl
      decide
    · exact hR x (List.mem_reverse.mp hxR)
  have hone := ShiftedNinePrefix.source_zero_target_one
    (14::D.reverse) 6 hsource hsource0 htarget
  have hR1 : exitCarry R.reverse 1=1 := by
    simpa only [hbridge,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hone
  exact ⟨hmap,hR1⟩

#print axioms phase46_nine_zero_following
end PhaseFortySixNineObstructionRaw
end UniformCapLeftTailDynamics
