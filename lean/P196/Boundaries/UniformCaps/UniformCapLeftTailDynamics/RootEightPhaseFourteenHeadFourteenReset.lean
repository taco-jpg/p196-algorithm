import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.ShiftedZeroPrefix

/-! The full terminal16 converts the phase14 head14 factor into the
accepted shifted-zero carry obstruction. The same remaining word C is
retained, including its actual reverse inlet1. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenHeadFourteenReset
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem reverse_shifted_tail (R : List Nat) (p : Nat) :
    (List.zipWith (·+·) (digits R 0++[p])
      (0::(digits R.reverse 0).reverse)).reverse =
      ShiftedZeroPrefix.word R.reverse p := by
  have hlen : (digits R 0++[p]).length =
      (0::(digits R.reverse 0).reverse).length := by
    simp [digits_length]
  unfold ShiftedZeroPrefix.word
  rw [List.reverse_zipWith hlen]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append]
  rw [List.zipWith_comm]
  congr 1
  funext a b
  exact Nat.add_comm _ _

/-- The map retains both leading cells and the terminal16. Its remaining
target is exactly C++[16], so the reset theorem gives the reverse inlet1
carry of the SAME C, not a separately selected prefix. -/
theorem phase14_four_nine_tail_zero
    (R C : List Nat) (hR : bounded R) (hC : bounded C)
    (hr : exitCarry R.reverse 0=1)
    (hmap : phase14Prefix (4::9::R)=(11::14::C)++[16]) :
    ShiftedZeroPrefix.word R.reverse (8+exitCarry R 0)=(C++[16]).reverse ∧
      exitCarry C.reverse 1=0 := by
  have hrev : exitCarry (4::9::R).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (4::9::R).reverse 0).reverse =
      5::0::(digits R.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append,
      exit_append,exitCarry,hr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  let F := List.zipWith (·+·) (digits R 0++[8+exitCarry R 0])
    (0::(digits R.reverse 0).reverse)
  have hfactor : phase14Prefix (4::9::R)=11::14::F := by
    simp only [phase14Prefix,hhi,hrev,digits,exitCarry,F,
      List.cons_append,List.zipWith_cons_cons,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hcat : 11::14::F=11::14::(C++[16]) := by
    simpa only [List.cons_append] using hfactor.symm.trans hmap
  have hF : F=C++[16] := (List.cons.inj (List.cons.inj hcat).2).2
  have hFbound : bounded F := by
    intro x hx
    rw [hF] at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hC x hx
    · have hx16 : x=16 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
      subst x
      decide
  have hreverse : F.reverse =
      ShiftedZeroPrefix.word R.reverse (8+exitCarry R 0) :=
    reverse_shifted_tail R (8+exitCarry R 0)
  have hword : ∀ x ∈ ShiftedZeroPrefix.word R.reverse (8+exitCarry R 0), x≤18 := by
    intro x hx
    rw [← hreverse] at hx
    exact hFbound x (List.mem_reverse.mp hx)
  have hreset := ShiftedZeroPrefix.source_one_target_zero R.reverse
    (8+exitCarry R 0)
    (by intro x hx; exact hR x (List.mem_reverse.mp hx)) hr hword
  rw [← hreverse,hF,List.reverse_append] at hreset
  change exitCarry C.reverse 1=0 at hreset
  exact ⟨by simpa only [hF] using hreverse.symm,hreset⟩

#print axioms phase14_four_nine_tail_zero
end UniformCapLeftTailDynamics.PhaseFourteenHeadFourteenReset
