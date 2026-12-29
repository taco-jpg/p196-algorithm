import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Symbolic elimination of the SAME exceptional six-cell phase18/20 row.
The exact phase20 residual forces a reverse port that contradicts the
retained phase18 terminal16 state. No word census or scalar table is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseEighteenTwentyThirteenOneThreeSixExclusion

private theorem thirteen_tail_scalar
    (r : Nat) (hr : r≤1) :
    (13+r)/10=1 ∧ 4+(13+r)%10=7+r := by
  omega

private theorem seven_tail_scalar
    (r q : Nat) (hr : r≤1) (hq : q≤1) :
    (7+r)/10=0 ∧ (7+r)%10+3=10+r ∧
      (7+r+q)/10=0 ∧ (7+r+q)%10=7+r+q := by
  omega

private theorem ten_add_eleven
    (r : Nat) (h : 10+r=11) : r=1 := by
  omega

private theorem six_tail_bounded
    (a b c d e f : Nat) (T : List Nat)
    (h : bounded (a::b::c::d::e::f::T)) : bounded T := by
  intro x hx
  exact h x (List.mem_cons_of_mem a (List.mem_cons_of_mem b
    (List.mem_cons_of_mem c (List.mem_cons_of_mem d
      (List.mem_cons_of_mem e (List.mem_cons_of_mem f hx))))))

private theorem exceptional_aligned_prefix
    (T : List Nat) (hT : bounded T) :
    N152CarrySeparation.NeutralRunInverse.aligned (13::1::3::9::11::13::T) 1 0=
      7::3::7::9::3::(7+exitCarry T.reverse 0)::
        N152CarrySeparation.NeutralRunInverse.aligned T 1 0 := by
  have hr : exitCarry T.reverse 0≤1 := exit_bound T.reverse 0 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  obtain ⟨hdiv,hhead⟩ := thirteen_tail_scalar (exitCarry T.reverse 0) hr
  simp only [N152CarrySeparation.NeutralRunInverse.aligned_cons,
    List.reverse_cons,exit_append,exitCarry,hdiv,hhead,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

private theorem exceptional_padded_prefix
    (N : List Nat) (r : Nat) (hN : bounded N) (hr : r≤1) :
    paddedScan (7::3::7::9::3::(7+r)::N) 0 0
      (exitCarry (7::3::7::9::3::(7+r)::N).reverse 0) 8=
      7::10::10::16::12::(10+r)::
        paddedScan N 0 0 (7+r+exitCarry N.reverse 0) 8 := by
  have hq : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  obtain ⟨hdiv,hhead,hreverse,hmod⟩ :=
    seven_tail_scalar r (exitCarry N.reverse 0) hr hq
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hdiv,hhead,hreverse,hmod,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]

theorem phase20_exceptional_six_residual
    (S A T U : List Nat)
    (hS : bounded S)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hSword : S=13::1::3::9::11::13::T)
    (hAword : A=7::10::10::16::12::11::U)
    (h20 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        A++[16]) :
    bounded T ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) ∧
      exitCarry T.reverse 0=1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 0 0
        (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=
        U++[16] := by
  have hT : bounded T := six_tail_bounded 13 1 3 9 11 13 T
    (by simpa only [hSword] using hS)
  let r := exitCarry T.reverse 0
  let N := N152CarrySeparation.NeutralRunInverse.aligned T 1 0
  have hr : r≤1 := exit_bound T.reverse 0 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hWord :
      N152CarrySeparation.NeutralRunInverse.aligned S 1 0=
        7::3::7::9::3::(7+r)::N := by
    simpa only [hSword,r,N] using exceptional_aligned_prefix T hT
  have hN : bounded N := six_tail_bounded 7 3 7 9 3 (7+r) N
    (by simpa only [hWord] using hImage)
  have hFactor := exceptional_padded_prefix N r hN hr
  have hEq :
      7::10::10::16::12::(10+r)::paddedScan N 0 0
        (7+r+exitCarry N.reverse 0) 8=
      7::10::10::16::12::11::(U++[16]) := by
    have hm := h20
    rw [hWord] at hm
    simpa only [Nat.zero_add,hFactor,hAword,List.cons_append] using hm
  have h1 := (List.cons.inj hEq).2
  have h2 := (List.cons.inj h1).2
  have h3 := (List.cons.inj h2).2
  have h4 := (List.cons.inj h3).2
  have h5 := (List.cons.inj h4).2
  have hr1 : r=1 := ten_add_eleven r (List.cons.inj h5).1
  have hCut : paddedScan N 0 0 (8+exitCarry N.reverse 0) 8=U++[16] := by
    simpa only [hr1,Nat.reduceAdd] using (List.cons.inj h5).2
  exact ⟨hT,hN,hr1,hCut⟩

theorem terminal16_exceptional_six_reverse_impossible
    (T : List Nat) (hT : bounded T) (hTr : exitCarry T.reverse 0=1)
    (hstate : Terminal16State ((13::1::3::9::11::13::T)++[4,10]) 3) :
    False := by
  have h2 : Terminal16State ((3::9::11::13::T)++[4,10]) 2 :=
    terminal16_excess_low_step ((3::9::11::13::T)++[4,10]) 3 1
      (by decide) (by decide)
      (by simpa only [List.cons_append] using hstate)
  have h1 : Terminal16State ((9::11::13::T)++[4,10]) 1 :=
    terminal16_normal_step ((9::11::13::T)++[4,10]) 2 3
      (by simpa only [List.cons_append] using h2) (by decide) (by decide)
  have h8 : Terminal16State ((11::13::T)++[4,10]) 8 :=
    terminal16_normal_step ((11::13::T)++[4,10]) 1 9
      (by simpa only [List.cons_append] using h1) (by decide) (by decide)
  have h3 : Terminal16State (13::(T++[4,10])) 3 :=
    terminal16_normal_step (13::(T++[4,10])) 8 11
      (by simpa only [List.cons_append] using h8) (by decide) (by decide)
  have hPad : bounded (T++[4,10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hT x hx
    · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> decide
  have hReverse : exitCarry (T++[4,10]).reverse 1=1 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,exit_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTr
  exact terminal16_excess_reverse_impossible (T++[4,10]) 3 h3 hPad hReverse

theorem phase18_phase20_exceptional_six_impossible
    (E S A T U : List Nat)
    (hEImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hS : bounded S)
    (hSImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hSword : S=13::1::3::9::11::13::T)
    (hAword : A=7::10::10::16::12::11::U)
    (h18 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        S++[4])
    (h20 :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        A++[16]) : False := by
  obtain ⟨hT,_,hTr,_⟩ :=
    phase20_exceptional_six_residual S A T U hS hSImage hSword hAword h20
  have hTerminal : Terminal16State ((S++[4])++[10]) 3 :=
    padded_terminal16_state
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) (S++[4]) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0)
      2 3 hEImage (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) h18.symm
  have hTerminalS : Terminal16State (S++[4,10]) 3 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hTerminal
  exact terminal16_exceptional_six_reverse_impossible T hT hTr
    (by simpa only [hSword] using hTerminalS)

#print axioms thirteen_tail_scalar
#print axioms seven_tail_scalar
#print axioms ten_add_eleven
#print axioms six_tail_bounded
#print axioms exceptional_aligned_prefix
#print axioms exceptional_padded_prefix
#print axioms phase20_exceptional_six_residual
#print axioms terminal16_exceptional_six_reverse_impossible
#print axioms phase18_phase20_exceptional_six_impossible
end PhaseEighteenTwentyThirteenOneThreeSixExclusion
end UniformCapLeftTailDynamics
