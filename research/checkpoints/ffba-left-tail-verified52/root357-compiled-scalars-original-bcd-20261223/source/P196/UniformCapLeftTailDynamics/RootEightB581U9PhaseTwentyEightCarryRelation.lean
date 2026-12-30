import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseTwentyEightCarryScalar
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility
import P196.UniformCapLeftTailDynamics.RootEightZeroStatePositiveReverseScan

/-! Couple the SAME phase26 head to the complete phase28 remainder.
The source and target reverse ports are retained separately. The
deficit4 boundary uses the literal appended [16,16]; the head5 boundary
reuses the existing complete zero-terminal positive-reverse obstruction.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open BackwardResidualCarryCompatibility ZeroStatePositiveReverseScan
open B581U9PhaseTwentyEightCarryScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseTwentyEightCarryRelation

theorem phase28_terminal_five_phase26_carry_relation
    (W A T : List Nat) (q t r u x : Nat)
    (hq : q≤1) (ht : t≤1) (hr : r≤1) (hu : u≤1)
    (hX : x=(6+4*q+2*t+r+1)%10+(4+(6+4*q+2*t+r+u)/10))
    (hWord : W=x::A)
    (hState : Terminal16State (W++[16,16]) 5)
    (hT : bounded T)
    (hFrame : AlignedPaddedState W (T++[10]) 0 1 1
      (7+exitCarry W.reverse 1) 4 (exitCarry W.reverse 1))
    (hMap : paddedScan (aligned W 0 1) 1 1
      (6+exitCarry W.reverse 1+exitCarry (aligned W 0 1).reverse 1) 4=T++[10]) :
    (q=0 ∧ exitCarry T.reverse 1=exitCarry W.reverse 1) ∨
    (q=1 ∧ exitCarry T.reverse 1+exitCarry W.reverse 1=1) := by
  let s := exitCarry W.reverse 1
  let v := exitCarry T.reverse 1
  have hs : s≤1 := hFrame.source_reverse_bit
  have hv : v≤1 := exit_bound T.reverse 1 (by decide)
    (fun z hz => hT z (List.mem_reverse.mp hz))
  have hA : bounded A := fun z hz => hFrame.source_bounded z
    (by rw [hWord]; exact List.mem_cons_of_mem x hz)
  let a := exitCarry A.reverse 1
  have ha : a≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  let g := x%10+(x+a)%10
  let G := aligned A (x/10) 1
  have hForm : aligned W 0 1=g::G := by
    rw [hWord]
    simpa only [g,G,a,Nat.add_zero] using aligned_cons x A 0 1
  have hG : bounded G := fun z hz => hFrame.image_bounded z
    (by rw [hForm]; exact List.mem_cons_of_mem g hz)
  let b := exitCarry G.reverse 1
  have hb : b≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hS : (x+a)/10=s := by
    simp only [s,hWord,List.reverse_cons,exit_append,exitCarry,a]
  have hImageReverse : exitCarry (aligned W 0 1).reverse 1=(g+b)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,b]
  have hTne : T≠[] := by
    intro hn
    have hl := congrArg List.length hMap
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
    simp only [hWord,hn,List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨y,C,hTWord⟩ : ∃ y C, T=y::C := by
    cases T with
    | nil => exact False.elim (hTne rfl)
    | cons y C => exact ⟨y,C,rfl⟩
  have hC : bounded C := fun z hz => hT z
    (by rw [hTWord]; exact List.mem_cons_of_mem y hz)
  let c := exitCarry C.reverse 1
  have hc : c≤1 := exit_bound C.reverse 1 (by decide)
    (fun z hz => hC z (List.mem_reverse.mp hz))
  have hV : (y+c)/10=v := by
    simp only [v,hTWord,List.reverse_cons,exit_append,exitCarry,c]
  have hCut0 := hMap
  rw [hImageReverse,hForm,padded_scan_cons] at hCut0
  have hCut :
      ((g+1)%10+(6+s+(g+b)/10))::
        paddedScan G ((g+1)/10) 1 ((g+b)%10) 4=y::(C++[10]) := by
    simpa only [s,b,hTWord,List.cons_append] using hCut0
  have hY : y=(g+1)%10+(6+s+(g+b)/10) := (List.cons.inj hCut).1.symm
  have hTail : paddedScan G ((g+1)/10) 1 ((g+b)%10) 4=C++[10] :=
    (List.cons.inj hCut).2
  have hFour : x=4 → a=1 := by
    intro hx4
    by_cases ha1 : a=1
    · exact ha1
    · have ha0 : a=0 := by omega
      have hBorder : exitCarry (A++[16,16]).reverse 1=0 :=
        (terminal_sixteen_sixteen_reverse_one A).trans ha0
      have hDeficit : Terminal16State (4::(A++[16,16])) 5 := by
        simpa only [hWord,hx4,List.cons_append] using hState
      exact False.elim (terminal16_deficit_reverse_zero_impossible
        (A++[16,16]) 5 (by decide) hDeficit hBorder)
  have hFive : x=5 → a=1 → c=0 := by
    intro hx5 ha1
    have hFiveState : Terminal16State (5::(A++[16,16])) 5 := by
      simpa only [hWord,hx5,List.cons_append] using hState
    have hAState : Terminal16State (A++[16,16]) 0 :=
      terminal16_normal_step (A++[16,16]) 5 5 hFiveState (by decide) (by decide)
    have hAne : A≠[] := by
      intro hn
      have hh := (terminal16_head_bounds (A++[16,16]) 0 hAState).2
      simp only [hn,List.nil_append,List.cons_append,List.headD_cons,Nat.zero_add] at hh
      omega
    have hg11 : g=11 := by
      dsimp only [g]
      omega
    have hGWord : G=aligned A 0 1 := by
      dsimp only [G]
      simp only [hx5,Nat.reduceDiv]
    have hImageA : bounded (aligned A 0 1) :=
      Eq.mp (congrArg (fun L : List Nat => bounded L) hGWord) hG
    have hForward : (g+1)/10=1 := by omega
    have hPad : (g+b)%10=1+b := by omega
    have hTailZero : paddedScan (aligned A 0 1) 1 1
        (1+exitCarry (aligned A 0 1).reverse 1) 4=C++[10] := by
      have hh := hTail
      rw [hForward,hPad,hGWord] at hh
      simpa only [b,hGWord] using hh
    have hCne : C≠[] := by
      intro hn
      have hl := congrArg List.length hTailZero
      rw [padded_scan_length,
        PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
      simp only [hn,List.nil_append,List.length_cons,List.length_nil] at hl
      have hALength : A.length=0 := by omega
      exact hAne (List.length_eq_zero.mp hALength)
    by_cases hc0 : c=0
    · exact hc0
    · have hc1 : c=1 := by omega
      exact False.elim (terminal_zero_positive_reverse_padded_impossible
        A C [16,16] [10] 1 1 1 4 hA hC hImageA hAne hCne
        (by decide) (by decide) (by decide) hAState ha1 hc1 hTailZero)
  exact phase28_four_port_carry_scalar q t r u a b c x g y s v
    hq ht hr hu ha hb hc hs hv hX hS rfl hY hV hFour hFive

#print axioms phase28_terminal_five_phase26_carry_relation
end B581U9PhaseTwentyEightCarryRelation
end UniformCapLeftTailDynamics
