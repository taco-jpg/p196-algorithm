import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge

/-! The complete phase2 state2/positive reverse0 residual.
The actual low1/high0 scan fixes the next target head and preserves
the complete remaining map. The literal excess12 excludes head7.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107PhaseEightCarryBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwoTerminalTwoPositiveHeadCut

theorem phase2_terminal_two_positive_head_cut
    (H D : List Nat)
    (hState : Terminal16State (H++[10]) 2)
    (hMap : AlignedPaddedState H (D++[16]) 1 0 0 1 8 1)
    (hExact : paddedScan (aligned H 1 0) 0 0
      (1+exitCarry (aligned H 1 0).reverse 0) 8=D++[16]) :
    ∃ x P y A s, H=x::P ∧ D=y::A ∧ x≤12 ∧ s≤1 ∧
      1≤y ∧ y≤6 ∧ 2*x+s=y+18 ∧
      AlignedPaddedState P (A++[16]) 1 0 0 (y-1) 8 s ∧
      paddedScan (aligned P 1 0) 0 0
        (y-1+exitCarry (aligned P 1 0).reverse 0) 8=A++[16] := by
  have hHne : H≠[] := by
    intro hn
    have hh : (0 : Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hMap.source_reverse
    omega
  have hDne : D≠[] := by
    intro hn
    have hh := congrArg List.length hExact
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.nil_append,List.length_cons,List.length_nil] at hh
    have hz : H.length=0 := by omega
    exact hHne (List.length_eq_zero.mp hz)
  obtain ⟨x,P,hHWord⟩ : ∃ x P, H=x::P := by
    cases H with
    | nil => exact False.elim (hHne rfl)
    | cons x P => exact ⟨x,P,rfl⟩
  obtain ⟨y,A,hDWord⟩ : ∃ y A, D=y::A := by
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons y A => exact ⟨y,A,rfl⟩
  have hx : x≤12 := by
    have hh := (terminal16_head_bounds (H++[10]) 2 hState).2
    simpa only [hHWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hP : bounded P := fun z hz => hMap.source_bounded z
    (by rw [hHWord]; exact List.mem_cons_of_mem x hz)
  let s := exitCarry P.reverse 0
  have hs : s≤1 := exit_bound P.reverse 0 (by decide)
    (fun z hz => hP z (List.mem_reverse.mp hz))
  have hSource : (x+s)/10=1 := by
    simpa only [hHWord,List.reverse_cons,exit_append,exitCarry,s]
      using hMap.source_reverse
  have hLow : (x+1)/10=1 := by omega
  let g := (x+1)%10+(x+s)%10
  let G := aligned P 1 0
  have hForm : aligned H 1 0=g::G := by
    simp only [hHWord,aligned_cons,hLow,g,G,s]
  have hG : bounded G := fun z hz => hMap.image_bounded z
    (by rw [hForm]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hImage : exitCarry (aligned H 1 0).reverse 0=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : g%10+(1+(g+u)/10)=y := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hExact
    rw [hImage,hForm,padded_scan_cons] at hh
    simpa only [Nat.add_zero,hDWord,List.cons_append,List.headD_cons] using hh
  have hValues : g≤6 ∧ y=g+1 ∧ 2*x+s=y+18 := by
    dsimp only [g] at *
    omega
  obtain ⟨hg,hY,hCell⟩ := hValues
  have hYPos : 1≤y := by omega
  have hYLe : y≤6 := by
    by_cases hSeven : y=7
    · have hX : x=12 := by omega
      have hS : s=1 := by omega
      have hMono := phase8_exit_mono P.reverse 0 1 (by decide)
      have hOneBit : exitCarry P.reverse 1≤1 :=
        exit_bound P.reverse 1 (by decide)
          (fun z hz => hP z (List.mem_reverse.mp hz))
      have hOne : exitCarry P.reverse 1=1 := by
        change exitCarry P.reverse 0=1 at hS
        omega
      have hBound : bounded (P++[10]) := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hP z hz
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          subst z
          decide
      have hReverse : exitCarry (P++[10]).reverse 1=1 := by
        rw [List.reverse_append,exit_append]
        change exitCarry P.reverse 1=1
        exact hOne
      have hLiteral : Terminal16State (12::(P++[10])) 2 := by
        simpa only [hHWord,hX,List.cons_append] using hState
      exact False.elim (terminal16_excess_reverse_impossible (P++[10]) 2
        hLiteral hBound hReverse)
    · omega
  have hForward : g/10=0 := by omega
  have hPad : (g+u)%10=y-1+u := by omega
  have hPExact : paddedScan (aligned P 1 0) 0 0
      (y-1+exitCarry (aligned P 1 0).reverse 0) 8=A++[16] := by
    have hh := congrArg List.tail hExact
    simpa only [hForm,padded_scan_cons,Nat.add_zero,hForward,hPad,
      hDWord,List.cons_append,List.tail_cons,G,u] using hh
  have hPMap : AlignedPaddedState P (A++[16]) 1 0 0 (y-1) 8 s :=
    { source_bounded := hP
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hs
      scan := ⟨0,y-1+exitCarry (aligned P 1 0).reverse 0,
        by decide,by omega,hPExact⟩ }
  exact ⟨x,P,y,A,s,hHWord,hDWord,hx,hs,hYPos,hYLe,hCell,hPMap,hPExact⟩

#print axioms phase2_terminal_two_positive_head_cut
end PhaseTwoTerminalTwoPositiveHeadCut
end UniformCapLeftTailDynamics
