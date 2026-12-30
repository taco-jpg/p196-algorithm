import P196.UniformCapLeftTailDynamics.RootEightB537ThirteenFollowingPhaseTwo
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenDeficitStep

/-! The original P13/source4 phase2 residual has only three
complete next-cell continuations. The source10 arm retains its
literal excess marker. A target0 deficit is transported by the
existing deficit supplier and keeps its independently positive
reverse1 port. No target or terminal suffix is discarded.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107PhaseEightCarryBridge TerminalSixteenDeficitStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirteenFourFollowing

def ThirteenFourFollowingCases (P H : List Nat) : Prop :=
  exitCarry H.reverse 1=0 ∧
  ∃ A J, bounded A ∧ bounded J ∧
    ((P=9::A ∧ H=0::J ∧ exitCarry A.reverse 0=1 ∧
      Terminal16State (A++[10]) 9 ∧ Terminal16State J 10 ∧
      exitCarry J.reverse 1=1 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0=0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 0)
        1 0 9 8=J++[16]) ∨
     (P=9::A ∧ H=1::J ∧ exitCarry A.reverse 0=1 ∧
      Terminal16State (A++[10]) 9 ∧ Terminal16State J 0 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0=1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 0)
        1 0 0 8=J++[16]) ∨
     (P=10::A ∧ H=1::J ∧ exitCarry A.reverse 0=0 ∧
      Terminal16State (10::(A++[10])) 0 ∧ Terminal16State J 0 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0)
        0 0
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0)
        8=J++[16]))

theorem thirteen_four_following_cases
    (P H : List Nat)
    (hP : bounded P)
    (hPImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 0 0))
    (hPr : exitCarry P.reverse 0=1)
    (hPTerminal : Terminal16State (P++[10]) 0)
    (hH : bounded H) (hHTerminal : Terminal16State H 1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 0 0)
      1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 0 0).reverse 0)
      8=H++[16]) :
    ThirteenFourFollowingCases P H := by
  have hPne : P≠[] := by
    intro hn
    have hh := hPr
    simp only [hn,List.reverse_nil,exitCarry] at hh
  have hHne : H≠[] := by
    intro hn
    have hl := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hl
    simp only [hn,List.length_append,List.length_cons,List.length_nil] at hl
    have hZero : P.length=0 := by omega
    exact hPne (List.length_eq_zero.mp hZero)
  obtain ⟨x,A,hPWord⟩ : ∃ x A, P=x::A := by
    cases P with
    | nil => exact False.elim (hPne rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  obtain ⟨y,J,hHWord⟩ : ∃ y J, H=y::J := by
    cases H with
    | nil => exact False.elim (hHne rfl)
    | cons y J => exact ⟨y,J,rfl⟩
  have hA : bounded A := fun z hz => hP z
    (by rw [hPWord]; exact List.mem_cons_of_mem x hz)
  have hJ : bounded J := fun z hz => hH z
    (by rw [hHWord]; exact List.mem_cons_of_mem y hz)
  let s := exitCarry A.reverse 0
  have hs : s≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  have hSource : (x+s)/10=1 := by
    simpa only [hPWord,List.reverse_cons,exit_append,exitCarry,s] using hPr
  have hXUpper : x≤10 := by
    have hh := (terminal16_head_bounds (P++[10]) 0 hPTerminal).2
    simpa only [hPWord,List.cons_append,List.headD_cons,Nat.zero_add] using hh
  have hXCases : x=9 ∨ x=10 := by omega
  have hLiteral : Terminal16State (x::(A++[10])) 0 := by
    simpa only [hPWord,List.cons_append] using hPTerminal
  have hTargetLiteral : Terminal16State (y::J) 1 := by
    simpa only [hHWord] using hHTerminal
  let g := x%10+(x+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 0
  have hAlign : N152CarrySeparation.NeutralRunInverse.aligned P 0 0=g::G := by
    simp only [hPWord,aligned_cons,Nat.add_zero,g,G,s]
  have hG : bounded G := fun z hz => hPImage z
    (by rw [hAlign]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hHead : (g+1)%10+(g+u)/10=y := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hAlign,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,
      hHWord,List.cons_append,List.headD_cons,u] using hh
  have hTail : paddedScan G ((g+1)/10) 0 ((g+u)%10) 8=J++[16] := by
    have hh := congrArg List.tail hMap
    rw [hAlign,padded_scan_cons] at hh
    simpa only [hHWord,List.cons_append,List.tail_cons,u] using hh
  have hJBit : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun z hz => hJ z (List.mem_reverse.mp hz))
  rcases hXCases with hxNine | hxTen
  · have hsOne : s=1 := by omega
    have hgNine : g=9 := by
      simp only [g,hxNine,hsOne,Nat.reduceAdd,Nat.reduceMod]
    have hyValue : y=u := by omega
    have hHr : exitCarry H.reverse 1=0 := by
      have hh : (y+exitCarry J.reverse 1)/10=0 := by omega
      simpa only [hHWord,List.reverse_cons,exit_append,exitCarry] using hh
    have hATerminal : Terminal16State (A++[10]) 9 := by
      have hh := terminal16_normal_step (A++[10]) 0 9
        (by simpa only [hxNine] using hLiteral) (by decide) (by decide)
      simpa only [Nat.sub_zero] using hh
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) := by
      simpa only [G,hxNine,Nat.reduceDiv] using hG
    have huCases : u=0 ∨ u=1 := by omega
    rcases huCases with huZero | huOne
    · have hyZero : y=0 := by omega
      have hJDeficit : Terminal16State (0::J) 1 := by
        simpa only [hyZero] using hTargetLiteral
      have hJTerminal : Terminal16State J 10 :=
        terminal16_deficit_step J 1 (by decide) hJDeficit
      have hJPositive : exitCarry J.reverse 1=1 := by
        by_cases hz : exitCarry J.reverse 1=0
        · exact False.elim (terminal16_deficit_reverse_zero_impossible
            J 1 (by decide) hJDeficit hz)
        · omega
      have hImageZero : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0=0 := by
        simpa only [u,G,hxNine,Nat.reduceDiv] using huZero
      have hNext : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) 1 0 9 8=J++[16] := by
        simpa only [hgNine,huZero,G,hxNine,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using hTail
      exact ⟨hHr,A,J,hA,hJ,Or.inl
        ⟨by rw [hPWord,hxNine],by rw [hHWord,hyZero],hsOne,
          hATerminal,hJTerminal,hJPositive,hAImage,hImageZero,hNext⟩⟩
    · have hyOne : y=1 := by omega
      have hJTerminal : Terminal16State J 0 := by
        exact terminal16_normal_step J 1 1
          (by simpa only [hyOne] using hTargetLiteral) (by decide) (by decide)
      have hImageOne : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0=1 := by
        simpa only [u,G,hxNine,Nat.reduceDiv] using huOne
      have hNext : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) 1 0 0 8=J++[16] := by
        simpa only [hgNine,huOne,G,hxNine,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using hTail
      exact ⟨hHr,A,J,hA,hJ,Or.inr (Or.inl
        ⟨by rw [hPWord,hxNine],by rw [hHWord,hyOne],hsOne,
          hATerminal,hJTerminal,hAImage,hImageOne,hNext⟩)⟩
  · have hsZero : s=0 := by
      by_cases hz : s=0
      · exact hz
      · have hsOne : s=1 := by omega
        have hAOneBound : exitCarry A.reverse 1≤1 :=
          exit_bound A.reverse 1 (by decide)
            (fun z hz => hA z (List.mem_reverse.mp hz))
        have hMon := phase8_exit_mono A.reverse 0 1 (by decide)
        have hAOne : exitCarry A.reverse 1=1 := by
          have hAZeroOne : exitCarry A.reverse 0=1 := hsOne
          omega
        have hFullBound : bounded (A++[10]) := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hA z hz
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
            subst z
            decide
        have hFullReverse : exitCarry (A++[10]).reverse 1=1 := by
          simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.nil_append,List.cons_append,exit_append,exitCarry,hAOne,
            Nat.reduceAdd,Nat.reduceDiv]
        have hExcess : Terminal16State (10::(A++[10])) 0 := by
          simpa only [hxTen] using hLiteral
        exact False.elim (terminal16_excess_reverse_impossible
          (A++[10]) 0 hExcess hFullBound hFullReverse)
    have hgZero : g=0 := by
      simp only [g,hxTen,hsZero,Nat.reduceAdd,Nat.reduceMod]
    have hUDiv : u/10=0 := by omega
    have hUMod : u%10=u := by omega
    have hyOne : y=1 := by omega
    have hHr : exitCarry H.reverse 1=0 := by
      have hh : (y+exitCarry J.reverse 1)/10=0 := by omega
      simpa only [hHWord,List.reverse_cons,exit_append,exitCarry] using hh
    have hJTerminal : Terminal16State J 0 := by
      exact terminal16_normal_step J 1 1
        (by simpa only [hyOne] using hTargetLiteral) (by decide) (by decide)
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) := by
      simpa only [G,hxTen,Nat.reduceDiv] using hG
    have hNext : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0)
        8=J++[16] := by
      simpa only [hgZero,Nat.zero_add,hUMod,G,hxTen,Nat.reduceAdd,
        Nat.reduceDiv,u] using hTail
    exact ⟨hHr,A,J,hA,hJ,Or.inr (Or.inr
      ⟨by rw [hPWord,hxTen],by rw [hHWord,hyOne],hsZero,
        by simpa only [hxTen] using hLiteral,
        hJTerminal,hAImage,hNext⟩)⟩

#print axioms thirteen_four_following_cases
end B537ThirteenFourFollowing
end UniformCapLeftTailDynamics
