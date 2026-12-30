import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroResidualSources
import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroTerminalTails

/-! The raw26 terminal4 head6 branch forces the next source12 and image9.
The excess12 marker remains literal and the complete next phase12 map
retains its own reflected carry and terminal2.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537SecondZeroSixNextTwelve

theorem terminal_two_positive_low_zero_target_nine_lower
    (X Y : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[10,13]) 2)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=Y)
    (hTargetLower : 9≤Y.headD 0) :
    ∃ A, X=12::A ∧ bounded A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
      exitCarry A.reverse 1=0 ∧ Y.headD 0=9 ∧
      Terminal16State (12::(A++[10,13])) 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0) 2=Y.tail := by
  cases X with
  | nil =>
    have h0 : Terminal16State (10::[13]) 2 := by
      simpa only [List.nil_append] using hTerminal
    have h1 := terminal16_normal_step [13] 2 10 h0 (by decide) (by decide)
    have h2 := terminal16_normal_step [] 8 13 h1 (by decide) (by decide)
    have hb := (terminal16_head_bounds [] 5 h2).2
    simp only [List.nil_append,List.headD_cons] at hb
    omega
  | cons x A =>
    have hA : bounded A := fun q hq => hX q (List.mem_cons_of_mem x hq)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun q hq => hA q (List.mem_reverse.mp hq))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hxUpper : x≤12 := by
      have hb := (terminal16_head_bounds ((x::A)++[10,13]) 2 hTerminal).2
      simpa only [List.cons_append,List.headD_cons] using hb
    let g := x%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hG : bounded G := fun q hq => hImage q
      (by rw [hAlign]; exact List.mem_cons_of_mem g hq)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hHead : (g+1)%10+(4+(g+u)/10)=Y.headD 0 := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,u] using he
    have hx12 : x=12 := by dsimp [g] at hHead; omega
    have hMarked : Terminal16State (12::(A++[10,13])) 2 := by
      simpa only [hx12,List.cons_append] using hTerminal
    have hsZero : s=0 := by
      by_cases hsZero : s=0
      · exact hsZero
      · have hsOne : s=1 := by omega
        have hU : bounded (A++[10,13]) := by
          intro q hq
          rcases List.mem_append.mp hq with hqA | hqP
          · exact hA q hqA
          · have hqCases : q=10 ∨ q=13 := by
              simpa only [List.mem_cons,List.mem_singleton] using hqP
            rcases hqCases with rfl | rfl <;> decide
        have hUR : exitCarry (A++[10,13]).reverse 1=1 := by
          simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.cons_append,List.nil_append,exit_append,exitCarry,
            Nat.reduceAdd,Nat.reduceDiv] using hsOne
        exact False.elim (terminal16_excess_reverse_impossible
          (A++[10,13]) 2 hMarked hU hUR)
    have hg4 : g=4 := by
      simp only [g,hx12,hsZero,Nat.reduceAdd,Nat.reduceMod]
    have hYHead : Y.headD 0=9 := by omega
    have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
      dsimp [G]
      rw [hx12]
      rfl
    have hPad : (4+u)%10=4+u := by omega
    have hCut : paddedScan G 0 0 (4+u) 2=Y.tail := by
      have he := congrArg List.tail hMap
      simpa only [hAlign,padded_scan_cons,List.tail_cons,hg4,Nat.reduceAdd,
        Nat.reduceDiv,hPad,u] using he
    refine ⟨A,by simp only [hx12],hA,?_,hsZero,hYHead,hMarked,?_⟩
    · simpa only [hGWord] using hG
    · simpa only [hGWord,u] using hCut

theorem b537_second_zero_six_next_twelve
    (R C T E : List Nat)
    (hHeads : B537ZeroResidualHeads R C T E)
    (hR : bounded R) (hC : bounded C)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 1 1))
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) 0 0 0 2=C++[4])
    (hTerminal : Terminal16State (R++[10,13]) 4)
    (hHead : R.headD 0=6) :
    ∃ A D, R=6::12::A ∧ C=4::9::D ∧
      bounded A ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
      exitCarry A.reverse 1=0 ∧ bounded D ∧ exitCarry D.reverse 0=1 ∧
      Terminal16State (12::(A++[10,13])) 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0) 2=D++[4] := by
  obtain ⟨r,W,hRWord⟩ := List.exists_cons_of_ne_nil hHeads.1
  obtain ⟨c,V,hCWord⟩ := List.exists_cons_of_ne_nil hHeads.2.1
  subst R
  subst C
  have hr6 : r=6 := by simpa only [List.headD_cons] using hHead
  subst r
  have hCases := hHeads.2.2.2.2
  simp only [List.headD_cons,List.tail_cons] at hCases
  have hFixed : c=4 ∧ exitCarry W.reverse 1=1 ∧ exitCarry V.reverse 0=1 := by
    rcases hCases with h6 | h7a | h7b | h8a | h8b <;> omega
  have hW : bounded W := fun q hq => hR q (List.mem_cons_of_mem 6 hq)
  have hV : bounded V := fun q hq => hC q (List.mem_cons_of_mem c hq)
  let G := N152CarrySeparation.NeutralRunInverse.aligned W 0 1
  have hAlign :
      N152CarrySeparation.NeutralRunInverse.aligned (6::W) 1 1=14::G := by
    simp only [aligned_cons,hFixed.2.1,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hG : bounded G := fun q hq => hImage q
    (by rw [hAlign]; exact List.mem_cons_of_mem 14 hq)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun q hq => hG q (List.mem_reverse.mp hq))
  have hPad : (14+u)%10=4+u := by omega
  have hCut : paddedScan G 1 0 (4+u) 2=V++[4] := by
    have he := congrArg List.tail hMap
    simpa only [hAlign,padded_scan_cons,List.cons_append,List.tail_cons,Nat.add_zero,
      Nat.reduceDiv,hPad,u] using he
  have hWTerminal : Terminal16State (W++[10,13]) 2 := by
    have hSix : Terminal16State (6::(W++[10,13])) 4 := by
      simpa only [List.cons_append] using hTerminal
    exact terminal16_normal_step (W++[10,13]) 4 6 hSix (by decide) (by decide)
  have hVne : V≠[] := by
    intro hn
    have hv := hFixed.2.2
    simp only [hn,List.reverse_nil,exitCarry] at hv
  obtain ⟨d,D,hVWord⟩ := List.exists_cons_of_ne_nil hVne
  have hD : bounded D := fun q hq => hV q
    (by rw [hVWord]; exact List.mem_cons_of_mem d hq)
  have hDBit : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun q hq => hD q (List.mem_reverse.mp hq))
  have hVPort : (d+exitCarry D.reverse 0)/10=1 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry] using hFixed.2.2
  have hTargetLower : 9≤(V++[4]).headD 0 := by
    have hd : 9≤d := by omega
    simpa only [hVWord,List.cons_append,List.headD_cons] using hd
  obtain ⟨A,hWShape,hA,hAImage,hAr,hVHead,hMarked,hMapA⟩ :=
    terminal_two_positive_low_zero_target_nine_lower W (V++[4])
      hW hG hFixed.2.1 hWTerminal hCut hTargetLower
  have hd9 : d=9 := by
    simpa only [hVWord,List.cons_append,List.headD_cons] using hVHead
  have hDr : exitCarry D.reverse 0=1 := by omega
  refine ⟨A,D,?_,?_,hA,hAImage,hAr,hD,hDr,hMarked,?_⟩
  · rw [hWShape]
  · rw [hFixed.1,hVWord,hd9]
  · simpa only [hVWord,List.cons_append,List.tail_cons] using hMapA

#print axioms terminal_two_positive_low_zero_target_nine_lower
#print axioms b537_second_zero_six_next_twelve
end B537SecondZeroSixNextTwelve
end UniformCapLeftTailDynamics
