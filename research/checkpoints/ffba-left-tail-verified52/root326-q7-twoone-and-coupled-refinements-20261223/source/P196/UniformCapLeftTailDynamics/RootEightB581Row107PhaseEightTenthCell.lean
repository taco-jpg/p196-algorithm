import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightZeroHead

/-! Exact zero-difference cells needed after the fixed phase8 prefix.
Outer inlets belong to the complete scan equations; a natural balance
alone does not supply them.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107PhaseEightZeroHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightTenthCell

theorem phase8_low_one_zero_inlet_one_impossible
    (X H : List Nat)
    (hX : bounded X)
    (hImage : bounded (aligned X 1 0))
    (hSource : exitCarry X.reverse 0=0)
    (hMap : paddedScan (aligned X 1 0) 0 0
      (1+exitCarry (aligned X 1 0).reverse 0) 8=1::(H++[16])) :
    False := by
  cases X with
  | nil =>
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  | cons x A =>
    have hA : bounded A := fun z hz => hX z (List.mem_cons_of_mem x hz)
    let s := exitCarry A.reverse 0
    have hs : s≤1 := exit_bound A.reverse 0 (by decide)
      (fun z hz => hA z (List.mem_reverse.mp hz))
    have hSourceCell : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    let g := (x+1)%10+(x+s)%10
    let G := aligned A ((x+1)/10) 0
    have hForm : aligned (x::A) 1 0=g::G := by
      simp only [aligned_cons,g,G,s]
    have hG : bounded G := fun z hz => hImage z
      (by rw [hForm]; exact List.mem_cons_of_mem g hz)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hHead : g%10+(1+(g+u)/10)=1 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hMap
      simpa only [hForm,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,Nat.add_zero,u] using hh
    have hgZero : g=0 := by omega
    have hgDef : g=(x+1)%10+(x+s)%10 := rfl
    omega

theorem phase8_state_two_tenth_one_forces_zero
    (X H : List Nat)
    (hX : bounded X)
    (hImage : bounded (aligned X 0 0))
    (hState : Terminal16State (X++[10]) 2)
    (hSource : exitCarry X.reverse 0=0)
    (hMap : paddedScan (aligned X 0 0) 1 0
      (exitCarry (aligned X 0 0).reverse 0) 8=1::(H++[16])) :
    ∃ Y, H=0::Y := by
  cases X with
  | nil =>
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  | cons x A =>
    have hA : bounded A := fun z hz => hX z (List.mem_cons_of_mem x hz)
    let s := exitCarry A.reverse 0
    have hs : s≤1 := exit_bound A.reverse 0 (by decide)
      (fun z hz => hA z (List.mem_reverse.mp hz))
    have hSourceCell : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    let g := x%10+(x+s)%10
    let G := aligned A (x/10) 0
    have hForm : aligned (x::A) 0 0=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hgBound : g≤18 := hImage g
      (by rw [hForm]; exact List.mem_cons_self)
    have hG : bounded G := fun z hz => hImage z
      (by rw [hForm]; exact List.mem_cons_of_mem g hz)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hHead : (g+1)%10+(g+u)/10=1 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hMap
      simpa only [hForm,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,u] using hh
    have hxLow : 2≤x+1 := by
      have hh := (terminal16_head_bounds ((x::A)++[10]) 2 hState).1
      simpa only [List.cons_append,List.headD_cons] using hh
    have hgDef : g=2*x+s := by
      dsimp only [g]
      omega
    have hgNine : g=9 := by omega
    have hxFour : x=4 := by omega
    have hsOne : s=1 := by omega
    have huOne : u=1 := by omega
    have hAState : Terminal16State (A++[10]) 2 :=
      terminal16_normal_step (A++[10]) 2 4
        (by simpa only [hxFour,List.cons_append] using hState)
        (by decide) (by decide)
    have hGWord : G=aligned A 0 0 := by
      simp only [G,hxFour,Nat.reduceDiv]
    have hAImage : bounded (aligned A 0 0) := by
      simpa only [hGWord] using hG
    have hAReverse : exitCarry A.reverse 0=1 := hsOne
    have hAImageReverse : exitCarry (aligned A 0 0).reverse 0=1 := by
      simpa only [u,hGWord] using huOne
    have huExact : exitCarry G.reverse 0=1 := huOne
    have hNext : paddedScan (aligned A 0 0) 1 0 0 8=H++[16] := by
      have hh := congrArg List.tail hMap
      simpa only [hForm,padded_scan_cons,List.tail_cons,hgNine,huExact,hGWord,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    exact phase8_state_two_double_positive_head_zero A H hA hAImage hAState
      hAReverse hAImageReverse hNext

end B581Row107PhaseEightTenthCell
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightTenthCell.phase8_low_one_zero_inlet_one_impossible
#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightTenthCell.phase8_state_two_tenth_one_forces_zero
