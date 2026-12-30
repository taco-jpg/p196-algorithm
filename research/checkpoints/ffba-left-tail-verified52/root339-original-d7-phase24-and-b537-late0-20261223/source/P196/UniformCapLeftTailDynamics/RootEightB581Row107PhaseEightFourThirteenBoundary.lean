import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFirstSix

/-! Exact phase8 boundary cells for Q9 ending [4,13].
The outer inlet is retained at the excess-ten output. The remaining
source tail has low inlet1, source reverse0=0, and image reverse0=1.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightFourThirteenBoundary

structure PhaseEightFourThirteenResidual (Z H : List Nat) : Prop where
  source_bounded : bounded Z
  image_bounded : bounded (aligned Z 1 0)
  terminal_two : Terminal16State (Z++[10]) 2
  source_reverse_zero : exitCarry Z.reverse 0=0
  image_reverse_one : exitCarry (aligned Z 1 0).reverse 0=1
  complete_scan : paddedScan (aligned Z 1 0) 0 0 0 8=H++[16]

theorem phase8_one_base_two_thirteen_impossible
    (G H : List Nat) (hG : bounded G)
    (hMap : paddedScan G 1 0 (2+exitCarry G.reverse 0) 8=13::(H++[16])) :
    False := by
  have hr : exitCarry G.reverse 0≤1 :=
    exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
  cases G with
  | nil =>
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  | cons g A =>
    have hm : (g+1)%10<10 := Nat.mod_lt _ (by decide)
    have hHead : (g+1)%10+(2+exitCarry (g::A).reverse 0)=13 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hMap
      simpa only [padded_scan_cons,List.headD_cons] using hh
    omega

theorem phase8_low_one_state_seven_thirteen_cut
    (X H : List Nat)
    (hX : bounded X)
    (hImage : bounded (aligned X 1 0))
    (hState : Terminal16State (X++[10]) 7)
    (hSource : exitCarry X.reverse 0=0)
    (hMap : paddedScan (aligned X 1 0) 0 0
      (3+exitCarry (aligned X 1 0).reverse 0) 8=13::(H++[16])) :
    ∃ Z, X=9::Z ∧ PhaseEightFourThirteenResidual Z H := by
  cases X with
  | nil =>
    have hh := congrArg List.length hMap
    simp only [padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  | cons x Z =>
    have hZ : bounded Z := fun z hz => hX z (List.mem_cons_of_mem x hz)
    let s := exitCarry Z.reverse 0
    have hs : s≤1 := exit_bound Z.reverse 0 (by decide)
      (fun z hz => hZ z (List.mem_reverse.mp hz))
    have hSourceCell : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    let g := (x+1)%10+(x+s)%10
    let G := aligned Z ((x+1)/10) 0
    have hForm : aligned (x::Z) 1 0=g::G := by
      simp only [aligned_cons,g,G,s]
    have hgBound : g≤18 := hImage g
      (by rw [hForm]; exact List.mem_cons_self)
    have hG : bounded G := fun z hz => hImage z
      (by rw [hForm]; exact List.mem_cons_of_mem g hz)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hHead : g%10+(3+(g+u)/10)=13 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hMap
      simpa only [hForm,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,Nat.add_zero,u] using hh
    have hgNine : g=9 := by omega
    have huOne : u=1 := by omega
    have hxLow : 7≤x+1 := by
      have hh := (terminal16_head_bounds ((x::Z)++[10]) 7 hState).1
      simpa only [List.cons_append,List.headD_cons] using hh
    have hgDef : g=(x+1)%10+(x+s)%10 := rfl
    have hxNine : x=9 := by omega
    have hsZero : s=0 := by omega
    have hZState : Terminal16State (Z++[10]) 2 :=
      terminal16_normal_step (Z++[10]) 7 9
        (by simpa only [hxNine,List.cons_append] using hState)
        (by decide) (by decide)
    have hGWord : G=aligned Z 1 0 := by
      simp only [G,hxNine,Nat.reduceAdd,Nat.reduceDiv]
    have hZImage : bounded (aligned Z 1 0) := by
      simpa only [hGWord] using hG
    have hZImageReverse : exitCarry (aligned Z 1 0).reverse 0=1 := by
      simpa only [u,hGWord] using huOne
    have huExact : exitCarry G.reverse 0=1 := huOne
    have hNext : paddedScan (aligned Z 1 0) 0 0 0 8=H++[16] := by
      have hh := congrArg List.tail hMap
      simpa only [hForm,padded_scan_cons,List.tail_cons,hgNine,huExact,hGWord,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    refine ⟨Z,by rw [hxNine],?_⟩
    exact
      { source_bounded := hZ
        image_bounded := hZImage
        terminal_two := hZState
        source_reverse_zero := hsZero
        image_reverse_one := hZImageReverse
        complete_scan := hNext }

end B581Row107PhaseEightFourThirteenBoundary
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightFourThirteenBoundary.phase8_one_base_two_thirteen_impossible
#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightFourThirteenBoundary.phase8_low_one_state_seven_thirteen_cut
