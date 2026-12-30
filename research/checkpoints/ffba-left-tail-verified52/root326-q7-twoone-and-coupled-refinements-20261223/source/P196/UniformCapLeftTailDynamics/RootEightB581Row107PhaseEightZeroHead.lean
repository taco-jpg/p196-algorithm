import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenB581Row107Residual

/-! The complete phase8 zero-output consequence of a genuine state2
with independent positive source/image reverse0 ports. The source retains
its literal [10] terminal suffix and the target retains its literal [16].
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFourteenB581Row107Residual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightZeroHead

theorem phase8_state_two_double_positive_head_zero
    (X H : List Nat)
    (hX : bounded X)
    (hImage : bounded (aligned X 0 0))
    (hState : Terminal16State (X++[10]) 2)
    (hSource : exitCarry X.reverse 0=1)
    (hImageReverse : exitCarry (aligned X 0 0).reverse 0=1)
    (hMap : paddedScan (aligned X 0 0) 1 0 0 8=H++[16]) :
    ∃ Y, H=0::Y := by
  cases X with
  | nil =>
    have hh : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hSource
    omega
  | cons x A =>
    have hA : bounded A := fun z hz => hX z (List.mem_cons_of_mem x hz)
    let s := exitCarry A.reverse 0
    have hs : s≤1 := exit_bound A.reverse 0 (by decide)
      (fun z hz => hA z (List.mem_reverse.mp hz))
    have hSourceCell : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    let g := x%10+(x+s)%10
    let G := aligned A (x/10) 0
    have hForm : aligned (x::A) 0 0=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hG : bounded G := fun z hz => hImage z
      (by rw [hForm]; exact List.mem_cons_of_mem g hz)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hImageCell : (g+u)/10=1 := by
      simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u] using hImageReverse
    have hx : x≤13 := by
      have hh := (terminal16_head_bounds ((x::A)++[10]) 2 hState).2
      simp only [List.cons_append,List.headD_cons,Nat.reduceAdd] at hh
      omega
    obtain ⟨hxNine,hsOne,hgNine,huOne⟩ :=
      row107_positive_head_scalar x s g u hx hs hu hSourceCell rfl hImageCell
    have huExact : exitCarry G.reverse 0=1 := huOne
    have hCut : 0::paddedScan G 1 0 0 8=H++[16] := by
      simpa only [hForm,padded_scan_cons,hgNine,huExact,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    cases H with
    | nil =>
      have hh : (0:Nat)=16 := (List.cons.inj hCut).1
      omega
    | cons y Y =>
      have hy : (0:Nat)=y := (List.cons.inj hCut).1
      exact ⟨Y,by rw [←hy]⟩

end B581Row107PhaseEightZeroHead
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightZeroHead.phase8_state_two_double_positive_head_zero
