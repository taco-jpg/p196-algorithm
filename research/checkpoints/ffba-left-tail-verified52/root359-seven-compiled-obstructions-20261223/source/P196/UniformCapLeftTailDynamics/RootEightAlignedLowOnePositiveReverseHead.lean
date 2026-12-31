import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A low-inlet1 aligned word with positive source and image reverse0
ports has head at least14. The two reverse ports refer to the same
complete source and its actual aligned image.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace AlignedLowOnePositiveReverseHead

theorem aligned_low_one_double_positive_head_lower
    (X : List Nat)
    (hX : bounded X) (hImage : bounded (aligned X 1 0))
    (hSourceReverse : exitCarry X.reverse 0=1)
    (hImageReverse : exitCarry (aligned X 1 0).reverse 0=1) :
    14≤X.headD 0 := by
  cases X with
  | nil =>
    have hBad : (0:Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hSourceReverse
    omega
  | cons x D =>
    have hD : bounded D := fun z hz => hX z (List.mem_cons_of_mem x hz)
    let s := exitCarry D.reverse 0
    have hs : s≤1 := exit_bound D.reverse 0 (by decide)
      (fun z hz => hD z (List.mem_reverse.mp hz))
    have hSourceCell : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSourceReverse
    let g := (x+1)%10+(x+s)%10
    let G := aligned D ((x+1)/10) 0
    have hForm : aligned (x::D) 1 0=g::G := by
      simp only [aligned_cons,g,G,s]
    have hG : bounded G := fun z hz => hImage z
      (by rw [hForm]; exact List.mem_cons_of_mem g hz)
    let v := exitCarry G.reverse 0
    have hv : v≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hImageCell : (g+v)/10=1 := by
      simpa only [hForm,List.reverse_cons,exit_append,exitCarry,v] using hImageReverse
    have hg : g=(x+1)%10+(x+s)%10 := rfl
    have hx : 14≤x := by omega
    simpa only [List.headD_cons] using hx

end AlignedLowOnePositiveReverseHead
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.AlignedLowOnePositiveReverseHead.aligned_low_one_double_positive_head_lower
