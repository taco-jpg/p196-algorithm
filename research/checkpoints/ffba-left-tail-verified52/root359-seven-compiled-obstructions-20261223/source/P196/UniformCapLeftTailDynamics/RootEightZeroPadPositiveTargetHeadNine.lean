import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
/-! Actual zero-pad phase6 target head. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ZeroPadPositiveTargetHeadNine

theorem phase6_zero_pad_positive_target_head_nine
    (X G : List Nat)
    (hG : bounded G)
    (hGReverse : exitCarry G.reverse 0=1)
    (hMap : paddedScan (aligned X 1 1) 1 0 0 2=G) :
    G.headD 0=9 := by
  have hScanBound : ∀ M : List Nat, (paddedScan M 1 0 0 2).headD 0≤9 := by
    intro M
    cases M with
    | nil => decide
    | cons m N =>
      rw [padded_scan_cons]
      simp only [List.headD_cons,Nat.add_zero]
      have hMod : (m+1)%10<10 := Nat.mod_lt (m+1) (by decide)
      omega
  have hUpper : G.headD 0≤9 := by
    simpa only [hMap] using hScanBound (aligned X 1 1)
  cases G with
  | nil =>
    have hBad : (0 : Nat)=1 := by
      simpa only [List.reverse_nil,exitCarry] using hGReverse
    omega
  | cons g H =>
    have hH : bounded H := fun z hz => hG z (List.mem_cons_of_mem g hz)
    let s := exitCarry H.reverse 0
    have hs : s≤1 := exit_bound H.reverse 0 (by decide)
      (fun z hz => hH z (List.mem_reverse.mp hz))
    have hSource : (g+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hGReverse
    have hg : g≤9 := by simpa only [List.headD_cons] using hUpper
    have hNine : g=9 := by omega
    simpa only [List.headD_cons] using hNine

#print axioms phase6_zero_pad_positive_target_head_nine
end ZeroPadPositiveTargetHeadNine
end UniformCapLeftTailDynamics
