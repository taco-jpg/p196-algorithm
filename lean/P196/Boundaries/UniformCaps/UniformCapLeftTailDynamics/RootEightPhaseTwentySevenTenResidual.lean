import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightZeroScanReverseObstruction

/-! The complete phase20 output7,10 leaves the SAME terminal16 residual
at defect3. Existing accepted normal-step and scan-head suppliers are
reused. The lower bound includes the empty V border through V++[16].
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseThirtyNinePrefixFilters
open PhaseThirtyEightZeroScanReverseObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentySevenTenResidual

theorem phase20_seven_ten_complete_cut
    (W V : List Nat) (hW : bounded W)
    (h20 : phase20Prefix W=(7::10::V)++[16]) :
    phase20Prefix W=(7::10::V)++[16] ∧
      ∃ B i p, bounded B ∧ i≤1 ∧
        p+i=3+exitCarry B.reverse 0 ∧
        V++[16]=phase38Scan B i p := by
  have hm : phase38Scan W 0 (exitCarry W.reverse 0)=7::10::(V++[16]) := by
    simpa only [phase20Prefix,phase38Scan,Nat.zero_add,List.cons_append] using h20
  have hstate : exitCarry W.reverse 0+0=0+exitCarry W.reverse 0 := by omega
  obtain ⟨a,A,hWshape,hA,hi1,hcut1,hstate1⟩ :=
    o17_scan_normal_step W (10::(V++[16])) 0 (exitCarry W.reverse 0) 0 7
      hW (by decide) (by intro hz; cases hz) hstate (by decide) (by decide) hm
  let i1 := a/10
  let p1 := (a+exitCarry A.reverse 0)%10
  have hs1 : p1+i1=7+exitCarry A.reverse 0 := by
    simpa only [Nat.add_zero,Nat.sub_zero] using hstate1
  have hc1 : phase38Scan A i1 p1=10::(V++[16]) := by
    simpa only [Nat.add_zero] using hcut1.symm
  have htailne : V++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨b,B,hAshape,hB,hi2,hcut2,hstate2⟩ :=
    o17_scan_normal_step A (V++[16]) i1 p1 7 10 hA hi1
      htailne hs1 (by decide) (by decide) hc1
  let i2 := (b+i1)/10
  let p2 := (b+exitCarry B.reverse 0)%10
  have hs2 : p2+i2=3+exitCarry B.reverse 0 := hstate2
  exact ⟨h20,B,i2,p2,hB,hi2,hs2,hcut2⟩

theorem phase20_seven_ten_third_lower
    (W V : List Nat) (hW : bounded W)
    (h20 : phase20Prefix W=(7::10::V)++[16]) :
    2≤(V++[16]).headD 0 := by
  obtain ⟨B,i,p,_,hi,hs,hm⟩ := (phase20_seven_ten_complete_cut W V hW h20).2
  have hp : 2≤p := by omega
  have hLower := o17_scan_head_lower B i p
  have hResult : 2≤(phase38Scan B i p).headD 0 := Nat.le_trans hp hLower
  simpa only [←hm] using hResult

#print axioms phase20_seven_ten_complete_cut
#print axioms phase20_seven_ten_third_lower
end PhaseTwentySevenTenResidual
end UniformCapLeftTailDynamics
