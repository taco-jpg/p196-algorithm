import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenResidual
import Lean.PrivateName

/-! Two further normal cells after the complete phase20 output7,10.
The accepted normal-step and head-bound suppliers are reused with their
exact interfaces. Every cut keeps U++[16], including the nil U border.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseThirtyNinePrefixFilters
open PhaseThirtyEightZeroScanReverseObstruction PhaseTwentySevenTenResidual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentySevenTenTwoCellBounds

macro "seven_ten_scan_head_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_head_upper))

theorem phase20_seven_ten_two_complete_cut
    (W U : List Nat) (v t : Nat) (hW : bounded W)
    (hvLo : 3≤v) (hvHi : v≤3+9)
    (htLo : v-3≤t) (htHi : t≤(v-3)+9)
    (h20 : phase20Prefix W=(7::10::v::t::U)++[16]) :
    phase20Prefix W=(7::10::v::t::U)++[16] ∧
      ∃ F i p, bounded F ∧ i≤1 ∧
        p+i=(t-(v-3))+exitCarry F.reverse 0 ∧
        U++[16]=phase38Scan F i p := by
  obtain ⟨B,i,p,hB,hi,hs,hm⟩ :=
    (phase20_seven_ten_complete_cut W (v::t::U) hW h20).2
  have hmap : phase38Scan B i p=v::t::(U++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨a,A,hBshape,hA,hi1,hcut1,hs1⟩ :=
    o17_scan_normal_step B (t::(U++[16])) i p 3 v hB hi
      (by intro hz; cases hz) hs hvLo hvHi hmap
  let i1 := (a+i)/10
  let p1 := (a+exitCarry A.reverse 0)%10
  have hstate1 : p1+i1=(v-3)+exitCarry A.reverse 0 := hs1
  have htailne : U++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨b,F,hAshape,hF,hi2,hcut2,hs2⟩ :=
    o17_scan_normal_step A (U++[16]) i1 p1 (v-3) t hA hi1
      htailne hstate1 htLo htHi hcut1.symm
  exact ⟨h20,F,(b+i1)/10,(b+exitCarry F.reverse 0)%10,hF,hi2,hs2,hcut2⟩

theorem phase20_seven_ten_two_head_bounds
    (W U : List Nat) (v t : Nat) (hW : bounded W)
    (hvLo : 3≤v) (hvHi : v≤3+9)
    (htLo : v-3≤t) (htHi : t≤(v-3)+9)
    (h20 : phase20Prefix W=(7::10::v::t::U)++[16]) :
    phase20Prefix W=(7::10::v::t::U)++[16] ∧
      t-(v-3)≤(U++[16]).headD 0+1 ∧
      (U++[16]).headD 0≤(t-(v-3))+10 := by
  obtain ⟨_,F,i,p,hF,hi,hs,hm⟩ :=
    phase20_seven_ten_two_complete_cut W U v t hW hvLo hvHi htLo htHi h20
  have hlo := o17_scan_head_lower F i p
  have hhi := seven_ten_scan_head_upper F i p (t-(v-3)) hF hs
  have hlower : t-(v-3)≤(phase38Scan F i p).headD 0+1 := by omega
  exact ⟨h20,by simpa only [←hm] using hlower,by simpa only [←hm] using hhi⟩

#print axioms phase20_seven_ten_two_complete_cut
#print axioms phase20_seven_ten_two_head_bounds
end PhaseTwentySevenTenTwoCellBounds
end UniformCapLeftTailDynamics
