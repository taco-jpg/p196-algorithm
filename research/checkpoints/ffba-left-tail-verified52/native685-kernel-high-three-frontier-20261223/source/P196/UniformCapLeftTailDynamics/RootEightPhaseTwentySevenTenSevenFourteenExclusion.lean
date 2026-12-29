import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenResidual

/-! The complete phase20 output7,10,7,14 is impossible when its SAME
remaining output has reverse exit1 at inlet1. The existing first-two
cut, one accepted normal step and the accepted excess/zero-scan
obstruction preserve the terminal16 word, including an empty remainder.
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

namespace PhaseTwentySevenTenSevenFourteenExclusion

theorem phase20_seven_ten_seven_fourteen_reverse_impossible
    (W T : List Nat) (hW : bounded W) (hT : bounded T)
    (hTr : exitCarry T.reverse 1=1)
    (h20 : phase20Prefix W=(7::10::7::14::T)++[16]) : False := by
  obtain ⟨B,i,p,hB,hi,hs,hm⟩ :=
    (phase20_seven_ten_complete_cut W (7::14::T) hW h20).2
  have hmap : phase38Scan B i p=7::14::(T++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨a,A,hBshape,hA,hi1,hcut1,hs1⟩ :=
    o17_scan_normal_step B (14::(T++[16])) i p 3 7 hB hi
      (by intro hz; cases hz) hs (by decide) (by decide) hmap
  let i1 := (a+i)/10
  let p1 := (a+exitCarry A.reverse 0)%10
  have hstate : p1+i1=4+exitCarry A.reverse 0 := hs1
  have htailne : T++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨F,hF,hFr,hFmap⟩ :=
    o17_scan_excess_ten_step A (T++[16]) i1 p1 4 hA hi1
      htailne hstate hcut1.symm
  have hImage : bounded (phase38Scan F 0 0) := by
    rw [←hFmap]
    intro x hx
    rcases List.mem_append.mp hx with ht|h16
    · exact hT x ht
    · have hx16 : x=16 := by simpa only [List.mem_singleton] using h16
      rw [hx16]
      all_goals decide
  have hOut : exitCarry (phase38Scan F 0 0).reverse 1=1 := by
    rw [←hFmap]
    simpa only [List.reverse_append,exit_append,List.reverse_cons,List.reverse_nil,
      exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hTr
  exact phase38_zero_scan_reverse_one_impossible F hF hImage hFr hOut

#print axioms phase20_seven_ten_seven_fourteen_reverse_impossible
end PhaseTwentySevenTenSevenFourteenExclusion
end UniformCapLeftTailDynamics
