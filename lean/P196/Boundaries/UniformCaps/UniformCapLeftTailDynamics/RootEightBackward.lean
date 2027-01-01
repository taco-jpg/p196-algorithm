import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightClosing
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightBackwardArithmetic
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.DomainCertificate
import Lean.PrivateName

/-! Necessary inward data on the actual row226 of a root-eight return.
The known penultimate-candidate arithmetic is referenced directly. The
new two inward columns retain the true prefix4/prefix3 carry identity. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "existingRootEightPhase226PenCandidates" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootThirdSeventeenExclusion
    `UniformCapLeftTailDynamics.phase226_z_candidates))

private theorem source_penultimate_candidates (w k z x : Nat)
    (hw : w≤18) (hk : k≤1) (hz : z≤18)
    (hdom : x=5 ∨ x=14)
    (hlast : 12=(x+(z+(w+k)/10)/10)%10+(z+(x+1)/10)%10) :
    z=7 ∨ z=16 := by
  have ha : (w+k)/10≤1 := by omega
  have hb : (z+(w+k)/10)/10≤1 := by omega
  apply existingRootEightPhase226PenCandidates z ((w+k)/10) hz ha
  rcases hdom with rfl|rfl
  · change 12=(5+(z+(w+k)/10)/10)%10+z%10 at hlast
    have hm : (5+(z+(w+k)/10)/10)%10=5+(z+(w+k)/10)/10 := by omega
    rw [hm] at hlast
    left
    omega
  · change 12=(14+(z+(w+k)/10)/10)%10+(z+1)%10 at hlast
    have hm : (14+(z+(w+k)/10)/10)%10=4+(z+(w+k)/10)/10 := by omega
    rw [hm] at hlast
    right
    omega

/-- All four coefficients and both neighboring prefix exits belong to
the SAME actual source Q226. Its width is obtained from the root-eight
shape before taking the true fourth cell. The real226-to227 edge is used. -/
theorem returning_left_root_eight_preclosing_data
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[8,6,2]) :
    (tail0 (Q 226)=5 ∨ tail0 (Q 226)=14) ∧
    (tail1 (Q 226)=7 ∨ tail1 (Q 226)=16) ∧
    (tail2 (Q 226)=6 ∨ tail2 (Q 226)=15) ∧
    (tail3 (Q 226)=3 ∨ tail3 (Q 226)=12) ∧
    exitCarry (prefix3 (Q 226)) (tableFrame 74).lowIn=tail3 (Q 226)/10 := by
  have hclosing := returning_left_root_eight_closing_data Q h P0 hroot
  have hwidth := (returning_left_root_eight_shape Q h P0 hroot).1
  have hw226 : 5≤(Q 226).length := by
    rw [returning_left_constant_width 0 Q h 226 (by decide)]
    exact hwidth
  have hthree := returning_three_tail 0 Q h hwidth 226 (by decide)
  change ThreeTailStep true false 14
    (tail3 (Q 226)) (tail2 (Q 226)) (tail1 (Q 226)) (tail0 (Q 226))
    (exitCarry (prefix4 (Q 226)) (tableFrame 74).lowIn)
    (tail2 (Q 227)) (tail1 (Q 227)) (tail0 (Q 227)) at hthree
  rw [hclosing.1,hclosing.2.1,hclosing.2.2.1] at hthree
  dsimp only [ThreeTailStep] at hthree
  rcases hthree with ⟨hv,hbeta,_,hp,hthird⟩
  have hport := prefix3_exit (Q 226) (by omega) (tableFrame 74).lowIn
  rw [←hport] at hp hthird
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,hz,hx,hw,hk,_,_,_,hlast,hpen⟩
  have hlast' := hlast rfl
  change 12=(tail0 (Q 226)+
    (tail1 (Q 226)+(tail2 (Q 226)+
      exitCarry (prefix3 (Q 226)) (tableFrame 74).lowIn)/10)/10)%10+
    (tail1 (Q 226)+(tail0 (Q 226)+1)/10)%10 at hlast'
  change 13=(tail1 (Q 226)+(tail2 (Q 226)+
    exitCarry (prefix3 (Q 226)) (tableFrame 74).lowIn)/10)%10+
    (tail2 (Q 226)+(tail1 (Q 226)+(tail0 (Q 226)+1)/10)/10)%10 at hpen
  change 9=(tail2 (Q 226)+
    exitCarry (prefix3 (Q 226)) (tableFrame 74).lowIn)%10+
    (tail3 (Q 226)+(tail2 (Q 226)+
      (tail1 (Q 226)+(tail0 (Q 226)+1)/10)/10)/10)%10 at hthird
  have hD := UniformCapLeftTailDomains.returning_left_domain
    (⟨0,by decide⟩ : Fin 2) Q h (⟨226,by decide⟩ : Fin 228)
  have hDvalue : UniformCapLeftTailDomains.admissibleLast 0 226=[5,14] := by
    decide +kernel
  change tail0 (Q 226)∈UniformCapLeftTailDomains.admissibleLast 0 226 at hD
  rw [hDvalue] at hD
  have hdom : tail0 (Q 226)=5 ∨ tail0 (Q 226)=14 := by
    simpa only [List.mem_cons,List.mem_nil_iff,or_false] using hD
  have hzcase := source_penultimate_candidates
    (tail2 (Q 226)) (exitCarry (prefix3 (Q 226)) (tableFrame 74).lowIn)
    (tail1 (Q 226)) (tail0 (Q 226)) hw hk hz hdom hlast'
  have hin := RootEightBackwardArithmetic.predecessor_inward_columns
    (tail3 (Q 226)) (tail2 (Q 226)) (tail1 (Q 226)) (tail0 (Q 226))
    (exitCarry (prefix4 (Q 226)) (tableFrame 74).lowIn)
    (exitCarry (prefix3 (Q 226)) (tableFrame 74).lowIn)
    hv hw hx hbeta hk hzcase hport hpen hthird
  exact ⟨hdom,hzcase,hin.1,hin.2.1,hin.2.2⟩

#print axioms returning_left_root_eight_preclosing_data
end UniformCapLeftTailDynamics
