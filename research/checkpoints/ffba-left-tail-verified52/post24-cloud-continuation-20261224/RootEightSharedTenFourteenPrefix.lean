import P196.UniformCapLeftTailDynamics.RootEightLatePrefixHeadExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelvePorts
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelvePhysical

/-! A single returning family carries the shared late prefix from phase ten
through phase fourteen. All outlets and both head exclusions are inherited
from the original full-word statements; no new local transition is assumed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix PhaseTenFourteenPrefix PhaseTwelvePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Common continuation of both terminal alternatives on the same Q. -/
theorem returning_shared_phase10_fourteen_prefix
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (T : List Nat) (w z : Nat) (hz : z=5 ∨ z=14)
    (hT : bounded T) (hTr : exitCarry T.reverse 0=1)
    (hW : bounded (aligned T 0 0))
    (hL : bounded (phase8Prefix (aligned T 0 0) w))
    (hLr : exitCarry (phase8Prefix (aligned T 0 0) w).reverse 1=1)
    (hrow10 : Q 10=aligned (phase8Prefix (aligned T 0 0) w) 1 1++[z,14]) :
    let R := aligned (phase8Prefix (aligned T 0 0) w) 1 1
    let S := phase10Prefix R z
    let U := aligned S 1 1
    let V := phase12Prefix U
    T≠[] ∧ 11≤T.headD 0 ∧ T.headD 0≠15 ∧
      bounded R ∧ Q 11=S++[10] ∧ bounded S ∧
      exitCarry S 1=1 ∧ exitCarry S.reverse 1=1 ∧
      Q 12=U++[2] ∧ bounded U ∧ Q 13=V ∧ bounded V ∧
      exitCarry V 0=0 ∧ exitCarry V.reverse 0=0 ∧
      Q 14=aligned V 0 0 := by
  let R := aligned (phase8Prefix (aligned T 0 0) w) 1 1
  let S := phase10Prefix R z
  let U := aligned S 1 1
  let V := phase12Prefix U
  have hh := returning_phase10_shared_prefix_head_exclusions
    Q h T w z hz hT hTr hW hL hLr hrow10
  have hten := returning_phase10_five_or_fourteen_twelve_ports
    Q h R z hz hrow10
  rcases hten with ⟨hR,h11,hS,hs,hsr,h12⟩
  have hfour := returning_phase12_two_fourteen_prefix Q h U h12
  rcases hfour with ⟨hU,h13,hV,hv,hvr,h14⟩
  have ht : 11≤T.headD 0 := by omega
  exact ⟨hh.1,ht,hh.2.2.2,hR,h11,hS,hs,hsr,h12,hU,h13,hV,hv,hvr,h14⟩

#print axioms returning_shared_phase10_fourteen_prefix
end UniformCapLeftTailDynamics
