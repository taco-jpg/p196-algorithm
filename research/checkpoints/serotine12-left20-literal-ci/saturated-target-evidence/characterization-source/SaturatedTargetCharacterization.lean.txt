import P196.NeutralNineBoundaryClock.PredecessorTrace.SaturatedTarget
import P196.NeutralNineBoundaryClock.PredecessorTrace.SaturatedTargetConverse

/-! Exact physical characterization of an odd moving edge into one
non-nine coefficient followed by nineteen nines. The original boundedness
and high-exit guard stay explicit. The route and both outer output values
are tied to the same actual source; no cap cycle is asserted. -/
namespace NeutralNineBoundaryClock.PredecessorTrace.SaturatedTarget

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.AlternatingCharge
open NeutralNineLeftCharge NeutralNineTailBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- The exact two-cell prefix and eighteen-cell neutral route, including
the actual cropped output and actual retained target coefficient. -/
def OuterInterface (P : List Nat) (t x : Nat) : Prop :=
  let l := (tableFrame (t%76)).lowIn
  let c := leftCarry P t
  ∃ a b B, P=[a,b]++B ∧ B.length=18 ∧
    NeutralRunInverse.Route
      (state ((b+(a+l)/10)/10) (exitCarry B.reverse (1-c)))
      B (state c (1-c)) ∧
    (a+l)%10+(a+(b+exitCarry B.reverse (1-c))/10)%10=
      (tableFrame (t%76)).targetLeft.headD 0 ∧
    (b+(a+l)/10)%10+(b+exitCarry B.reverse (1-c))%10=x

/-- Necessity and sufficiency use the original LEFT frame and full
acceptance relation. In particular the high-exit guard is not replaced
by the neutral route. The target coefficient is genuinely a defect. -/
theorem odd_moving_accept_iff (P : List Nat) (t x : Nat)
    (hw : P.length=20) (ho : t%2=1) (hm : move t=1) (hx : x≠9) :
    Accept (leftFrameAt t (leftCarry P t))
      (P++[9,9]) (([x]++List.replicate 19 9)++[9,9]) ↔
    bounded P ∧
      highGuard (tableFrame (t%76))
        (exitCarry (P++[9,9]).reverse (1-leftCarry P t))=true ∧
      OuterInterface P t x := by
  constructor
  · intro h
    have hb : bounded P := fun y hy => h.1 y (List.mem_append_left _ hy)
    have hg : highGuard (tableFrame (t%76))
        (exitCarry (P++[9,9]).reverse (1-leftCarry P t))=true := by
      simpa only [leftFrameAt,PeriodicCapGluing.leftFrame,highGuard] using h.2.1
    refine ⟨hb,hg,?_⟩
    have hw' : ([x]++List.replicate 19 9).length=20 := by simp
    have htail : tailNines ([x]++List.replicate 19 9)=19 := by
      simpa only [List.nil_append] using tailNines_last_nonnine [] x 19 hx
    exact odd_moving_target_nineteen P ([x]++List.replicate 19 9) t x
      hw hw' ho hm rfl htail h
  · rintro ⟨hb,hg,hout⟩
    dsimp only [OuterInterface] at hout
    obtain ⟨a,b,B,hP,hB,hr,hfirst,hsecond⟩ := hout
    exact odd_moving_accept_of_outer_route P t a b x B ho hm
      hb hP hB hg hr hfirst hsecond

#print axioms odd_moving_accept_iff
end NeutralNineBoundaryClock.PredecessorTrace.SaturatedTarget
