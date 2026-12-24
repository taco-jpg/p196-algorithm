import P196.NeutralNineRightFiniteSearch.Core

/-! Complete original228-edge right-cap return check.
The final edge is supplied by the actual ReturningNeutralRightCap hypothesis.
No equality of cap rows separated by76 is assumed. -/
namespace NeutralNineRightFiniteSearch

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open NeutralNineCap
open NeutralNineRightWidthFour (frameAt inlet)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def advance (width : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, P => P
  | n+1, t, P => advance width n (t+1) (nextCap width t P)

theorem actual_advance (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (width : Nat) (hw : (Q 0).length=width)
    (hpos : 0<width) (hR : ReturningNeutralRightCap C Q)
    (n t : Nat) (hspan : t+n<228) :
    advance width n t (Q t)=Q (t+n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have ht : t<228 := by omega
    have ht' : t+1<228 := by omega
    have h := hR t ht
    have hmod : (t+1)%228=t+1 := Nat.mod_eq_of_lt ht'
    rw [hmod] at h
    have hw0 : (Q t).length=width := (hW t ht).trans hw
    have hw1 : (Q (t+1)).length=width := (hW (t+1) ht').trans hw
    have hp0 : Q t≠[] := by
      intro hz
      simp only [hz,List.length_nil] at hw0
      omega
    have hp1 : Q (t+1)≠[] := by
      intro hz
      simp only [hz,List.length_nil] at hw1
      omega
    have hc := NeutralNineRightWidthFour.inlet_of_accept t (C t)
      (Q t) (Q (t+1)) h.1 hp0 hp1 h.2
    have ha : Accept (frameAt t (inlet (Q t) t))
        ([9,9]++Q t) ([9,9]++Q (t+1)) := by
      rw [hc]
      exact h.2
    have hn := nextCap_of_accept width t (Q t) (Q (t+1)) hw1 ha
    rw [advance,hn]
    have rest := ih (t+1) (by omega)
    have hsum : t+1+n=t+(n+1) := by omega
    simpa only [hsum] using rest

def closedCheck (width : Nat) (P : List Nat) : Bool :=
  follows width 227 0 P &&
  checkEdge width 227 (advance width 227 0 P) &&
  decide (nextCap width 227 (advance width 227 0 P)=P)

theorem actual_closedCheck (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (width : Nat) (hw : (Q 0).length=width)
    (hpos : 0<width) (hR : ReturningNeutralRightCap C Q) :
    closedCheck width (Q 0)=true := by
  have hfollow := actual_follows C Q hW width hw hpos hR 227 0 (by decide)
  have hstate := actual_advance C Q hW width hw hpos hR 227 0 (by decide)
  change advance width 227 0 (Q 0)=Q 227 at hstate
  have hw227 : (Q 227).length=width := (hW 227 (by decide)).trans hw
  have hp0 : Q 0≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hw
    omega
  have hp227 : Q 227≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hw227
    omega
  have hlast := hR 227 (by decide)
  have ha0 : Accept (frameAt 227 (C 227))
      ([9,9]++Q 227) ([9,9]++Q 0) := by
    simpa using hlast.2
  have hc := NeutralNineRightWidthFour.inlet_of_accept 227 (C 227)
    (Q 227) (Q 0) hlast.1 hp227 hp0 ha0
  have ha : Accept (frameAt 227 (inlet (Q 227) 227))
      ([9,9]++Q 227) ([9,9]++Q 0) := by
    rw [hc]
    exact ha0
  have hn := nextCap_of_accept width 227 (Q 227) (Q 0) hw ha
  have hok : checkEdge width 227 (Q 227)=true := by
    letI : Decidable (Accept (frameAt 227 (inlet (Q 227) 227))
        ([9,9]++Q 227) ([9,9]++nextCap width 227 (Q 227))) := by
      unfold Accept bounded
      infer_instance
    unfold checkEdge
    apply decide_eq_true
    rw [hn]
    exact ha
  unfold closedCheck
  rw [hfollow,hstate,hok,hn]
  simp

#print axioms actual_advance
#print axioms actual_closedCheck
end NeutralNineRightFiniteSearch
