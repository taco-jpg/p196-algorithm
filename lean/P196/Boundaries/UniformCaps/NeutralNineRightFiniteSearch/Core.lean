import P196.Boundaries.UniformCaps.NeutralNineRightWidthFour.Core

/-! Reuse the checked collar inlet; parameterize only the existing physical
forward crop by the actual positive constant cap width. -/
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

def nextCap (width t : Nat) (P : List Nat) : List Nat :=
  (((frameWindow (frameAt t (inlet P t)) ([9,9]++P)).drop
    (frameAt t (inlet P t)).targetLeft.length).drop 2).take width

def checkEdge (width t : Nat) (P : List Nat) : Bool :=
  @decide
    (Accept (frameAt t (inlet P t)) ([9,9]++P) ([9,9]++nextCap width t P))
    (by unfold Accept bounded; infer_instance)

def follows (width : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n+1, t, P => checkEdge width t P && follows width n (t+1) (nextCap width t P)

theorem nextCap_of_accept (width t : Nat) (P P' : List Nat)
    (hw : P'.length=width)
    (h : Accept (frameAt t (inlet P t)) ([9,9]++P) ([9,9]++P')) :
    nextCap width t P=P' := by
  have he := h.2.2.1
  unfold nextCap
  rw [he,List.append_assoc,List.drop_left]
  change (P'++(frameAt t (inlet P t)).targetRight).take width=P'
  rw [← hw]
  exact @List.take_left Nat P' (frameAt t (inlet P t)).targetRight

theorem actual_follows (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (width : Nat) (hw : (Q 0).length=width)
    (hpos : 0<width) (hR : ReturningNeutralRightCap C Q)
    (n t : Nat) (hspan : t+n<228) :
    follows width n t (Q t)=true := by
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
    have hok : checkEdge width t (Q t)=true := by
      letI : Decidable (Accept (frameAt t (inlet (Q t) t))
          ([9,9]++Q t) ([9,9]++nextCap width t (Q t))) := by
        unfold Accept bounded
        infer_instance
      unfold checkEdge
      apply decide_eq_true
      rw [hn]
      exact ha
    rw [follows,hok,Bool.true_and,hn]
    exact ih (t+1) (by omega)

#print axioms nextCap_of_accept
#print axioms actual_follows
end NeutralNineRightFiniteSearch
