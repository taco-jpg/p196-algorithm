import P196.Boundaries.UniformCaps.NeutralNineCap.SparseFour

/-! A deterministic forward check for the actual neutral-nine RIGHT4 cap.
The inlet is forced by the accepted collar, and every check is the original
Accept proposition with the original physical frame. -/
namespace NeutralNineRightWidthFour

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open NeutralNineCap

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def frameAt (t c : Nat) : CapFrame :=
  rightFrame (tableFrame (t%76)) c (9*c) 9

def inlet (P : List Nat) (t : Nat) : Nat :=
  1-exitCarry P.reverse (tableFrame (t%76)).highIn

def nextCap (t : Nat) (P : List Nat) : List Nat :=
  (((frameWindow (frameAt t (inlet P t)) ([9,9]++P)).drop
    (frameAt t (inlet P t)).targetLeft.length).drop 2).take 4

def checkEdge (t : Nat) (P : List Nat) : Bool :=
  @decide
    (Accept (frameAt t (inlet P t)) ([9,9]++P) ([9,9]++nextCap t P))
    (by unfold Accept bounded; infer_instance)

def follows : Nat → Nat → List Nat → Bool
  | 0, _, _ => true
  | n+1, t, P => checkEdge t P && follows n (t+1) (nextCap t P)

theorem inlet_of_accept (t c : Nat) (P P' : List Nat)
    (hc : c≤1) (hP : P≠[]) (hP' : P'≠[])
    (h : Accept (frameAt t c) ([9,9]++P) ([9,9]++P')) :
    inlet P t=c := by
  have ho := accepted_neutral_opposition (tableFrame (t%76)) c P P'
    (table_shape (t%76) (Nat.mod_lt _ (by decide))) hc hP hP' h
  unfold inlet
  omega

theorem nextCap_of_accept (t : Nat) (P P' : List Nat)
    (hw : P'.length=4)
    (h : Accept (frameAt t (inlet P t)) ([9,9]++P) ([9,9]++P')) :
    nextCap t P=P' := by
  have he := h.2.2.1
  unfold nextCap
  rw [he,List.append_assoc,List.drop_left]
  change (P'++(frameAt t (inlet P t)).targetRight).take 4=P'
  rw [← hw]
  exact @List.take_left Nat P' (frameAt t (inlet P t)).targetRight

private theorem nonempty_four (P : List Nat) (hw : P.length=4) :
    P≠[] := by
  intro hz
  simp only [hz,List.length_nil] at hw
  omega

/-- An actual constant-width RIGHT4 return passes every forward check
strictly before its closing edge. This finite interface needs only the
first twelve edges and never identifies rows separated by76. -/
theorem actual_follows (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hw : (Q 0).length=4)
    (hR : ReturningNeutralRightCap C Q)
    (n t : Nat) (hspan : t+n<228) :
    follows n t (Q t)=true := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have ht : t<228 := by omega
    have ht' : t+1<228 := by omega
    have h := hR t ht
    have hmod : (t+1)%228=t+1 := Nat.mod_eq_of_lt ht'
    rw [hmod] at h
    have hw0 : (Q t).length=4 := (hW t ht).trans hw
    have hw1 : (Q (t+1)).length=4 := (hW (t+1) ht').trans hw
    have hc := inlet_of_accept t (C t) (Q t) (Q (t+1)) h.1
      (nonempty_four _ hw0) (nonempty_four _ hw1) h.2
    have ha : Accept (frameAt t (inlet (Q t) t))
        ([9,9]++Q t) ([9,9]++Q (t+1)) := by
      rw [hc]
      exact h.2
    have hn := nextCap_of_accept t (Q t) (Q (t+1)) hw1 ha
    have hok : checkEdge t (Q t)=true := by
      letI : Decidable (Accept (frameAt t (inlet (Q t) t))
          ([9,9]++Q t) ([9,9]++nextCap t (Q t))) := by
        unfold Accept bounded
        infer_instance
      unfold checkEdge
      apply decide_eq_true
      rw [hn]
      exact ha
    rw [follows,hok,Bool.true_and,hn]
    exact ih (t+1) (by omega)

#print axioms inlet_of_accept
#print axioms nextCap_of_accept
#print axioms actual_follows
end NeutralNineRightWidthFour
