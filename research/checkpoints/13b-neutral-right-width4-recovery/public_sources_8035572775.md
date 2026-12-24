### Actual RIGHT4: complete Lean drafts accompanying computational record8035567531

**UNCOMPILED.** These sources propose excluding free width4 for an actual constant-width228 neutral RIGHT return with arbitrary actual carries. They reuse the checked SparseFour, RootTenGate, charge 和 physical Accept interfaces. The46-root computation is published separately at https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8035567531. No theorem is accepted by this draft publication. P196 remains unresolved.

#### lean/P196/NeutralNineRightWidthFour/Core.lean

Source SHA256: `a0b2d028b859362ca8198f5a05cf2053541c58750b45ced6234cbb7313c5665f`.

```lean
import P196.NeutralNineCap.SparseFour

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
  exact List.take_left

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
```

#### lean/P196/NeutralNineRightWidthFour/Exclusion.lean

Source SHA256: `b1e4789dc597901ab908037bdd720157646d9a865000ec8b2c76e0e7923ffc35`.

```lean
import P196.NeutralNineRightWidthFour.Core

/-! Exhaustion of the first possible positive neutral-nine RIGHT width.
The46 roots are derived from existing all-width suffix, charge and support
theorems. Their first12 actual transitions are checked by the Lean kernel. -/
namespace NeutralNineRightWidthFour

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76UniformCapAccounting
open NeutralNineCap Agent2Exterior PaperMod11

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def roots : List (List Nat) := [
  [0,0,1,4],
  [0,11,1,4],
  [1,1,1,4],
  [1,10,10,4],
  [1,12,1,4],
  [2,2,1,4],
  [2,13,1,4],
  [3,1,10,4],
  [3,3,1,4],
  [3,12,10,4],
  [3,14,1,4],
  [4,4,1,4],
  [4,15,1,4],
  [5,3,10,4],
  [5,5,1,4],
  [5,14,10,4],
  [5,16,1,4],
  [6,6,1,4],
  [6,17,1,4],
  [7,5,10,4],
  [7,7,1,4],
  [7,18,1,4],
  [8,8,1,4],
  [10,10,1,4],
  [11,0,1,4],
  [11,11,1,4],
  [12,1,1,4],
  [12,10,10,4],
  [12,12,1,4],
  [13,2,1,4],
  [13,13,1,4],
  [14,1,10,4],
  [14,3,1,4],
  [14,12,10,4],
  [14,14,1,4],
  [15,4,1,4],
  [15,15,1,4],
  [16,3,10,4],
  [16,5,1,4],
  [16,14,10,4],
  [16,16,1,4],
  [17,6,1,4],
  [17,17,1,4],
  [18,5,10,4],
  [18,7,1,4],
  [18,18,1,4]
]

private theorem one_four_complete :
    ∀ a b : Fin 19,
      4≤([a.val,b.val,1,4].filter (fun x => decide (x≠9))).length →
      alternatingSum [a.val,b.val,1,4]%11=8 →
      [a.val,b.val,1,4]∈roots := by
  decide +kernel

private theorem ten_four_complete :
    ∀ a b : Fin 19,
      4≤([a.val,b.val,10,4].filter (fun x => decide (x≠9))).length →
      alternatingSum [a.val,b.val,10,4]%11=8 →
      b.val∈[1,3,5,10,12,14] →
      [a.val,b.val,10,4]∈roots := by
  decide +kernel

theorem roots_rejected :
    roots.all (fun P => !(follows 12 0 P))=true := by
  decide +kernel

private theorem four_shape (P : List Nat) (hw : P.length=4) :
    ∃ a b x d : Nat, P=[a,b,x,d] := by
  rcases P with _|⟨a,P⟩
  · simp at hw
  rcases P with _|⟨b,P⟩
  · simp at hw
  rcases P with _|⟨x,P⟩
  · simp at hw
  rcases P with _|⟨d,P⟩
  · simp at hw
  have hz : P.length=0 := by
    simp only [List.length_cons] at hw
    omega
  have hp : P=[] := List.length_eq_zero.mp hz
  subst P
  exact ⟨a,b,x,d,rfl⟩

theorem actual_root_mem (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hw : (Q 0).length=4)
    (hR : ReturningNeutralRightCap C Q) : Q 0∈roots := by
  have hpos : 0<(Q 0).length := by omega
  rcases four_shape (Q 0) hw with ⟨a,b,x,d,hroot⟩
  have hd := (returning_neutral_root_terminal_four C Q hR [a,b,x] d
    (by simpa using hroot)).1
  subst d
  have hx := returning_neutral_root_penultimate_options C Q hR [a,b] x 4
    (by simpa using hroot)
  have ha : a≤18 := (hR 0 (by decide)).2.1 a (by simp [hroot])
  have hb : b≤18 := (hR 0 (by decide)).2.1 b (by simp [hroot])
  let af : Fin 19 := ⟨a,by omega⟩
  let bf : Fin 19 := ⟨b,by omega⟩
  have hs := returning_neutral_root_four_defects C Q hW hpos hR
  have hc := returning_neutral_root_charge C Q hW hpos hR
  rw [hroot] at hs hc
  have hc' : alternatingSum [a,b,x,4]%11=8 := by simpa using hc
  rcases hx with rfl|rfl
  · rw [hroot]
    exact one_four_complete af bf hs hc'
  · have ht := returning_neutral_root_ten_options C Q hR [a] b
      (by simpa using hroot)
    rw [hroot]
    exact ten_four_complete af bf hs hc' ht

/-- No actual constant-width228 neutral RIGHT return has free width4.
The inlet sequence remains arbitrary: its value at each edge is forced
from that same accepted collar, not supplied as a search assumption. -/
theorem no_right_width_four (C : Nat → Nat) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (hw : (Q 0).length=4)
    (hR : ReturningNeutralRightCap C Q) : False := by
  have hm := actual_root_mem C Q hW hw hR
  have hf := actual_follows C Q hW hw hR 12 0 (by decide)
  have hb : (!(follows 12 0 (Q 0)))=true :=
    (List.all_eq_true.mp roots_rejected) (Q 0) hm
  rw [hf] at hb
  cases hb

theorem returning_neutral_width_at_least_five (C : Nat → Nat)
    (Q : Nat → List Nat) (hW : ConstantCapWidth Q)
    (hpos : 0<(Q 0).length) (hR : ReturningNeutralRightCap C Q) :
    5≤(Q 0).length := by
  have hfour := returning_neutral_width_at_least_four C Q hW hpos hR
  have hnot : (Q 0).length≠4 := by
    intro hw
    exact no_right_width_four C Q hW hw hR
  omega

#print axioms one_four_complete
#print axioms ten_four_complete
#print axioms roots_rejected
#print axioms actual_root_mem
#print axioms no_right_width_four
#print axioms returning_neutral_width_at_least_five
end NeutralNineRightWidthFour
```

Combined canonical record/draft bundle SHA256: `1f81c26cb3b481c8ef21b6328bbc0ac07b78332df286b52d39cb3d23a779747a`.
