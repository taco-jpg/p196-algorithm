import P196.NeutralNineLeftOpening.Heads
import P196.NeutralNineLeftOpening.Prefix1817
import P196.NeutralNineLeftOpening.Prefix17413
import P196.NeutralNineLeftOpening.Prefix173
import P196.NeutralNineLeftOpening.Prefix1741359

/-! A necessary, computable root-prefix recognizer for actual neutral LEFT20.
Every implication is an application of an accepted forward-certificate
consumer. No original opposite-border closing condition is assumed.
The three lap roots remain independent. -/
namespace NeutralNineLeftOpening
open NeutralNineLeftCharge
set_option autoImplicit false
set_option Elab.async false

/-- The complete scope of this prefix test, with no sufficiency claim. -/
def RootPrefixAllowed (a b c d e : Nat) : Prop :=
  (a=8 ∨ a=17 ∨ a=18) ∧
  (a=18 → b≠17) ∧
  (a=17 → b=3 →
    (c,d) ∈ N228RootPrefix173Third.allowedPairs ∧ (c,d)≠(1,17)) ∧
  (a=17 → b=4 → c=13 →
    d≠2 ∧ d≠3 ∧ (d=5 → e≠9))

instance (a b c d e : Nat) : Decidable (RootPrefixAllowed a b c d e) := by
  letI : Decidable ((c,d) ∈ N228RootPrefix173Third.allowedPairs) := inferInstance
  letI : Decidable ((c,d)≠(1,17)) := inferInstance
  letI : Decidable (a=17 → b=3 →
    (c,d) ∈ N228RootPrefix173Third.allowedPairs ∧ (c,d)≠(1,17)) := inferInstance
  letI : Decidable (a=17 → b=4 → c=13 →
    d≠2 ∧ d≠3 ∧ (d=5 → e≠9)) := inferInstance
  unfold RootPrefixAllowed
  infer_instance

def rootPrefixCheck (Q : List Nat) : Bool :=
  match Q with
  | a::b::c::d::e::_ => decide (RootPrefixAllowed a b c d e)
  | _ => false

/-- Direct physical consequence for a root written with its first five
free coefficients. The free width20 premise is needed only for1817. -/
theorem left20_root_cells (P : Nat → List Nat) (hL : LeftCaps228 P)
    (hwidth : ∀ t, t<228 → (P t).length=20) (k : Fin 3)
    (a b c d e : Nat) (T : List Nat)
    (hroot : P (76*k.val)=a::b::c::d::e::T) :
    RootPrefixAllowed a b c d e := by
  refine ⟨leftCaps228_root_head P hL k a (b::c::d::e::T) hroot,?_,?_,?_⟩
  · intro ha hb
    subst a
    subst b
    exact left20_no_prefix1817 P hL hwidth k (c::d::e::T) hroot
  · intro ha hb
    subst a
    subst b
    exact leftCaps228_pair173_restricted P hL k c d (e::T) hroot
  · intro ha hb hc
    subst a
    subst b
    subst c
    refine ⟨?_,?_,?_⟩
    · intro hd
      subst d
      exact leftCaps228_no_prefix174132 P hL k (e::T) hroot
    · intro hd
      subst d
      exact leftCaps228_no_prefix174133 P hL k (e::T) hroot
    · intro hd he
      subst d
      subst e
      exact leftCaps228_no_prefix1741359 P hL k T hroot

private theorem five_shape (Q : List Nat) (h : 5≤Q.length) :
    ∃ a b c d e T, Q=a::b::c::d::e::T := by
  cases Q with
  | nil => simp at h
  | cons a A =>
    cases A with
    | nil => simp at h
    | cons b B =>
      cases B with
      | nil => simp at h
      | cons c C =>
        cases C with
        | nil => simp at h
        | cons d D =>
          cases D with
          | nil => simp at h
          | cons e T => exact ⟨a,b,c,d,e,T,rfl⟩

/-- An accepted actual-neutral LEFT20 cap passes the same necessary prefix
test at each of the independent original roots0,76,152. -/
theorem left20_rootPrefixCheck (P : Nat → List Nat) (hL : LeftCaps228 P)
    (hwidth : ∀ t, t<228 → (P t).length=20) (k : Fin 3) :
    rootPrefixCheck (P (76*k.val))=true := by
  have ht : 76*k.val<228 := by have hk := k.isLt; omega
  have hlen : 5≤(P (76*k.val)).length := by rw [hwidth _ ht]; decide
  obtain ⟨a,b,c,d,e,T,hroot⟩ := five_shape (P (76*k.val)) hlen
  have hp := left20_root_cells P hL hwidth k a b c d e T hroot
  rw [hroot]
  change decide (RootPrefixAllowed a b c d e)=true
  exact decide_eq_true hp

/-- Exported Boolean correctness keeps the first-five tuple and physical
scope separate from the internal list representation. -/
theorem rootPrefixCheck_cons (a b c d e : Nat) (T : List Nat) :
    rootPrefixCheck (a::b::c::d::e::T)=true ↔ RootPrefixAllowed a b c d e := by
  simp only [rootPrefixCheck,decide_eq_true_eq]

#print axioms left20_root_cells
#print axioms left20_rootPrefixCheck
#print axioms rootPrefixCheck_cons
end NeutralNineLeftOpening
