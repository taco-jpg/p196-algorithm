import P196.ResidualCylinder10.Exclusion
import P196.ResidualCylinder10.TailEquivalence
import P196.ResidualCylinder10.TerminalOptions

namespace P196ResidualCylinder10
open N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def rootAny (a b e : Nat) : List Nat :=
  [0,0,a,b,10,10,0,1,1,4,1,1,e]

/-- The original first edge forces the two terminal choices, and the
complete first15-edge check rejects each of them. -/
theorem all_terminal_choices_rejected (a : Fin 19) (b : Fin 3) (e : Nat) :
    follows 13 0 15 (rootAny a.val (16+b.val) e)=false := by
  let Q := rootAny a.val (16+b.val) e
  cases hcheck : capStepB 0 Q (extractNext 13 0 Q) with
  | false =>
    change follows 13 0 15 Q=false
    rw [follows.eq_2,hcheck]
    rfl
  | true =>
    have hcap := (capStepB_iff 0 Q (extractNext 13 0 Q)).mp hcheck
    have hterminal := cylinder10_terminal_options a.val (16+b.val) e
      (extractNext 13 0 Q) hcap
    rcases hterminal with h|h
    · subst e
      simpa only [rootAny,root] using finite_roots_rejected a b
    · subst e
      have he := terminal_alternatives_same_follows a b 14
      have hf := finite_roots_rejected a b
      have hbad : follows 13 0 15 (root13 a.val (16+b.val))=false := he.trans hf
      simpa only [rootAny,root13] using hbad

/-- No actual fixed-width fifteen-edge prefix starts with this family,
without preselecting the terminal coefficient. -/
theorem no_prefix15_any_terminal (a : Fin 19) (b : Fin 3) (e : Nat)
    (Q : Nat → List Nat) (hroot : Q 0=rootAny a.val (16+b.val) e)
    (hwidth : ∀ i, i≤15 → (Q i).length=13)
    (hsteps : ∀ i, i<15 → capStep i (Q i) (Q (i+1))) : False := by
  have hv := follows_of_prefix 13 0 15 Q hwidth (by simpa using hsteps)
  rw [hroot,all_terminal_choices_rejected a b e] at hv
  cases hv

/-- The original full-cap construction cannot start with this right prefix,
for any terminal coefficient, left cap, or uniform interior length. -/
theorem no_caps228_any_terminal (a : Fin 19) (b : Fin 3) (e : Nat)
    (P Q : Nat → List Nat) (hroot : Q 0=rootAny a.val (16+b.val) e)
    (hwidth : ∀ t, t<228 → (Q t).length=13)
    (h : Caps228 P Q (sixValue 0) (sixCarry 0) (sixDigit 0)) : False := by
  apply no_prefix15_any_terminal a b e Q hroot
  · intro t ht
    exact hwidth t (by omega)
  · intro t ht
    have hs : capStep t (Q t) (Q ((t+1)%228)) := h.right t (by omega)
    have hm : (t+1)%228=t+1 := Nat.mod_eq_of_lt (by omega)
    simpa only [hm] using hs

#print axioms all_terminal_choices_rejected
#print axioms no_prefix15_any_terminal
#print axioms no_caps228_any_terminal
end P196ResidualCylinder10
