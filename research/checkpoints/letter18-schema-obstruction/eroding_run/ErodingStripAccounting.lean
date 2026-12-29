import P196.FoldedDFAMonitor.ForcedTransitionCollisions.Loops

/-! Exact width accounting for the original folded-transducer strip witnesses.
Removing a repeated pair must increase the boundary width by two, in
addition to the actual overflow. Thus a one-counter return with unchanged
finite boundaries cannot consume that counter. This is a restriction on
an erosion-certificate format, not an assertion about eventual palindromes.
-/

namespace Fusion196.Loops.ErodingAccounting

open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

def centerWidth : Option Nat → Nat
  | none => 0
  | some _ => 1

def wordWidth (w : Word) : Nat := 2 * w.pairs.length + centerWidth w.center

def boundaryWidth (a : Strip) : Nat :=
  2 * (a.pre.length + a.post.length) + centerWidth a.cen

def shift (a : Strip) (k : Nat) : Strip :=
  ⟨a.pre ++ List.replicate k a.letter, a.letter, a.post, a.cen⟩

theorem word_width (a : Strip) (n : Nat) :
    wordWidth (a.word n) = boundaryWidth a + 2 * n := by
  simp only [wordWidth, Strip.word, boundaryWidth, List.length_append,
    List.length_replicate]
  omega

theorem shift_width (a : Strip) (k : Nat) :
    boundaryWidth (shift a k) = boundaryWidth a + 2 * k := by
  simp only [boundaryWidth, shift, List.length_append, List.length_replicate]
  omega

theorem walk_shape (s t : State) (xs ys ks : List Nat)
    (h : walk s t xs ys ks = true) :
    xs.length = ys.length ∧ t.overflow = s.overflow := by
  induction xs generalizing s ys ks with
  | nil =>
      cases ys <;> cases ks <;> simp [walk] at h
      subst t
      exact ⟨rfl, rfl⟩
  | cons x xs ih =>
      cases ys with
      | nil => cases ks <;> simp [walk] at h
      | cons y ys =>
          cases ks with
          | nil => simp [walk] at h
          | cons k ks =>
              simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨hlen, hov⟩ := ih (nextState s x k) ys ks h.2
              refine ⟨by simpa using hlen, ?_⟩
              exact hov

theorem legal_boundary_width (a b : Strip) (v : Witness)
    (h : legal a b v = true) :
    boundaryWidth b = boundaryWidth a + v.flag := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hg, hw, _, _, hz, _, hp, hc⟩ := h
  have hl := walk_shape _ _ _ _ _ hw
  have hr := walk_shape _ _ _ _ _ hz
  have hov : v.last.overflow = v.flag := hr.2.trans hl.2
  unfold boundaryWidth
  rw [← hl.1, hp, List.length_append, ← hr.1, hc]
  have hflag : v.flag = 0 ∨ v.flag = 1 := by omega
  rcases hflag with hflag | hflag
  · rw [hflag] at hov ⊢
    cases ac : a.cen <;>
      simp [terminalExtra, terminalCenter, hov, ac, centerWidth]
  · rw [hflag] at hov ⊢
    cases ac : a.cen <;>
      simp [terminalExtra, terminalCenter, hov, ac, centerWidth] <;> omega

theorem legal_word_width (a b : Strip) (v : Witness)
    (h : legal a b v = true) (n : Nat) :
    wordWidth (b.word n) = wordWidth (a.word n) + v.flag := by
  rw [word_width, word_width, legal_boundary_width a b v h]
  omega

/-- Each removed repeated pair is replaced by two additional boundary
digits, plus the actual overflow. -/
theorem shifted_boundary_width (a b : Strip) (r s : Nat) (v : Witness)
    (h : legal (shift a r) (shift b s) v = true) :
    boundaryWidth b + 2 * s = boundaryWidth a + 2 * r + v.flag := by
  simpa only [shift_width] using legal_boundary_width (shift a r) (shift b s) v h

/-- A one-step return with exactly the same fixed boundaries cannot
decrease the repetition count. -/
theorem no_same_boundary_erosion (a : Strip) (r s : Nat) (v : Witness)
    (h : legal (shift a r) (shift a s) v = true) :
    r ≤ s := by
  have hw := shifted_boundary_width a a r s v h
  omega

/-- A finite sequence of original witnessed edges, with an explicit
number of repeated pairs absorbed into each endpoint's finite prefix.
The final index records the sum of the actual overflow flags. -/
inductive ShiftedPath : Strip → Nat → Strip → Nat → Nat → Prop
  | refl (a : Strip) (r : Nat) : ShiftedPath a r a r 0
  | cons {a b c : Strip} {r s t total : Nat} (v : Witness)
      (edge : legal (shift a r) (shift b s) v = true)
      (tail : ShiftedPath b s c t total) :
      ShiftedPath a r c t (v.flag + total)

theorem path_boundary_width {a b : Strip} {r s total : Nat}
    (h : ShiftedPath a r b s total) :
    boundaryWidth b + 2 * s = boundaryWidth a + 2 * r + total := by
  induction h with
  | refl a r => omega
  | cons v edge tail ih =>
      have hw := shifted_boundary_width _ _ _ _ v edge
      omega

/-- Even an arbitrarily long macrocycle with unchanged fixed boundaries
cannot consume the repeated block. -/
theorem no_same_boundary_macro_erosion {a : Strip} {r s total : Nat}
    (h : ShiftedPath a r a s total) : r ≤ s := by
  have hw := path_boundary_width h
  omega

/-- In the shrinking case, the endpoint boundary must absorb all removed
pair digits as well as every overflow digit. -/
theorem shrinking_path_requires_boundary_growth {a b : Strip} {r s total : Nat}
    (h : ShiftedPath a r b s total) (hs : s ≤ r) :
    boundaryWidth b = boundaryWidth a + 2 * (r - s) + total := by
  have hw := path_boundary_width h
  omega

#print axioms legal_boundary_width
#print axioms legal_word_width
#print axioms shifted_boundary_width
#print axioms no_same_boundary_erosion
#print axioms path_boundary_width
#print axioms no_same_boundary_macro_erosion
#print axioms shrinking_path_requires_boundary_growth

end Fusion196.Loops.ErodingAccounting
