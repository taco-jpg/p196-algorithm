import Init.Data.List.Lemmas

/-! A consistent assignment on a prefix-closed set extends to a
deterministic transition function. The allowed-edge relation lets the
completion preserve a fixed quotient. -/
namespace Fusion196.TerminalSaturation.ObservedPrefixCompletion

set_option autoImplicit false

universe u v
variable {A : Type u} {S : Type v}

/-- The completion agrees on every observed word and satisfies the
specified edge relation, even on unobserved edges. -/
theorem exists_completion
    (observed : List A → Prop) (label : List A → S)
    (prefixClosed : ∀ p a, observed (p ++ [a]) → observed p)
    (consistent : ∀ p q a, observed (p ++ [a]) → observed (q ++ [a]) →
      label p = label q → label (p ++ [a]) = label (q ++ [a]))
    (allowed : S → A → S → Prop) (fallback : S → A → S)
    (fallbackAllowed : ∀ s a, allowed s a (fallback s a))
    (observedAllowed : ∀ p a, observed (p ++ [a]) →
      allowed (label p) a (label (p ++ [a]))) :
    ∃ step : S → A → S,
      (∀ s a, allowed s a (step s a)) ∧
      ∀ w, observed w → w.foldl step (label []) = label w := by
  classical
  let step (s : S) (a : A) :=
    if h : ∃ p, observed (p ++ [a]) ∧ label p = s then
      label (Classical.choose h ++ [a])
    else fallback s a
  have preserves (s : S) (a : A) : allowed s a (step s a) := by
    dsimp [step]
    split
    next h =>
      have proof := observedAllowed (Classical.choose h) a (Classical.choose_spec h).1
      rw [(Classical.choose_spec h).2] at proof
      exact proof
    next => exact fallbackAllowed s a
  have agrees (p : List A) (a : A) (hp : observed (p ++ [a])) :
      step (label p) a = label (p ++ [a]) := by
    dsimp [step]
    split
    next h =>
      exact consistent (Classical.choose h) p a (Classical.choose_spec h).1 hp
        (Classical.choose_spec h).2
    next h => exact False.elim (h ⟨p, hp, rfl⟩)
  have replay (r : List A) (hr : observed r.reverse) :
      r.reverse.foldl step (label []) = label r.reverse := by
    induction r with
    | nil => rfl
    | cons a r ih =>
      rw [List.reverse_cons] at hr ⊢
      rw [List.foldl_append, ih (prefixClosed r.reverse a hr)]
      exact agrees r.reverse a hr
  exact ⟨step, preserves, fun w hw => by simpa using replay w.reverse (by simpa using hw)⟩

#print axioms exists_completion
end Fusion196.TerminalSaturation.ObservedPrefixCompletion
