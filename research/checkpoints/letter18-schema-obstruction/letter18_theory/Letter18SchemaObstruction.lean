import P196.FoldedDFAMonitor.ForcedTransitionCollisions.NoReturn

/-!
The constant-strip witness schema cannot handle the saturated letter 18.
Every legal reachable self-loop on 18 emits 18.  Hence a finite chain of
the existing uniform strip witnesses retains that letter and cannot end
in the low-language check.

This is a limitation of the specified witness schema, not a claim that
the letter-18 action is injective, and not a decision of P196.
-/
namespace Fusion196.Loops.Letter18Obstruction
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false

theorem walk_low_le_one (s t : State) (xs ys ks : List Nat)
    (hs : s.low ≤ 1) (hw : walk s t xs ys ks = true) : t.low ≤ 1 := by
  induction xs generalizing s ys ks with
  | nil =>
    cases ys <;> cases ks <;> simp [walk] at hw
    subst t
    exact hs
  | cons x xs ih =>
    cases ys with
    | nil => cases ks <;> simp [walk] at hw
    | cons y ys =>
      cases ks with
      | nil => simp [walk] at hw
      | cons k ks =>
        simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at hw
        have hx : x ≤ 18 := hw.1.1.1
        have hn : (nextState s x k).low ≤ 1 := by
          simp only [nextState]
          omega
        exact ih (nextState s x k) ys ks hn hw.2

theorem loop18_emits18 (s : State) (hl : s.low ≤ 1)
    (h : Transition s 18 s) : emit s 18 s.high = 18 := by
  have hh : s.high ≤ 1 := h.2.2.1
  have hlfix := congrArg State.low h.2.2.2.2
  have hdfix := congrArg State.delay h.2.2.2.2
  simp only [nextState] at hlfix hdfix
  have hlone : s.low = 1 := by omega
  have hhone : s.high = 1 := by
    have hc := h.2.2.2.1
    omega
  by_cases hg : s.overflow = 0
  · simp [emit, hg, hlone, hhone]
  · have hd : s.delay = 9 := by simpa [hg, hhone] using hdfix
    simp [emit, hg, hlone, hd]

theorem legal_preserves18 (a b : Strip) (v : Witness)
    (ha : a.letter = 18) (hv : legal a b v = true) : b.letter = 18 := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hv
  obtain ⟨_hg, hw, he, hy, _hz, _ht, _hp, _hc⟩ := hv
  have hl : v.mid.low ≤ 1 :=
    walk_low_le_one (initial v.flag) v.mid a.pre b.pre v.left (by simp [initial]) hw
  rw [ha] at he hy
  exact hy.symm.trans (loop18_emits18 v.mid hl he)

theorem low18_false (a : Strip) (ha : a.letter = 18) : low a = false := by
  simp [low, ha, route, monitorStep]

theorem check18_false (a : Strip) (ts : List (Witness × Strip))
    (ha : a.letter = 18) : check a ts = false := by
  induction ts generalizing a with
  | nil => exact low18_false a ha
  | cons v ts ih =>
    rcases v with ⟨v,b⟩
    by_cases hv : legal a b v = true
    · simp only [check, hv, Bool.true_and]
      exact ih b (legal_preserves18 a b v ha hv)
    · have hf : legal a b v = false := Bool.eq_false_iff.mpr hv
      simp only [check, hf, Bool.false_and]

/-- No trial accepted by the existing uniform-loop checker can certify
    noninjectivity of the saturated letter 18. -/
theorem valid18_false (u : Trial) : valid 18 u = false := by
  have hc := check18_false (u.start 18) u.path rfl
  simp only [valid, hc, Bool.and_false]

#print axioms loop18_emits18
#print axioms check18_false
#print axioms valid18_false
end Fusion196.Loops.Letter18Obstruction
