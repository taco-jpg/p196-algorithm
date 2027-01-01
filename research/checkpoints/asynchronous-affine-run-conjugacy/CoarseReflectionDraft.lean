import P196.Foundations.LychrelDigitSums

/-!
SOURCE ONLY; NOT COMPILED. The original Lychrel196 definitions are unchanged.
Formal arithmetic core of the accompanying affine-run paper proof.
CoarseStep is an abstract profile relation, not an alternate decimal operation.
The extraction of CoarseStep from actual affine decimal words is the paper
argument in README.md, not yet a kernel-verified theorem.
-/

namespace AsynchronousAffineRun

theorem carry_stabilizes (q c : Nat) (hq : q ≤ 18) (hc : c ≤ 1) :
    (q + (q + c) / 10) / 10 = (q + c) / 10 := by
  omega

def StableEmit (q c d : Nat) : Prop :=
  c ≤ 1 ∧ (q + c) / 10 = c ∧ d = (q + c) % 10

theorem unequal_stable_emits (q l h u v : Nat)
    (hl : StableEmit q l u) (hh : StableEmit q h v) (hne : u ≠ v) :
    q = 9 ∧ ((u = 0 ∧ v = 9) ∨ (u = 9 ∧ v = 0)) := by
  rcases hl with ⟨hl, hlc, hlu⟩
  rcases hh with ⟨hh, hhc, hhv⟩
  omega

def CoarseStep (N : Nat) (x y : Nat → Nat) : Prop :=
  ∀ i, i < N → ∃ l h,
    StableEmit (x i + x (N - 1 - i)) l (y i) ∧
    StableEmit (x i + x (N - 1 - i)) h (y (N - 1 - i))

theorem coarse_asym_backward {N i : Nat} {x y : Nat → Nat}
    (hs : CoarseStep N x y) (hi : i < N)
    (hne : y i ≠ y (N - 1 - i)) :
    x i ≠ x (N - 1 - i) := by
  obtain ⟨l, h, hl, hh⟩ := hs i hi
  have hq := (unequal_stable_emits _ _ _ _ _ hl hh hne).1
  omega

theorem coarse_asym_backward_iter {N i : Nat} {p : Nat → Nat → Nat}
    (hs : ∀ t, CoarseStep N (p t) (p (t + 1))) (hi : i < N) :
    ∀ t, p t i ≠ p t (N - 1 - i) → p 0 i ≠ p 0 (N - 1 - i) := by
  intro t
  induction t with
  | zero => exact fun h => h
  | succ t ih =>
    intro h
    exact ih (coarse_asym_backward (hs t) hi h)

theorem coarse_sym_forward {N : Nat} {p : Nat → Nat → Nat}
    (hs : ∀ t, CoarseStep N (p t) (p (t + 1)))
    (h0 : ∀ i, i < N → p 0 i = p 0 (N - 1 - i)) :
    ∀ t i, i < N → p t i = p t (N - 1 - i) := by
  intro t i hi
  by_contra h
  exact coarse_asym_backward_iter hs hi t h (h0 i hi)

end AsynchronousAffineRun
