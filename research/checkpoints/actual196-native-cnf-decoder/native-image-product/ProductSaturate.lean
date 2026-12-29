import ProductRows
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
namespace Saturate
variable {A : Type} [DecidableEq A]
def score (f : A → Bool) : List A → Nat
  | [] => 0
  | a::as => (if f a then 1 else 0) + score f as
theorem score_le (f : A → Bool) (xs : List A) : score f xs ≤ xs.length := by
  induction xs with
  | nil => simp [score]
  | cons a as ih => simp only [score,List.length_cons]; split <;> omega
theorem score_mono (f g : A → Bool) (xs : List A)
    (h : ∀ a, f a = true → g a = true) : score f xs ≤ score g xs := by
  induction xs with
  | nil => simp [score]
  | cons a as ih =>
    simp only [score]
    cases hf : f a <;> cases hg : g a <;> simp [hf,hg] <;> try omega
    have hh := h a hf
    rw [hg] at hh
    contradiction
theorem score_strict (f g : A → Bool) (xs : List A)
    (h : ∀ a, f a = true → g a = true)
    (a : A) (ha : a ∈ xs) (hf : f a = false) (hg : g a = true) : score f xs < score g xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · have hm := score_mono f g xs h
      simp [score,hf,hg]
      omega
    · have hm := ih ha
      simp only [score]
      cases hfx : f x <;> cases hgx : g x <;> simp [hfx,hgx] <;> try omega
      have hh := h x hfx
      rw [hgx] at hh
      contradiction
def advance (xs : List A) (e : A → A → Bool) (f : A → Bool) (b : A) : Bool :=
  f b || xs.any (fun a => f a && e a b)
theorem advance_mono (xs : List A) (e : A → A → Bool) (f : A → Bool) (a : A)
    (ha : f a = true) : advance xs e f a = true := by simp [advance,ha]
def flags (xs : List A) (e : A → A → Bool) (a0 : A) : Nat → A → Bool
  | 0 => fun a => decide (a = a0)
  | n+1 => advance xs e (flags xs e a0 n)
theorem flags_mono (xs : List A) (e : A → A → Bool) (a0 : A) (n : Nat) (a : A)
    (h : flags xs e a0 n a = true) : flags xs e a0 (n+1) a = true :=
  advance_mono xs e _ _ h
theorem flags_score_rises (xs : List A) (all : ∀ a, a ∈ xs) (e : A → A → Bool)
    (a0 : A) (n : Nat) (h : flags xs e a0 n ≠ flags xs e a0 (n+1)) :
      score (flags xs e a0 n) xs < score (flags xs e a0 (n+1)) xs := by
  classical
  have hne : ∃ a, flags xs e a0 n a ≠ flags xs e a0 (n+1) a := by
    apply Classical.byContradiction
    intro nh
    apply h
    funext a
    apply Classical.byContradiction
    intro hh
    exact nh ⟨a,hh⟩
  obtain ⟨a,ha⟩ := hne
  have hm := flags_mono xs e a0 n
  apply score_strict _ _ xs hm a (all a)
  · cases hf : flags xs e a0 n a with
    | false => rfl
    | true => exact False.elim (ha (hf.trans (hm a hf).symm))
  · cases hg : flags xs e a0 (n+1) a with
    | true => rfl
    | false =>
      cases hf : flags xs e a0 n a with
      | false => exact False.elim (ha (hf.trans hg.symm))
      | true => exact False.elim (Bool.false_ne_true (hg.symm.trans (hm a hf)))
theorem flags_stable (xs : List A) (all : ∀ a, a ∈ xs) (e : A → A → Bool) (a0 : A) :
    flags xs e a0 xs.length = flags xs e a0 (xs.length+1) := by
  classical
  have hg (n : Nat) (hn : flags xs e a0 n ≠ flags xs e a0 (n+1)) :
      n+1 ≤ score (flags xs e a0 (n+1)) xs := by
    induction n with
    | zero =>
      have hh := flags_score_rises xs all e a0 0 hn
      omega
    | succ n ih =>
      have hprev : flags xs e a0 n ≠ flags xs e a0 (n+1) := by
        intro eq
        apply hn
        exact congrArg (advance xs e) eq
      have hh := ih hprev
      have hr := flags_score_rises xs all e a0 (n+1) hn
      omega
  apply Classical.byContradiction
  intro h
  have h1 := hg xs.length h
  have h2 := score_le (flags xs e a0 (xs.length+1)) xs
  omega
inductive Walk (e : A → A → Bool) (a0 : A) : A → Prop
  | start : Walk e a0 a0
  | more {a b : A} : Walk e a0 a → e a b = true → Walk e a0 b
theorem flags_sound (xs : List A) (e : A → A → Bool) (a0 : A) (n : Nat) (a : A)
    (h : flags xs e a0 n a = true) : Walk e a0 a := by
  induction n generalizing a with
  | zero =>
    have he : a = a0 := of_decide_eq_true h
    subst a
    exact Walk.start
  | succ n ih =>
    change advance xs e (flags xs e a0 n) a = true at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ih a h
    · obtain ⟨b,_,hh⟩ := List.any_eq_true.mp h
      obtain ⟨hb,he⟩ := Bool.and_eq_true_iff.mp hh
      exact Walk.more (ih b hb) he
def full (xs : List A) (e : A → A → Bool) (a0 : A) : A → Bool :=
  flags xs e a0 xs.length
theorem full_closed (xs : List A) (all : ∀ a, a ∈ xs) (e : A → A → Bool) (a0 : A)
    (a b : A) (ha : full xs e a0 a = true) (he : e a b = true) : full xs e a0 b = true := by
  unfold full at *
  rw [flags_stable xs all e a0]
  change advance xs e (flags xs e a0 xs.length) b = true
  apply Bool.or_eq_true_iff.mpr
  exact Or.inr (List.any_eq_true.mpr ⟨a,all a,Bool.and_eq_true_iff.mpr ⟨ha,he⟩⟩)
theorem full_start (xs : List A) (e : A → A → Bool) (a0 : A) : full xs e a0 a0 = true := by
  unfold full
  have h (n : Nat) : flags xs e a0 n a0 = true := by
    induction n with
    | zero => simp [flags]
    | succ n ih => exact flags_mono xs e a0 n a0 ih
  exact h _
theorem full_iff (xs : List A) (all : ∀ a, a ∈ xs) (e : A → A → Bool) (a0 a : A) :
    full xs e a0 a = true ↔ Walk e a0 a := by
  refine ⟨flags_sound xs e a0 xs.length a,?_⟩
  intro h
  induction h with
  | start => exact full_start xs e a0
  | more _ he ih => exact full_closed xs all e a0 _ _ ih he
#print axioms score_le
#print axioms score_mono
#print axioms score_strict
#print axioms flags_score_rises
#print axioms flags_stable
#print axioms flags_sound
#print axioms full_closed
#print axioms full_start
#print axioms full_iff
end Saturate
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.ProductTest
