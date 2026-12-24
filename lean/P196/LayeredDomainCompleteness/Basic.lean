import Std

/-!
Exact pointwise completeness for a finite layered relation.

Every retained value has support in each direction. Singleton endpoint
domains therefore let every retained value occur on a complete anchored
path. This theorem concerns the given relation only: any application to a
relaxation does not establish existence in the original stronger system.
-/

namespace LayeredDomainCompleteness

set_option Elab.async false
set_option maxHeartbeats 800000

universe u

variable {α : Type u}

/-- Every retained value after the initial layer has a retained predecessor. -/
def PredecessorSupported (T : Nat) (D : Nat → α → Prop)
    (E : Nat → α → α → Prop) : Prop :=
  ∀ i, i < T → ∀ y, D (i + 1) y → ∃ x, D i x ∧ E i x y

/-- Every retained value before the final layer has a retained successor. -/
def SuccessorSupported (T : Nat) (D : Nat → α → Prop)
    (E : Nat → α → α → Prop) : Prop :=
  ∀ i, i < T → ∀ x, D i x → ∃ y, D (i + 1) y ∧ E i x y

private theorem prefix_exists (T : Nat) (D : Nat → α → Prop)
    (E : Nat → α → α → Prop) (hpred : PredecessorSupported T D E) :
    ∀ t, t ≤ T → ∀ x, D t x →
      ∃ p : Nat → α, p t = x ∧
        (∀ i, i ≤ t → D i (p i)) ∧
        (∀ i, i < t → E i (p i) (p (i + 1))) := by
  intro t
  induction t with
  | zero =>
    intro _ x hx
    refine ⟨fun _ => x, rfl, ?_, ?_⟩
    · intro i hi
      have he : i = 0 := by omega
      simpa only [he] using hx
    · intro i hi
      omega
  | succ t ih =>
    intro ht x hx
    obtain ⟨y, hy, hxy⟩ := hpred t (by omega) x hx
    obtain ⟨p, hp, hD, hE⟩ := ih (by omega) y hy
    let q : Nat → α := fun i => if i = t + 1 then x else p i
    refine ⟨q, ?_, ?_, ?_⟩
    · simp only [q, if_pos rfl]
    · intro i hi
      by_cases he : i = t + 1
      · subst i
        simpa only [q, if_pos rfl] using hx
      · have hil : i ≤ t := by omega
        simpa only [q, if_neg he] using hD i hil
    · intro i hi
      by_cases he : i = t
      · subst i
        have hn : t ≠ t + 1 := by omega
        simpa only [q, if_neg hn, if_pos rfl, hp] using hxy
      · have hil : i < t := by omega
        have hn : i ≠ t + 1 := by omega
        have hn' : i + 1 ≠ t + 1 := by omega
        simpa only [q, if_neg hn, if_neg hn'] using hE i hil

private theorem suffix_exists (T : Nat) (D : Nat → α → Prop)
    (E : Nat → α → α → Prop) (hsucc : SuccessorSupported T D E) :
    ∀ n a, a + n ≤ T → ∀ x, D a x →
      ∃ p : Nat → α, p a = x ∧
        (∀ i, a ≤ i → i ≤ a + n → D i (p i)) ∧
        (∀ i, a ≤ i → i < a + n → E i (p i) (p (i + 1))) := by
  intro n
  induction n with
  | zero =>
    intro a _ x hx
    refine ⟨fun _ => x, rfl, ?_, ?_⟩
    · intro i hlo hhi
      have he : i = a := by omega
      simpa only [he] using hx
    · intro i hlo hhi
      omega
  | succ n ih =>
    intro a ha x hx
    obtain ⟨y, hy, hxy⟩ := hsucc a (by omega) x hx
    obtain ⟨p, hp, hD, hE⟩ := ih (a + 1) (by omega) y hy
    let q : Nat → α := fun i => if i = a then x else p i
    refine ⟨q, ?_, ?_, ?_⟩
    · simp only [q, if_pos rfl]
    · intro i hlo hhi
      by_cases he : i = a
      · subst i
        simpa only [q, if_pos rfl] using hx
      · have hil : a + 1 ≤ i := by omega
        have hih : i ≤ a + 1 + n := by omega
        simpa only [q, if_neg he] using hD i hil hih
    · intro i hlo hhi
      by_cases he : i = a
      · subst i
        have hn : a + 1 ≠ a := by omega
        simpa only [q, if_pos rfl, if_neg hn, hp] using hxy
      · have hil : a + 1 ≤ i := by omega
        have hih : i < a + 1 + n := by omega
        have hn' : i + 1 ≠ a := by omega
        simpa only [q, if_neg he, if_neg hn'] using hE i hil hih

/-- Every retained value lies on a complete path with the specified equal
endpoints. The two support hypotheses are needed only on the finite interval.
The statement includes the final edge `T-1 → T`, and allows `T = 0`.
-/
theorem every_value_on_anchored_path
    (T : Nat) (D : Nat → α → Prop) (E : Nat → α → α → Prop) (root : α)
    (hzero : ∀ x, D 0 x → x = root)
    (hend : ∀ x, D T x → x = root)
    (hpred : PredecessorSupported T D E)
    (hsucc : SuccessorSupported T D E)
    (t : Nat) (ht : t ≤ T) (x : α) (hx : D t x) :
    ∃ p : Nat → α,
      p 0 = root ∧ p T = root ∧ p t = x ∧
      (∀ i, i ≤ T → D i (p i)) ∧
      (∀ i, i < T → E i (p i) (p (i + 1))) := by
  obtain ⟨p, hp, hpD, hpE⟩ := prefix_exists T D E hpred t ht x hx
  obtain ⟨s, hs, hsD, hsE⟩ := suffix_exists T D E hsucc (T - t) t
    (by omega) x hx
  let q : Nat → α := fun i => if i ≤ t then p i else s i
  have q_prefix : ∀ i, i ≤ t → q i = p i := by
    intro i hi
    simp only [q, if_pos hi]
  have q_suffix : ∀ i, t ≤ i → q i = s i := by
    intro i hi
    by_cases he : i ≤ t
    · have hi' : i = t := by omega
      subst i
      simpa only [q, if_pos (Nat.le_refl t)] using hp.trans hs.symm
    · simp only [q, if_neg he]
  have q_domain : ∀ i, i ≤ T → D i (q i) := by
    intro i hi
    by_cases hpre : i ≤ t
    · rw [q_prefix i hpre]
      exact hpD i hpre
    · rw [q_suffix i (by omega)]
      exact hsD i (by omega) (by omega)
  have q_edges : ∀ i, i < T → E i (q i) (q (i + 1)) := by
    intro i hi
    by_cases hpre : i < t
    · rw [q_prefix i (by omega), q_prefix (i + 1) (by omega)]
      exact hpE i hpre
    · rw [q_suffix i (by omega), q_suffix (i + 1) (by omega)]
      exact hsE i (by omega) (by omega)
  refine ⟨q, hzero _ (q_domain 0 (Nat.zero_le T)),
    hend _ (q_domain T (Nat.le_refl T)), ?_, q_domain, q_edges⟩
  rw [q_prefix t (Nat.le_refl t)]
  exact hp

#print axioms every_value_on_anchored_path

end LayeredDomainCompleteness
