import FirstDivergence

/-! A suffix test at exactly one more state than the pattern length.
The alphabet is the original total Nat alphabet. No reversal closure or
equality of forward and backward state counts is assumed. -/
namespace Fusion196.UniversalProfiles
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

def Ends (p x : List Nat) : Prop := ∃ z, x = z ++ p

theorem Ends.size {p x : List Nat} (h : Ends p x) : p.length ≤ x.length := by
  obtain ⟨z,rfl⟩ := h
  simp

theorem Ends.join {p x y : List Nat} (px : Ends p x) (xy : Ends x y) : Ends p y := by
  obtain ⟨a,ha⟩ := px
  obtain ⟨b,hb⟩ := xy
  exact ⟨b ++ a, by rw [hb,ha,List.append_assoc]⟩

theorem Ends.compare {p q x : List Nat} (hp : Ends p x) (hq : Ends q x)
    (h : p.length ≤ q.length) : Ends p q := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  have he := ha.symm.trans hb
  have hl := congrArg List.length he
  simp only [List.length_append] at hl
  have hab : b.length ≤ a.length := by omega
  have hd := congrArg (List.drop b.length) he
  rw [List.drop_append_of_le_length hab, List.drop_left] at hd
  exact ⟨_,hd.symm⟩

theorem Ends.eq_of_length {p x : List Nat} (hp : Ends p x) (h : p.length = x.length) :
    p = x := by
  obtain ⟨a,ha⟩ := hp
  rw [ha, List.length_append] at h
  have : a.length = 0 := by omega
  have he := List.length_eq_zero_iff.mp this
  rw [ha, he, List.nil_append]

theorem ends_snoc (p x : List Nat) (a b : Nat) :
    Ends (p ++ [a]) (x ++ [b]) ↔ Ends p x ∧ b = a := by
  constructor
  · rintro ⟨z,h⟩
    rw [← List.append_assoc] at h
    have he : b :: x.reverse = a :: (z ++ p).reverse := by
      simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append]
        using congrArg List.reverse h
    have hp := List.cons.inj he
    exact ⟨⟨z, by simpa only [List.reverse_reverse] using congrArg List.reverse hp.2⟩, hp.1⟩
  · rintro ⟨⟨z,h⟩,rfl⟩
    exact ⟨z,by rw [h,List.append_assoc]⟩

private theorem best_exists (t x : List Nat) (n : Nat) :
    ∃ r, r ≤ n ∧ Ends (t.take r) x ∧
      ∀ j, j ≤ n → Ends (t.take j) x → j ≤ r := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, ⟨x, by simp⟩, fun _ h _ => h⟩
  | succ n ih =>
      by_cases h : Ends (t.take (n+1)) x
      · exact ⟨_, Nat.le_refl _, h, fun _ hj _ => hj⟩
      · obtain ⟨r,hr,he,hmax⟩ := ih
        refine ⟨r, Nat.le_succ_of_le hr, he, ?_⟩
        intro j hj hh
        have hn : j ≠ n+1 := fun eq => h (eq ▸ hh)
        exact hmax j (by omega) hh

noncomputable def best (t x : List Nat) : Nat :=
  Classical.choose (best_exists t x t.length)

theorem best_spec (t x : List Nat) :
    best t x ≤ t.length ∧ Ends (t.take (best t x)) x ∧
      ∀ j, j ≤ t.length → Ends (t.take j) x → j ≤ best t x :=
  Classical.choose_spec (best_exists t x t.length)

theorem best_empty (t : List Nat) : best t [] = 0 := by
  obtain ⟨hb,he,_⟩ := best_spec t []
  have h := he.size
  simp only [List.length_take, List.length_nil] at h
  omega

theorem best_full (t x : List Nat) : best t x = t.length ↔ Ends t x := by
  obtain ⟨hb,he,hm⟩ := best_spec t x
  constructor
  · intro h
    simpa only [h, List.take_length] using he
  · intro h
    exact Nat.le_antisymm hb (hm t.length (Nat.le_refl _) (by simpa using h))

theorem best_step (t x : List Nat) (a : Nat) :
    best t (t.take (best t x) ++ [a]) = best t (x ++ [a]) := by
  obtain ⟨hb,he,hm⟩ := best_spec t x
  let y := t.take (best t x)
  have hle : ∀ j, j ≤ t.length →
      (Ends (t.take j) (y ++ [a]) ↔ Ends (t.take j) (x ++ [a])) := by
    intro j hj
    cases j with
    | zero =>
        exact ⟨fun _ => ⟨x ++ [a],by simp⟩,fun _ => ⟨y ++ [a],by simp⟩⟩
    | succ j =>
        have hj' : j < t.length := hj
        rw [List.take_succ_eq_append_getElem hj', ends_snoc, ends_snoc]
        refine ⟨fun h => ⟨h.1.join he, h.2⟩, fun h => ⟨h.1.compare he ?_,h.2⟩⟩
        have := hm j (by omega) h.1
        simp only [y,List.length_take]
        omega
  obtain ⟨hy,hey,hmy⟩ := best_spec t (y ++ [a])
  obtain ⟨hx,hex,hmx⟩ := best_spec t (x ++ [a])
  exact Nat.le_antisymm (hmx _ hy ((hle _ hy).mp hey)) (hmy _ hx ((hle _ hx).mpr hex))

variable {k : Nat}

noncomputable def matcher (k : Nat) (t : List Nat) (h : t.length < k) : DFA k where
  positive := by omega
  step q a := ⟨best t (t.take q.val ++ [a]),
    Nat.lt_of_le_of_lt (best_spec _ _).1 h⟩
  final := fun _ _ => false

theorem matcher_run (t : List Nat) (ht : t.length < k) (xs : List Nat) :
    ((matcher k t ht).run (matcher k t ht).start xs).val = best t xs := by
  let M := matcher k t ht
  let code := fun x => (⟨best t x, Nat.lt_of_le_of_lt (best_spec t x).1 ht⟩ : Fin k)
  have hr : ∀ (ys x : List Nat), (M.run (code x) ys).val = best t (x ++ ys) := by
    intro ys
    induction ys with
    | nil => intro x; simp [code]
    | cons a ys ih =>
        intro x
        have hstep : M.step (code x) a = code (x ++ [a]) := Fin.ext (best_step t x a)
        rw [DFA.run_cons, hstep, ih, List.append_assoc]
        rfl
  have hs : M.start = code [] := Fin.ext (best_empty t).symm
  change (M.run M.start xs).val = best t xs
  rw [hs, hr, List.nil_append]

theorem Same.suffix {u v : Word} (h : Same k u v) (hu : BoundedLetters u)
    (hv : BoundedLetters v) (t : List Nat) (ht : t.length < k) :
    Ends t u.pairs ↔ Ends t v.pairs := by
  rw [← best_full, ← best_full, ← matcher_run t ht, ← matcher_run t ht v.pairs,
    ← eval_run _ _ hu, ← eval_run _ _ hv, h.1]

theorem Same.equal_length_bound {u v : Word} (h : Same k u v) (hu : BoundedLetters u)
    (hv : BoundedLetters v) (hne : u ≠ v) (hlen : u.pairs.length = v.pairs.length) :
    2*k ≤ u.pairs.length + 2 := by
  apply Nat.le_of_not_lt
  intro hlt
  let b := k - 2
  have hp : u.pairs.take b = v.pairs.take b := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < b
    · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]
      exact h.index hu hv i (by dsimp [b] at hi; omega)
    · rw [List.getElem?_eq_none (by simp only [List.length_take]; omega),
          List.getElem?_eq_none (by simp only [List.length_take]; omega)]
  have ht : (u.pairs.drop b).length < k := by
    simp only [List.length_drop, b]
    omega
  have hx : Ends (u.pairs.drop b) v.pairs :=
    (h.suffix hu hv _ ht).mp ⟨_,(List.take_append_drop b u.pairs).symm⟩
  have hy : Ends (v.pairs.drop b) v.pairs :=
    ⟨_,(List.take_append_drop b v.pairs).symm⟩
  have hd : (u.pairs.drop b).length = (v.pairs.drop b).length := by
    simp [hlen]
  have hs := (hx.compare hy (Nat.le_of_eq hd)).eq_of_length hd
  have he : u.pairs = v.pairs := by
    calc
      u.pairs = u.pairs.take b ++ u.pairs.drop b := (List.take_append_drop _ _).symm
      _ = v.pairs.take b ++ v.pairs.drop b := by rw [hp,hs]
      _ = v.pairs := List.take_append_drop _ _
  have hc := h.2
  apply hne
  cases u
  cases v
  simp only at he hc
  rw [he,hc]

#print axioms best_step
#print axioms matcher_run
#print axioms Same.suffix
#print axioms Same.equal_length_bound
end Fusion196.UniversalProfiles
