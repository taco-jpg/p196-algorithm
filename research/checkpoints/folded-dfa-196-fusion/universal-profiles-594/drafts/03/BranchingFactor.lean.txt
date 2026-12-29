import SuffixTest

/-! Every first switch has a long repeated block on the genuine row,
including when the switched row is arbitrarily longer. -/
namespace Fusion196.UniversalProfiles
open Agent107.FoldedTransducer Agent107.FoldedDFA
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
open Classical

def Contains (t x : List Nat) : Prop := ∃ p q, x = p ++ t ++ q

theorem Ends.occurs {t x : List Nat} (he : Ends t x) : Contains t x := by
  obtain ⟨p,hp⟩ := he
  exact ⟨p,[],by rw [List.append_nil]; exact hp⟩

theorem Contains.more {t x : List Nat} (hc : Contains t x) (y : List Nat) :
    Contains t (x ++ y) := by
  obtain ⟨p,q,rfl⟩ := hc
  exact ⟨p,q++y,List.append_assoc _ _ _⟩

theorem snoc_cases (x : List Nat) : x = [] ∨ ∃ p a, x = p ++ [a] := by
  cases he : x.reverse with
  | nil => exact Or.inl (by simpa using congrArg List.reverse he)
  | cons a p => exact Or.inr ⟨p.reverse,a,by simpa using congrArg List.reverse he⟩

theorem Contains.last {t x : List Nat} {a : Nat} (h : Contains t (x ++ [a]))
    (hn : ¬ Contains t x) : Ends t (x ++ [a]) := by
  obtain ⟨p,q,he⟩ := h
  rcases snoc_cases q with hq | ⟨r,b,hq⟩
  · exact ⟨p,by simpa only [hq,List.append_nil] using he⟩
  · rw [hq, ← List.append_assoc] at he
    have hr : a :: x.reverse = b :: (p ++ t ++ r).reverse := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,List.nil_append]
        using congrArg List.reverse he
    have hx : x = p ++ t ++ r := by
      simpa only [List.reverse_reverse] using congrArg List.reverse (List.cons.inj hr).2
    exact (hn ⟨p,r,hx⟩).elim

noncomputable def seen (t x : List Nat) : Nat :=
  if Contains t x then t.length else best t x

theorem seen_le (t x : List Nat) : seen t x ≤ t.length := by
  unfold seen
  split
  · exact Nat.le_refl _
  · exact (best_spec t x).1

theorem seen_iff (t x : List Nat) : seen t x = t.length ↔ Contains t x := by
  by_cases h : Contains t x
  · simp [seen,h]
  · have hne : best t x ≠ t.length := fun e => h ((best_full t x).mp e).occurs
    simp [seen,h,hne]

theorem seen_initial (t : List Nat) : seen t [] = 0 := by
  unfold seen
  split
  · rename_i h
    obtain ⟨p,q,he⟩ := h
    have hl := congrArg List.length he
    simp only [List.length_append,List.length_nil] at hl
    omega
  · exact best_empty t

theorem seen_step (t x : List Nat) (a : Nat) :
    (if seen t x = t.length then t.length else best t (t.take (seen t x) ++ [a])) =
      seen t (x ++ [a]) := by
  by_cases h : Contains t x
  · rw [if_pos ((seen_iff _ _).mpr h), (seen_iff _ _).mpr (h.more [a])]
  · have hn : seen t x ≠ t.length := fun he => h ((seen_iff _ _).mp he)
    have hs : seen t x = best t x := if_neg h
    rw [if_neg hn, hs, best_step]
    by_cases he : Contains t (x ++ [a])
    · exact ((best_full _ _).mpr (he.last h)).trans ((seen_iff _ _).mpr he).symm
    · simp only [seen, if_neg he]

variable {k : Nat}

noncomputable def finder (k : Nat) (t : List Nat) (ht : t.length < k) : DFA k where
  positive := by omega
  step q a :=
    if q.val = t.length then ⟨t.length,ht⟩ else
      ⟨best t (t.take q.val ++ [a]),Nat.lt_of_le_of_lt (best_spec _ _).1 ht⟩
  final := fun _ _ => false

theorem finder_run (t : List Nat) (ht : t.length < k) (xs : List Nat) :
    ((finder k t ht).run (finder k t ht).start xs).val = seen t xs := by
  let M := finder k t ht
  let code := fun x => (⟨seen t x,Nat.lt_of_le_of_lt (seen_le t x) ht⟩ : Fin k)
  have hr : ∀ (ys x : List Nat), (M.run (code x) ys).val = seen t (x ++ ys) := by
    intro ys
    induction ys with
    | nil => intro x; simp [code]
    | cons a ys ih =>
        intro x
        have hstep : M.step (code x) a = code (x ++ [a]) := by
          apply Fin.ext
          have he := seen_step t x a
          by_cases h : seen t x = t.length <;> simp only [M,finder,code,h,ite_true,ite_false] at he ⊢ <;> exact he
        rw [DFA.run_cons, hstep, ih]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hs : M.start = code [] := Fin.ext (seen_initial t).symm
  change (M.run M.start xs).val = seen t xs
  rw [hs, hr, List.nil_append]

theorem Same.factor {u v : Word} (h : Same k u v)
    (hu : BoundedLetters u) (hv : BoundedLetters v) (t : List Nat) (ht : t.length < k) :
    Contains t u.pairs ↔ Contains t v.pairs := by
  rw [← seen_iff, ← seen_iff, ← finder_run t ht, ← finder_run t ht v.pairs,
    ← eval_run _ _ hu, ← eval_run _ _ hv, h.1]

theorem first_difference (u v : List Nat) (hne : u ≠ v) :
    ∃ p x y, u = p ++ x ∧ v = p ++ y ∧ x.head? ≠ y.head? := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => exact (hne rfl).elim
      | cons a v => exact ⟨[],[],a::v,rfl,rfl,by simp⟩
  | cons a u ih =>
      cases v with
      | nil => exact ⟨[],a::u,[],rfl,rfl,by simp⟩
      | cons b v =>
          by_cases hab : a = b
          · subst b
            obtain ⟨p,x,y,hx,hy,hxy⟩ := ih v (fun h => hne (congrArg (List.cons a) h))
            exact ⟨a::p,x,y,by simp only [hx,List.cons_append],by simp only [hy,List.cons_append],hxy⟩
          · exact ⟨[],a::u,b::v,rfl,rfl,by simp [hab]⟩

def Branching (r : Nat) (u : List Nat) : Prop :=
  ∃ t p q x y : List Nat, t.length = r ∧ u = p ++ t ++ x ∧
    u = q ++ t ++ y ∧ x.head? ≠ y.head?

theorem Same.branching {u v : Word} (h : Same k u v) (hk : 2 ≤ k)
    (hu : BoundedLetters u) (hv : BoundedLetters v) (hne : u ≠ v) :
    Branching (k-2) u.pairs := by
  have hp : u.pairs ≠ v.pairs := by
    intro hp
    have hc := h.2
    apply hne
    cases u
    cases v
    simp only at hp hc
    rw [hp,hc]
  obtain ⟨p,x,y,hx,hy,hne'⟩ := first_difference _ _ hp
  have hl : k - 2 ≤ p.length := by
    apply Nat.le_of_not_lt
    intro ht
    have he := h.index hu hv p.length (by omega)
    rw [hx,hy,List.getElem?_append_right (Nat.le_refl _),
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at he
    exact hne' (by cases x <;> cases y <;> simpa using he)
  let b := p.length - (k-2)
  let t := p.drop b
  let r := p.take b
  have ht : t.length = k-2 := by simp only [t,List.length_drop,b]; omega
  have hr : p = r ++ t := (List.take_append_drop _ _).symm
  rw [hr] at hx hy
  cases y with
  | nil =>
      have hv' : Ends t v.pairs := ⟨r, by simpa using hy⟩
      obtain ⟨q,hq⟩ := (h.suffix hu hv t (by omega)).mpr hv'
      exact ⟨t,r,q,x,[],ht,hx,by simpa using hq,hne'⟩
  | cons a y =>
      have hv' : Contains (t ++ [a]) v.pairs :=
        ⟨r,y,by simpa [List.append_assoc] using hy⟩
      have ht' : (t ++ [a]).length < k := by simp only [List.length_append,List.length_cons,List.length_nil]; omega
      obtain ⟨q,z,hz⟩ := (h.factor hu hv _ ht').mpr hv'
      exact ⟨t,r,q,x,a::z,ht,hx,by simpa [List.append_assoc] using hz,hne'⟩

#print axioms finder_run
#print axioms Same.factor
#print axioms Same.branching
end Fusion196.UniversalProfiles
