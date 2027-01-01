import Lean

namespace Fusion196.WideMaskClosure
universe u
variable {α : Type u}
set_option autoImplicit false

def Unbounded (len : α → Nat) (P : α → Prop) : Prop :=
  ∀ K : Nat, ∃ x, P x ∧ K ≤ len x

theorem bounded_of_not {len : α → Nat} {P : α → Prop}
    (h : ¬ Unbounded len P) : ∃ K : Nat, ∀ x, K ≤ len x → ¬ P x := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  intro K
  apply Classical.byContradiction
  intro hk
  apply hn
  refine ⟨K, ?_⟩
  intro x hx hp
  exact hk ⟨x,hp,hx⟩

theorem uniform_bound {n : Nat} (P : Fin n → Nat → Prop)
    (h : ∀ i, ∃ k : Nat, ∀ t, k ≤ t → P i t) :
    ∃ k : Nat, ∀ i t, k ≤ t → P i t := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨k0,h0⟩ := h 0
    obtain ⟨k1,h1⟩ := ih (fun i => P i.succ) (fun i => h i.succ)
    refine ⟨max k0 k1, ?_⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · intro t ht
      exact h0 t (Nat.le_trans (Nat.le_max_left _ _) ht)
    · intro j t ht
      exact h1 j t (Nat.le_trans (Nat.le_max_right _ _) ht)

variable {n : Nat}
variable (len : α → Nat) (key : α → Fin n) (A : α → Prop) (f : α → α)

def Bad (i : Fin n) : Prop :=
  Unbounded len (fun x => A x ∧ key x = i ∧ ¬ A (f x))

def Edge (i j : Fin n) : Prop :=
  Unbounded len (fun x => A x ∧ key x = i ∧ A (f x) ∧ key (f x) = j)

inductive Dead : Fin n → Prop
  | bad {i : Fin n} : Bad len key A f i → Dead i
  | pre {i j : Fin n} : Edge len key A f i j → Dead j → Dead i

theorem live_threshold :
    ∃ K : Nat, ∀ x, A x → ¬ Dead len key A f (key x) →
      K ≤ len x → A (f x) ∧ ¬ Dead len key A f (key (f x)) := by
  classical
  let P : Fin n → Nat → Prop := fun i k =>
    ∀ x, A x → key x = i → ¬ Dead len key A f i → k ≤ len x →
      A (f x) ∧ ¬ Dead len key A f (key (f x))
  have hP : ∀ i, ∃ k : Nat, ∀ t, k ≤ t → P i t := by
    intro i
    by_cases hd : Dead len key A f i
    · exact ⟨0,fun _ _ _ _ _ hl _ => False.elim (hl hd)⟩
    · have hb : ¬ Bad len key A f i := fun h => hd (.bad h)
      obtain ⟨kb,hkb⟩ := bounded_of_not hb
      let Q : Fin n → Nat → Prop := fun j k =>
        ∀ x, A x → key x = i → A (f x) → key (f x) = j →
          Dead len key A f j → k ≤ len x → False
      have hQ : ∀ j, ∃ k : Nat, ∀ t, k ≤ t → Q j t := by
        intro j
        by_cases hj : Dead len key A f j
        · have he : ¬ Edge len key A f i j := fun h => hd (.pre h hj)
          obtain ⟨ke,hke⟩ := bounded_of_not he
          refine ⟨ke,?_⟩
          intro t ht x hx hi hy hj' _ hw
          exact hke x (Nat.le_trans ht hw) ⟨hx,hi,hy,hj'⟩
        · exact ⟨0,fun _ _ _ _ _ _ _ hd' _ => hj hd'⟩
      obtain ⟨ke,hke⟩ := uniform_bound Q hQ
      refine ⟨max kb ke,?_⟩
      intro t ht x hx hi _ hw
      have hb' : A (f x) := by
        apply Classical.byContradiction
        intro hf
        exact hkb x (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) ht) hw) ⟨hx,hi,hf⟩
      refine ⟨hb',?_⟩
      intro hj
      exact hke (key (f x)) t (Nat.le_trans (Nat.le_max_right _ _) ht)
        x hx hi hb' rfl hj hw
  obtain ⟨K,hK⟩ := uniform_bound P hP
  exact ⟨K,fun x hx hD hw => hK (key x) K (Nat.le_refl _) x hx rfl hD hw⟩

def WideLanguage (K : Nat) (x : α) : Prop :=
  A x ∧ ¬ Dead len key A f (key x) ∧ K ≤ len x

theorem closed_nonempty
    (hmono : ∀ x, len x ≤ len (f x))
    (i : Fin n) (hl : ¬ Dead len key A f i)
    (hu : Unbounded len (fun x => A x ∧ key x = i)) :
    ∃ K : Nat, (∃ x, WideLanguage len key A f K x) ∧
      ∀ x, WideLanguage len key A f K x → WideLanguage len key A f K (f x) := by
  obtain ⟨K,hK⟩ := live_threshold len key A f
  obtain ⟨x,⟨hx,hi⟩,hw⟩ := hu K
  refine ⟨K,⟨x,hx,?_ ,hw⟩,?_⟩
  · simpa [hi] using hl
  · intro y hy
    obtain ⟨h1,h2⟩ := hK y hy.1 hy.2.1 hy.2.2
    exact ⟨h1,h2,Nat.le_trans hy.2.2 (hmono y)⟩

theorem threshold_selected_live (sel : Fin n → Prop) (T : Fin n → Nat)
    (hclose : ∀ x, A x ∧ sel (key x) ∧ T (key x) ≤ len x →
      A (f x) ∧ sel (key (f x)) ∧ T (key (f x)) ≤ len (f x)) :
    ∀ i, sel i → ¬ Dead len key A f i := by
  intro i hs hd
  induction hd with
  | @bad j hb =>
    obtain ⟨x,⟨hx,hj,hbad⟩,hw⟩ := hb (T j)
    have hc := hclose x ⟨hx,by simpa [hj] using hs,by simpa [hj] using hw⟩
    exact hbad hc.1
  | @pre j k he hd ih =>
    obtain ⟨x,⟨hx,hj,hy,hk⟩,hw⟩ := he (T j)
    have hc := hclose x ⟨hx,by simpa [hj] using hs,by simpa [hj] using hw⟩
    exact ih (by simpa [hk] using hc.2.1)


def trajectory (f : α → α) (x : α) : Nat → α
  | 0 => x
  | t+1 => f (trajectory f x t)

theorem selected_unbounded_of_closed
    (hgrow : ∀ x K, ∃ t : Nat, K ≤ len (trajectory f x t))
    (sel : Fin n → Prop) (T : Fin n → Nat)
    (hclose : ∀ x, A x ∧ sel (key x) ∧ T (key x) ≤ len x →
      A (f x) ∧ sel (key (f x)) ∧ T (key (f x)) ≤ len (f x))
    (x : α) (hx : A x ∧ sel (key x) ∧ T (key x) ≤ len x) :
    ∃ i : Fin n, sel i ∧ Unbounded len (fun y => A y ∧ key y = i) := by
  classical
  apply Classical.byContradiction
  intro h
  let P : Fin n → Nat → Prop := fun i k =>
    ∀ y, A y → key y = i → sel i → k ≤ len y → False
  have hP : ∀ i, ∃ k : Nat, ∀ t, k ≤ t → P i t := by
    intro i
    by_cases hs : sel i
    · have hb : ¬ Unbounded len (fun y => A y ∧ key y = i) :=
        fun hu => h ⟨i,hs,hu⟩
      obtain ⟨k,hk⟩ := bounded_of_not hb
      exact ⟨k,fun t ht y hy hi _ hw => hk y (Nat.le_trans ht hw) ⟨hy,hi⟩⟩
    · exact ⟨0,fun _ _ _ _ _ hsel _ => hs hsel⟩
  obtain ⟨K,hK⟩ := uniform_bound P hP
  have htraj : ∀ t, A (trajectory f x t) ∧ sel (key (trajectory f x t)) ∧
      T (key (trajectory f x t)) ≤ len (trajectory f x t) := by
    intro t
    induction t with
    | zero => exact hx
    | succ t ih => exact hclose (trajectory f x t) ih
  obtain ⟨t,ht⟩ := hgrow x K
  exact hK (key (trajectory f x t)) K (Nat.le_refl _) _ (htraj t).1 rfl (htraj t).2.1 ht

theorem finite_threshold_iff
    (hmono : ∀ x, len x ≤ len (f x))
    (hgrow : ∀ x K, ∃ t : Nat, K ≤ len (trajectory f x t)) :
    (∃ sel : Fin n → Prop, ∃ T : Fin n → Nat,
      (∃ x, A x ∧ sel (key x) ∧ T (key x) ≤ len x) ∧
      (∀ x, A x ∧ sel (key x) ∧ T (key x) ≤ len x →
        A (f x) ∧ sel (key (f x)) ∧ T (key (f x)) ≤ len (f x))) ↔
    ∃ i : Fin n, ¬ Dead len key A f i ∧
      Unbounded len (fun x => A x ∧ key x = i) := by
  constructor
  · rintro ⟨sel,T,⟨x,hx⟩,hc⟩
    obtain ⟨i,hs,hu⟩ := selected_unbounded_of_closed len key A f hgrow sel T hc x hx
    exact ⟨i,threshold_selected_live len key A f sel T hc i hs,hu⟩
  · rintro ⟨i,hl,hu⟩
    obtain ⟨K,hn,hc⟩ := closed_nonempty len key A f hmono i hl hu
    exact ⟨fun j => ¬ Dead len key A f j,fun _ => K,hn,hc⟩

#print axioms selected_unbounded_of_closed
#print axioms finite_threshold_iff

#print axioms bounded_of_not
#print axioms uniform_bound
#print axioms live_threshold
#print axioms closed_nonempty
#print axioms threshold_selected_live
end Fusion196.WideMaskClosure
