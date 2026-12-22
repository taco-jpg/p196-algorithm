import Std

/-! Unique maximal stripping of equal symbol layers from both ends of an
arbitrary finite word. No symmetry, digit bound or numeric realization is
assumed. The algorithm is executable and its decomposition is canonical. -/

namespace PaperSignedPadding

variable {α : Type u}

def centerPad (d : α) (k : Nat) (C : List α) : List α :=
  List.replicate k d ++ C ++ List.replicate k d

def CenterReduced (d : α) (C : List α) : Prop :=
  ∀ K : List α, C ≠ d :: K ++ [d]

@[simp] theorem centerPad_zero (d : α) (C : List α) : centerPad d 0 C = C := by
  simp [centerPad]

theorem centerPad_succ (d : α) (k : Nat) (C : List α) :
    centerPad d (k + 1) C = d :: centerPad d k C ++ [d] := by
  have hr : List.replicate (k + 1) d = List.replicate k d ++ [d] := List.replicate_succ'
  calc
    centerPad d (k + 1) C = (List.replicate (k + 1) d ++ C) ++
        (List.replicate k d ++ [d]) :=
      congrArg (fun R => (List.replicate (k + 1) d ++ C) ++ R) hr
    _ = d :: centerPad d k C ++ [d] := by
      rw [List.replicate_succ]
      simp only [centerPad, List.cons_append, List.append_assoc]

theorem centerPad_add (d : α) (k l : Nat) (C : List α) :
    centerPad d k (centerPad d l C) = centerPad d (k + l) C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [centerPad_succ, ih]
    simpa only [Nat.succ_add] using (centerPad_succ d (k + l) C).symm

theorem centerPad_length (d : α) (k : Nat) (C : List α) :
    (centerPad d k C).length = 2 * k + C.length := by
  simp only [centerPad, List.length_append, List.length_replicate]
  omega

theorem centerPad_injective (d : α) (k : Nat) (C D : List α)
    (h : centerPad d k C = centerPad d k D) : C = D := by
  exact (List.append_right_inj _).mp ((List.append_left_inj _).mp h)

def centerPeel [DecidableEq α] (d : α) : List α → Option (List α)
  | [] => none
  | a :: C => if a = d then
      match C.reverse with
      | [] => none
      | b :: R => if b = d then some R.reverse else none
    else none

theorem centerPeel_boundary [DecidableEq α] (d : α) (C : List α) :
    centerPeel d (d :: C ++ [d]) = some C := by
  simp [centerPeel, List.reverse_append]

theorem centerPeel_sound [DecidableEq α] (d : α) (C K : List α)
    (h : centerPeel d C = some K) : C = d :: K ++ [d] := by
  cases C with
  | nil => simp [centerPeel] at h
  | cons a C =>
    by_cases ha : a = d
    · subst a
      cases hr : C.reverse with
      | nil => simp [centerPeel, hr] at h
      | cons b R =>
        by_cases hb : b = d
        · subst b
          have hk : R.reverse = K := by
            simpa only [centerPeel, if_pos rfl, hr, if_true, Option.some.injEq] using h
          have hc := congrArg List.reverse hr
          simp only [List.reverse_reverse, List.reverse_cons, hk] at hc
          rw [hc]
          rfl
        · simp [centerPeel, hr, hb] at h
    · simp [centerPeel, ha] at h

theorem centerPeel_eq_some [DecidableEq α] (d : α) (C K : List α) :
    centerPeel d C = some K ↔ C = d :: K ++ [d] :=
  ⟨centerPeel_sound d C K, fun h => h ▸ centerPeel_boundary d K⟩

theorem centerPeel_none_iff [DecidableEq α] (d : α) (C : List α) :
    centerPeel d C = none ↔ CenterReduced d C := by
  constructor
  · intro h K he
    rw [he, centerPeel_boundary] at h
    contradiction
  · intro h
    cases he : centerPeel d C with
    | none => rfl
    | some K => exact False.elim (h K (centerPeel_sound d C K he))

def centerStripAux [DecidableEq α] (d : α) : Nat → List α → Nat × List α
  | 0, C => (0, C)
  | fuel + 1, C =>
      match centerPeel d C with
      | none => (0, C)
      | some K =>
          let R := centerStripAux d fuel K
          (R.1 + 1, R.2)

def centerStrip [DecidableEq α] (d : α) (C : List α) : Nat × List α :=
  centerStripAux d C.length C

def centerCount [DecidableEq α] (d : α) (C : List α) : Nat := (centerStrip d C).1
def centerCore [DecidableEq α] (d : α) (C : List α) : List α := (centerStrip d C).2

theorem centerStripAux_decomposition [DecidableEq α] (d : α) (fuel : Nat) (C : List α) :
    C = centerPad d (centerStripAux d fuel C).1 (centerStripAux d fuel C).2 := by
  induction fuel generalizing C with
  | zero => simp [centerStripAux]
  | succ fuel ih =>
    cases hp : centerPeel d C with
    | none => simp [centerStripAux, hp]
    | some K =>
      have he := centerPeel_sound d C K hp
      simp only [centerStripAux, hp, centerPad_succ]
      rw [← ih K]
      exact he

theorem centerStripAux_reduced [DecidableEq α] (d : α) (fuel : Nat) (C : List α)
    (hlen : C.length ≤ fuel) : CenterReduced d (centerStripAux d fuel C).2 := by
  induction fuel generalizing C with
  | zero =>
    have he : C = [] := List.length_eq_zero_iff.mp (by omega)
    subst C
    intro K hK
    simp [centerStripAux] at hK
  | succ fuel ih =>
    cases hp : centerPeel d C with
    | none =>
      simpa only [centerStripAux, hp] using (centerPeel_none_iff d C).mp hp
    | some K =>
      have he := centerPeel_sound d C K hp
      have hl := congrArg List.length he
      simp only [List.length_cons, List.length_append, List.length_singleton] at hl
      simpa only [centerStripAux, hp] using ih K (by omega)

theorem center_strip_spec [DecidableEq α] (d : α) (C : List α) :
    C = centerPad d (centerCount d C) (centerCore d C) ∧ CenterReduced d (centerCore d C) :=
  ⟨centerStripAux_decomposition d C.length C,
    centerStripAux_reduced d C.length C (Nat.le_refl _)⟩

theorem center_decomposition_unique (d : α) (k l : Nat) (C D : List α)
    (hC : CenterReduced d C) (hD : CenterReduced d D)
    (he : centerPad d k C = centerPad d l D) : k = l ∧ C = D := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact ⟨rfl, by simpa only [centerPad_zero] using he⟩
    | succ l =>
      have hh : C = d :: centerPad d l D ++ [d] := by
        simpa only [centerPad_zero, centerPad_succ] using he
      exact False.elim (hC _ hh)
  | succ k ih =>
    cases l with
    | zero =>
      have hh : D = d :: centerPad d k C ++ [d] := by
        simpa only [centerPad_zero, centerPad_succ] using he.symm
      exact False.elim (hD _ hh)
    | succ l =>
      simp only [centerPad_succ, List.cons_append, List.cons.injEq] at he
      have hm : centerPad d k C = centerPad d l D := (List.append_left_inj [d]).mp he.2
      have hh := ih l hm
      exact ⟨congrArg Nat.succ hh.1, hh.2⟩

theorem center_count_core_unique [DecidableEq α] (d : α) (C : List α)
    (k : Nat) (K : List α) (he : C = centerPad d k K) (hk : CenterReduced d K) :
    centerCount d C = k ∧ centerCore d C = K := by
  have hs := center_strip_spec d C
  exact center_decomposition_unique d _ k _ K hs.2 hk (hs.1.symm.trans he)

theorem center_strip_pad [DecidableEq α] (d : α) (k : Nat) (C : List α) :
    centerStrip d (centerPad d k C) = (k + centerCount d C, centerCore d C) := by
  have hs := center_strip_spec d C
  have he : centerPad d k C = centerPad d (k + centerCount d C) (centerCore d C) := by
    exact (congrArg (centerPad d k) hs.1).trans (centerPad_add d k _ _)
  have hu := center_count_core_unique d (centerPad d k C) _ _ he hs.2
  exact Prod.ext hu.1 hu.2

theorem centerCount_pad [DecidableEq α] (d : α) (k : Nat) (C : List α) :
    centerCount d (centerPad d k C) = k + centerCount d C := by
  exact congrArg Prod.fst (center_strip_pad d k C)

theorem centerCore_pad [DecidableEq α] (d : α) (k : Nat) (C : List α) :
    centerCore d (centerPad d k C) = centerCore d C := by
  have hh := congrArg (fun R : Nat × List α => R.2) (center_strip_pad d k C)
  exact hh

theorem center_strip_length [DecidableEq α] (d : α) (C : List α) :
    C.length = 2 * centerCount d C + (centerCore d C).length := by
  have hh := congrArg List.length (center_strip_spec d C).1
  simpa only [centerPad_length] using hh

theorem center_count_le_half [DecidableEq α] (d : α) (C : List α) :
    centerCount d C ≤ C.length / 2 := by
  have hh := center_strip_length d C
  omega

theorem center_core_mem [DecidableEq α] (d : α) (C : List α) (a : α)
    (ha : a ∈ centerCore d C) : a ∈ C := by
  rw [(center_strip_spec d C).1]
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ha)))

theorem center_core_preserves [DecidableEq α] (d : α) (C : List α) (P : α → Prop)
    (h : ∀ a ∈ C, P a) : ∀ a ∈ centerCore d C, P a :=
  fun a ha => h a (center_core_mem d C a ha)

theorem center_core_bounded (d : Nat) (C : List Nat) (B : Nat)
    (h : ∀ a ∈ C, a ≤ B) : ∀ a ∈ centerCore d C, a ≤ B :=
  center_core_preserves d C (fun a => a ≤ B) h

theorem center_count_maximal [DecidableEq α] (d : α) (C : List α)
    (k : Nat) (K : List α) (he : C = centerPad d k K) : k ≤ centerCount d C := by
  rw [he, centerCount_pad]
  omega

/-- Exactly the stopping alternatives in REPORT_208: an empty word, a
singleton, or a word with at least one endpoint different from d. -/
theorem center_reduced_iff_stopped [DecidableEq α] (d : α) (C : List α) :
    CenterReduced d C ↔ C.length ≤ 1 ∨
      ∃ a b K, C = a :: K ++ [b] ∧ (a ≠ d ∨ b ≠ d) := by
  constructor
  · intro h
    cases C with
    | nil => exact Or.inl (by simp)
    | cons a C =>
      cases hr : C.reverse with
      | nil =>
        have hc := congrArg List.reverse hr
        simp only [List.reverse_reverse, List.reverse_nil] at hc
        exact Or.inl (by simp [hc])
      | cons b R =>
        have hc := congrArg List.reverse hr
        simp only [List.reverse_reverse, List.reverse_cons] at hc
        have he : a :: C = a :: R.reverse ++ [b] := by rw [hc]; rfl
        refine Or.inr ⟨a, b, R.reverse, he, ?_⟩
        by_cases ha : a = d
        · subst a
          by_cases hb : b = d
          · subst b
            exact False.elim (h R.reverse he)
          · exact Or.inr hb
        · exact Or.inl ha
  · intro h K he
    rcases h with hlen | ⟨a, b, R, hC, hab⟩
    · have hh := congrArg List.length he
      simp only [List.length_append, List.length_cons, List.length_singleton] at hh
      omega
    · have hh : a :: R ++ [b] = d :: K ++ [d] := hC.symm.trans he
      have ha : a = d := (List.cons.inj hh).1
      have hh' := congrArg List.getLast? hh
      have hb : b = d := by
        change ((a :: R) ++ [b]).getLast? = ((d :: K) ++ [d]).getLast? at hh'
        simpa only [List.getLast?_concat, Option.some.injEq] using hh'
      rcases hab with hab | hab
      · exact hab ha
      · exact hab hb

theorem center_stopping_shape [DecidableEq α] (d : α) (C : List α) :
    (centerCore d C).length ≤ 1 ∨
      ∃ a b K, centerCore d C = a :: K ++ [b] ∧ (a ≠ d ∨ b ≠ d) :=
  (center_reduced_iff_stopped d (centerCore d C)).mp (center_strip_spec d C).2

theorem center_strip_reduced [DecidableEq α] (d : α) (C : List α)
    (h : CenterReduced d C) : centerCount d C = 0 ∧ centerCore d C = C :=
  center_count_core_unique d C 0 C (centerPad_zero d C).symm h

end PaperSignedPadding
