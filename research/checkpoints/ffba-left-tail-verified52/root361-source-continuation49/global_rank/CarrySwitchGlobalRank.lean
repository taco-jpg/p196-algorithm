import P196.CarrySwitchCofinalMaximal

/-! An attained maximum number of infinite coordinates across a dependent
family of realized profiles. Different family members may have different
dimensions. The finite rank bound and nonempty realized family are explicit.
No transition, actual entry, uniform carry budget, or cycle is asserted.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchGlobalRank
open N152CarrySeparation.CarrySwitchCofinalMaximal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
universe u

/-- Count each coordinate labelled none once, including the zero-dimensional
case. Finite coordinate values do not affect this rank. -/
def infiniteRank : (d : Nat) → (Fin d → Option Nat) → Nat
  | 0, _ => 0
  | d+1, p =>
      (if p 0 = none then 1 else 0) +
        infiniteRank d (fun i => p i.succ)

theorem infiniteRank_le_dimension (d : Nat) :
    ∀ p : Fin d → Option Nat, infiniteRank d p ≤ d := by
  induction d with
  | zero =>
      intro p
      exact Nat.le_refl 0
  | succ d ih =>
      intro p
      have hTail := ih (fun i => p i.succ)
      change (if p 0 = none then 1 else 0) +
        infiniteRank d (fun i => p i.succ) ≤ d+1
      split <;> omega

theorem infiniteRank_positive_iff (d : Nat) :
    ∀ p : Fin d → Option Nat,
      0 < infiniteRank d p ↔ ∃ i, p i = none := by
  induction d with
  | zero =>
      intro p
      constructor
      · intro h
        change 0 < 0 at h
        omega
      · rintro ⟨i,hi⟩
        exact Fin.elim0 i
  | succ d ih =>
      intro p
      constructor
      · intro hRank
        by_cases hZero : p 0 = none
        · exact ⟨0,hZero⟩
        · have hTail : 0 < infiniteRank d (fun i => p i.succ) := by
            change 0 < (if p 0 = none then 1 else 0) +
              infiniteRank d (fun i => p i.succ) at hRank
            rw [if_neg hZero] at hRank
            omega
          obtain ⟨i,hi⟩ := (ih (fun i => p i.succ)).mp hTail
          exact ⟨i.succ,hi⟩
      · rintro ⟨i,hi⟩
        have hPoint : ∀ j : Fin (d+1),
            p j = none → 0 < infiniteRank (d+1) p := by
          intro j
          refine Fin.cases ?_ ?_ j
          · intro hZero
            change 0 < (if p 0 = none then 1 else 0) +
              infiniteRank d (fun i => p i.succ)
            rw [if_pos hZero] <;> omega
          · intro k hk
            have hTail : 0 < infiniteRank d (fun i => p i.succ) :=
              (ih (fun i => p i.succ)).mpr ⟨k,hk⟩
            change 0 < (if p 0 = none then 1 else 0) +
              infiniteRank d (fun i => p i.succ)
            split <;> omega
        exact hPoint i hi

/-- Mask inclusion is used only within one dimension. -/
theorem infiniteRank_mono (d : Nat) :
    ∀ p q : Fin d → Option Nat, Extends p q →
      infiniteRank d p ≤ infiniteRank d q := by
  induction d with
  | zero =>
      intro p q h
      exact Nat.le_refl 0
  | succ d ih =>
      intro p q h
      have hTail := ih (fun i => p i.succ) (fun i => q i.succ)
        (fun i hi => h i.succ hi)
      change (if p 0 = none then 1 else 0) +
          infiniteRank d (fun i => p i.succ) ≤
        (if q 0 = none then 1 else 0) +
          infiniteRank d (fun i => q i.succ)
      by_cases hZero : p 0 = none
      · rw [if_pos hZero,if_pos (h 0 hZero)] <;> omega
      · rw [if_neg hZero]
        split <;> omega

private theorem bounded_rank_maximum {α : Type u}
    (Realized : α → Prop) (rank : α → Nat)
    (hNonempty : ∃ a, Realized a) :
    ∀ N, (∀ a, Realized a → rank a ≤ N) →
      ∃ a, Realized a ∧ ∀ b, Realized b → rank b ≤ rank a := by
  classical
  intro N
  induction N with
  | zero =>
      intro hBound
      obtain ⟨a,ha⟩ := hNonempty
      refine ⟨a,ha,?_⟩
      intro b hb
      have hZero := hBound b hb
      omega
  | succ N ih =>
      intro hBound
      by_cases hTop : ∃ a, Realized a ∧ rank a = N+1
      · obtain ⟨a,ha,hRank⟩ := hTop
        refine ⟨a,ha,?_⟩
        intro b hb
        simpa only [hRank] using hBound b hb
      · apply ih
        intro a ha
        have hLe := hBound a ha
        have hNe : rank a ≠ N+1 := by
          intro hEq
          exact hTop ⟨a,ha,hEq⟩
        omega

/-- The comparison ranges over every family member and its own dimension.
Neither Extends nor a fixed label pattern restricts competing profiles. -/
theorem exists_global_rank_profile {ι : Type u}
    (d : ι → Nat) (R : ι → Nat → Nat → Prop)
    (x : (a : ι) → Nat → Fin (d a) → Nat) (N : Nat)
    (hNonempty : ∃ a, ∃ p : Fin (d a) → Option Nat,
      Profile (R a) (x a) p)
    (hBound : ∀ a (p : Fin (d a) → Option Nat),
      Profile (R a) (x a) p → infiniteRank (d a) p ≤ N) :
    ∃ a, ∃ p : Fin (d a) → Option Nat,
      Profile (R a) (x a) p ∧
      ∀ b (q : Fin (d b) → Option Nat), Profile (R b) (x b) q →
        infiniteRank (d b) q ≤ infiniteRank (d a) p := by
  let Candidate := Sigma (fun a : ι => Fin (d a) → Option Nat)
  let Realized : Candidate → Prop :=
    fun c => Profile (R c.1) (x c.1) c.2
  let rank : Candidate → Nat := fun c => infiniteRank (d c.1) c.2
  have hSome : ∃ c : Candidate, Realized c := by
    obtain ⟨a,p,hp⟩ := hNonempty
    exact ⟨⟨a,p⟩,hp⟩
  have hAll : ∀ c : Candidate, Realized c → rank c ≤ N := by
    intro c hc
    exact hBound c.1 c.2 hc
  obtain ⟨c,hc,hMax⟩ :=
    bounded_rank_maximum Realized rank hSome N hAll
  refine ⟨c.1,c.2,hc,?_⟩
  intro b q hq
  exact hMax ⟨b,q⟩ hq

/-- A global rank maximizer may also be chosen inclusion-maximal within
its own family member, using the existing maximal-profile extension. -/
theorem exists_global_maximal_profile {ι : Type u}
    (d : ι → Nat) (R : ι → Nat → Nat → Prop)
    (x : (a : ι) → Nat → Fin (d a) → Nat) (N : Nat)
    (hNonempty : ∃ a, ∃ p : Fin (d a) → Option Nat,
      Profile (R a) (x a) p)
    (hBound : ∀ a (p : Fin (d a) → Option Nat),
      Profile (R a) (x a) p → infiniteRank (d a) p ≤ N) :
    ∃ a, ∃ p : Fin (d a) → Option Nat,
      MaximalProfile (R a) (x a) p ∧
      ∀ b (q : Fin (d b) → Option Nat), Profile (R b) (x b) q →
        infiniteRank (d b) q ≤ infiniteRank (d a) p := by
  obtain ⟨a,p,hp,hGlobal⟩ :=
    exists_global_rank_profile d R x N hNonempty hBound
  obtain ⟨q,hpq,hq⟩ :=
    extend_to_maximal_profile (R a) (x a) p hp
  refine ⟨a,q,hq,?_⟩
  intro b r hr
  exact Nat.le_trans (hGlobal b r hr) (infiniteRank_mono (d a) p q hpq)

#print axioms infiniteRank_le_dimension
#print axioms infiniteRank_positive_iff
#print axioms infiniteRank_mono
#print axioms exists_global_rank_profile
#print axioms exists_global_maximal_profile
end N152CarrySeparation.CarrySwitchGlobalRank
