import P196.DigitCarry.RunDynamics.CarrySwitch.CofinalMaximal

/-!
Finite catalogues across all maximal infinite masks, followed by a finite
dependent family of controls. Existing maximal_profiles_finite supplies
each fixed-mask catalogue; its coordinate-bound proof is reused unchanged.
This file constructs no physical successor, predecessor, cycle, actual
low-switch bound, or P196 conclusion. SOURCE_ONLY_NOT_COMPILED.
-/
namespace N152CarrySeparation.CarrySwitchMaximalCatalogue

open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

universe u

private def masks : (d : Nat) → List (Fin d → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | d+1 => (masks d).flatMap
      (fun p => [Fin.cases false p, Fin.cases true p])

private theorem mem_masks (d : Nat) (m : Fin d → Bool) :
    m ∈ masks d := by
  induction d with
  | zero =>
      have hm : m = (fun i : Fin 0 => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      rw [hm]
      exact List.mem_cons_self
  | succ d ih =>
      let tail : Fin d → Bool := fun i => m i.succ
      have hTail : tail ∈ masks d := ih tail
      have hEta : Fin.cases (m 0) tail = m := by
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      have hHead : (Fin.cases (m 0) tail : Fin (d + 1) → Bool) ∈
          [(Fin.cases false tail : Fin (d + 1) → Bool),
           (Fin.cases true tail : Fin (d + 1) → Bool)] := by
        cases h : m 0 with
        | false => exact List.mem_cons_self
        | true => exact List.mem_cons_of_mem _ List.mem_cons_self
      change m ∈ (masks d).flatMap
        (fun p => ([Fin.cases false p, Fin.cases true p] :
          List (Fin (d + 1) → Bool)))
      exact List.mem_flatMap.mpr ⟨tail, hTail, hEta ▸ hHead⟩

/-- The catalogue covers every maximal profile, not only profiles extending
one previously selected mask. Its entries may include unrealized profiles;
the exact filtered catalogue below removes them. -/
theorem all_maximal_profiles_finite {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (hDown : Downward R) :
    ∃ profiles : List (Fin d → Option Nat),
      ∀ q, MaximalProfile R x q → q ∈ profiles := by
  classical
  have hBoxes : ∀ m : Fin d → Bool,
      ∃ profiles : List (Fin d → Option Nat),
        ∀ q, MaximalProfile R x q →
          (∀ i, q i = none ↔ m i = true) → q ∈ profiles := by
    intro m
    by_cases hSome : ∃ p : Fin d → Option Nat,
        MaximalProfile R x p ∧
          ∀ i, p i = none ↔ m i = true
    · obtain ⟨p, hp, hMask⟩ := hSome
      obtain ⟨profiles, hProfiles⟩ :=
        maximal_profiles_finite R x p hDown hp
      refine ⟨profiles, ?_⟩
      intro q hq hqMask
      apply hProfiles q hq.1
      intro i hpi
      exact (hqMask i).mpr ((hMask i).mp hpi)
    · refine ⟨[], ?_⟩
      intro q hq hqMask
      exact False.elim (hSome ⟨q, hq, hqMask⟩)
  let box : (Fin d → Bool) → List (Fin d → Option Nat) :=
    fun m => Classical.choose (hBoxes m)
  refine ⟨(masks d).flatMap box, ?_⟩
  intro q hq
  let m : Fin d → Bool := fun i => if q i = none then true else false
  have hMask : ∀ i, q i = none ↔ m i = true := by
    intro i
    by_cases hi : q i = none
    · simp [m, hi]
    · simp [m, hi]
  have hqBox : q ∈ box m :=
    Classical.choose_spec (hBoxes m) q hq hMask
  exact List.mem_flatMap.mpr ⟨m, mem_masks d m, hqBox⟩

/-- Finite controls may have different dimensions. The dependent catalogue
keeps each exact control and its own complete finite/infinite profile. -/
theorem maximal_profile_family_finite {ι : Type u}
    (controls : List ι) (d : ι → Nat)
    (R : ι → Nat → Nat → Prop)
    (x : (a : ι) → Nat → Fin (d a) → Nat)
    (hDown : ∀ a, Downward (R a)) :
    ∃ profiles : List (Sigma (fun a : ι => Fin (d a) → Option Nat)),
      ∀ a, a ∈ controls → ∀ p,
        MaximalProfile (R a) (x a) p →
          Sigma.mk a p ∈ profiles := by
  classical
  have hBoxes := fun a => all_maximal_profiles_finite (R a) (x a) (hDown a)
  let box : (a : ι) → List (Fin (d a) → Option Nat) :=
    fun a => Classical.choose (hBoxes a)
  refine ⟨controls.flatMap
    (fun a => (box a).map (fun p => Sigma.mk a p)), ?_⟩
  intro a ha p hp
  exact List.mem_flatMap.mpr
    ⟨a, ha, List.mem_map.mpr
      ⟨p, Classical.choose_spec (hBoxes a) p hp, rfl⟩⟩

/-- Exact membership, including the original control and every finite value.
No unrealized catalogue entry is promoted to a profile. -/
theorem exact_maximal_profile_catalogue {ι : Type u}
    (controls : List ι) (d : ι → Nat)
    (R : ι → Nat → Nat → Prop)
    (x : (a : ι) → Nat → Fin (d a) → Nat)
    (hDown : ∀ a, Downward (R a)) :
    ∃ profiles : List (Sigma (fun a : ι => Fin (d a) → Option Nat)),
      ∀ c, c ∈ profiles ↔
        c.1 ∈ controls ∧ MaximalProfile (R c.1) (x c.1) c.2 := by
  classical
  obtain ⟨all, hAll⟩ :=
    maximal_profile_family_finite controls d R x hDown
  let profiles := all.filter (fun c =>
    decide (c.1 ∈ controls ∧ MaximalProfile (R c.1) (x c.1) c.2))
  refine ⟨profiles, ?_⟩
  intro c
  constructor
  · intro hMem
    exact of_decide_eq_true (List.mem_filter.mp hMem).2
  · intro hc
    exact List.mem_filter.mpr
      ⟨hAll c.1 hc.1 c.2 hc.2, decide_eq_true hc⟩

#print axioms all_maximal_profiles_finite
#print axioms maximal_profile_family_finite
#print axioms exact_maximal_profile_catalogue

end N152CarrySeparation.CarrySwitchMaximalCatalogue
