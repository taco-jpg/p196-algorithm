import P196.DigitCarry.RunDynamics.CarrySwitch.CofinalProfiles

/-! Maximal simultaneous length profiles have a finite family of collars.
All profiles below belong to one downward cofinal family. No dynamical
continuity, periodicity, actual carry bound or P196 conclusion is assumed. -/
namespace N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchCofinalProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def Profile {d : Nat} (R : Nat → Nat → Prop)
    (x : Nat → Fin d → Nat) (p : Fin d → Option Nat) : Prop :=
  Live (fun K n => R K n ∧ ∀ i, coordinateMatch (p i) K (x n i))

def Extends {d : Nat} (p q : Fin d → Option Nat) : Prop :=
  ∀ i, p i = none → q i = none

def MaximalProfile {d : Nat} (R : Nat → Nat → Prop)
    (x : Nat → Fin d → Nat) (p : Fin d → Option Nat) : Prop :=
  Profile R x p ∧
    ∀ q, Profile R x q → Extends p q → Extends q p

private theorem extends_trans {d : Nat} (p q r : Fin d → Option Nat)
    (hpq : Extends p q) (hqr : Extends q r) : Extends p r := by
  intro i hi
  exact hqr i (hpq i hi)

private theorem extend_list {d : Nat} (R : Nat → Nat → Prop)
    (x : Nat → Fin d → Nat) (as : List (Fin d))
    (p₀ : Fin d → Option Nat) (h₀ : Profile R x p₀) :
    ∃ p, Profile R x p ∧ Extends p₀ p ∧
      ∀ i ∈ as, ∀ q, Profile R x q → Extends p q →
        q i = none → p i = none := by
  classical
  induction as generalizing p₀ with
  | nil =>
      refine ⟨p₀,h₀,(fun i hi => hi),?_⟩
      intro i hi
      exact False.elim (List.not_mem_nil hi)
  | cons a as ih =>
      obtain ⟨p,hp,h₀p,hMax⟩ := ih p₀ h₀
      by_cases hAdd : ∃ q, Profile R x q ∧ Extends p q ∧ q a = none
      · obtain ⟨q,hq,hpq,hqa⟩ := hAdd
        refine ⟨q,hq,extends_trans p₀ p q h₀p hpq,?_⟩
        intro i hi r hr hqr hri
        rcases List.mem_cons.mp hi with hia | hi
        · simpa only [hia] using hqa
        · have hpi : p i = none :=
            hMax i hi r hr (extends_trans p q r hpq hqr) hri
          exact hpq i hpi
      · refine ⟨p,hp,h₀p,?_⟩
        intro i hi q hq hpq hqi
        rcases List.mem_cons.mp hi with hia | hi
        · subst i
          exact False.elim (hAdd ⟨q,hq,hpq,hqi⟩)
        · exact hMax i hi q hq hpq hqi

/-- A realized profile extends to one with an inclusion-maximal infinite mask.
Every coordinate selected by the original mask is retained. -/
theorem extend_to_maximal_profile {d : Nat} (R : Nat → Nat → Prop)
    (x : Nat → Fin d → Nat) (p₀ : Fin d → Option Nat)
    (h₀ : Profile R x p₀) :
    ∃ p, Extends p₀ p ∧ MaximalProfile R x p := by
  obtain ⟨p,hp,h₀p,hMax⟩ :=
    extend_list R x (List.ofFn (fun i : Fin d => i)) p₀ h₀
  refine ⟨p,h₀p,hp,?_⟩
  intro q hq hpq i hqi
  exact hMax i (List.mem_ofFn.mpr ⟨i,rfl⟩) q hq hpq hqi

/-- Every downward cofinal family has a maximal simultaneous profile. -/
theorem exists_maximal_profile (d : Nat) (R : Nat → Nat → Prop)
    (x : Nat → Fin d → Nat) (hDown : Downward R) (hLive : Live R) :
    ∃ p, MaximalProfile R x p := by
  obtain ⟨p₀,h₀⟩ := live_vector_profile d R x hDown hLive
  obtain ⟨p,h₀p,hp⟩ := extend_to_maximal_profile R x p₀ h₀
  exact ⟨p,hp⟩

private theorem profile_forced_none {d : Nat} (R : Nat → Nat → Prop)
    (x : Nat → Fin d → Nat) (p : Fin d → Option Nat) (i : Fin d)
    (hp : Profile R x p)
    (hForced : ∀ K n, R K n → K ≤ x n i) : p i = none := by
  cases hpi : p i with
  | none => rfl
  | some a =>
      obtain ⟨n,hn,hR,hMatch⟩ := hp (a+1)
      have hFixed : x n i = a := by
        simpa only [hpi,coordinateMatch] using hMatch i
      have hLarge : a+1 ≤ x n i := hForced (a+1) n hR
      omega

/-- Across all realized profiles retaining a maximal infinite mask, every
finite value at a fixed coordinate has one uniform bound. -/
theorem maximal_profile_coordinate_bound {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (p : Fin d → Option Nat) (hDown : Downward R)
    (hp : MaximalProfile R x p) (i : Fin d) :
    ∃ B, ∀ q, Profile R x q → Extends p q →
      ∀ a, q i = some a → a ≤ B := by
  classical
  by_cases hpi : p i = none
  · refine ⟨0,?_⟩
    intro q hq hpq a hqa
    have hqi : q i = none := hpq i hpi
    rw [hqa] at hqi
    contradiction
  · apply Classical.byContradiction
    intro hNo
    have hUnbounded : ∀ K, ∃ q, Profile R x q ∧ Extends p q ∧
        ∃ a, q i = some a ∧ K < a := by
      intro K
      apply Classical.byContradiction
      intro hBad
      apply hNo
      refine ⟨K,?_⟩
      intro q hq hpq a hqa
      by_cases hLe : a ≤ K
      · exact hLe
      · have hLt : K < a := by omega
        exact False.elim (hBad ⟨q,hq,hpq,a,hqa,hLt⟩)
    let S : Nat → Nat → Prop := fun K n =>
      R K n ∧ (∀ j, p j = none → K ≤ x n j) ∧ K ≤ x n i
    have hSDown : Downward S := by
      intro A B n hAB h
      refine ⟨hDown A B n hAB h.1,?_,Nat.le_trans hAB h.2.2⟩
      intro j hj
      exact Nat.le_trans hAB (h.2.1 j hj)
    have hSLive : Live S := by
      intro K
      obtain ⟨q,hq,hpq,a,hqa,hKa⟩ := hUnbounded K
      obtain ⟨n,hn,hR,hMatch⟩ := hq K
      refine ⟨n,hn,hR,?_,?_⟩
      · intro j hj
        have hqj : q j = none := hpq j hj
        simpa only [hqj,coordinateMatch] using hMatch j
      · have hFixed : x n i = a := by
          simpa only [hqa,coordinateMatch] using hMatch i
        omega
    obtain ⟨r,hr⟩ := live_vector_profile d S x hSDown hSLive
    have hrR : Profile R x r := by
      intro K
      obtain ⟨n,hn,hS,hMatch⟩ := hr K
      exact ⟨n,hn,hS.1,hMatch⟩
    have hpr : Extends p r := by
      intro j hj
      exact profile_forced_none S x r j hr
        (fun K n h => h.2.1 j hj)
    have hri : r i = none :=
      profile_forced_none S x r i hr (fun K n h => h.2.2)
    exact hpi (hp.2 r hrR hpr i hri)

/-- The finite-coordinate bounds can be chosen jointly for the entire
finite coordinate set. The same bounds apply to every compatible profile. -/
theorem maximal_profile_bounds {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (p : Fin d → Option Nat) (hDown : Downward R)
    (hp : MaximalProfile R x p) :
    ∃ bounds : Fin d → Nat, ∀ q, Profile R x q → Extends p q →
      ∀ i a, q i = some a → a ≤ bounds i := by
  classical
  have hBounds := fun i => maximal_profile_coordinate_bound R x p hDown hp i
  let bounds : Fin d → Nat := fun i => Classical.choose (hBounds i)
  refine ⟨bounds,?_⟩
  intro q hq hpq i a hqa
  exact Classical.choose_spec (hBounds i) q hq hpq a hqa

def profileBox : (d : Nat) → (Fin d → Nat) → List (Fin d → Option Nat)
  | 0, _ => [fun i => Fin.elim0 i]
  | d+1, bounds =>
      (none :: (List.range (bounds 0+1)).map some).flatMap
        (fun o => (profileBox d (fun i => bounds i.succ)).map
          (fun p => Fin.cases o p))

private theorem mem_profileBox (d : Nat) (bounds : Fin d → Nat)
    (q : Fin d → Option Nat)
    (hq : ∀ i a, q i = some a → a ≤ bounds i) :
    q ∈ profileBox d bounds := by
  induction d with
  | zero =>
      have hq0 : q = (fun i : Fin 0 => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      rw [hq0]
      exact List.mem_cons_self
  | succ d ih =>
      have hTail : (fun i : Fin d => q i.succ) ∈
          profileBox d (fun i => bounds i.succ) :=
        ih (fun i => bounds i.succ) (fun i => q i.succ)
          (fun i a h => hq i.succ a h)
      have hHead : q 0 ∈ none :: (List.range (bounds 0+1)).map some := by
        cases ho : q 0 with
        | none => exact List.mem_cons_self
        | some a =>
            apply List.mem_cons_of_mem
            apply List.mem_map.mpr
            refine ⟨a,List.mem_range.mpr ?_,rfl⟩
            have hBound : a ≤ bounds 0 := hq 0 a ho
            omega
      have hEta : Fin.cases (q 0) (fun i : Fin d => q i.succ) = q := by
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      change q ∈ (none :: (List.range (bounds 0+1)).map some).flatMap
        (fun o => (profileBox d (fun i => bounds i.succ)).map
          (fun p => Fin.cases o p))
      exact List.mem_flatMap.mpr
        ⟨q 0,hHead,List.mem_map.mpr
          ⟨(fun i : Fin d => q i.succ),hTail,hEta⟩⟩

/-- A maximal infinite mask admits only finitely many realized profiles.
Finite coordinates and all infinite-coordinate positions are retained. -/
theorem maximal_profiles_finite {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (p : Fin d → Option Nat) (hDown : Downward R)
    (hp : MaximalProfile R x p) :
    ∃ profiles : List (Fin d → Option Nat),
      ∀ q, Profile R x q → Extends p q → q ∈ profiles := by
  obtain ⟨bounds,hBounds⟩ := maximal_profile_bounds R x p hDown hp
  refine ⟨profileBox d bounds,?_⟩
  intro q hq hpq
  exact mem_profileBox d bounds q (hBounds q hq hpq)

#print axioms extend_to_maximal_profile
#print axioms exists_maximal_profile
#print axioms maximal_profile_coordinate_bound
#print axioms maximal_profile_bounds
#print axioms maximal_profiles_finite
end N152CarrySeparation.CarrySwitchCofinalMaximal
