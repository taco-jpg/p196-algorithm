import P196.CarrySwitchCofinalMaximal

/-! Every sufficiently late/deep literal finite collar belongs to a recurrent
maximal profile with exactly the original infinite mask. Transient finite
tuples disappear uniformly. This is cofinal selection, not a dynamical edge,
periodic orbit, actual carry bound, or P196 theorem.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchRecurrentCollars
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def RecurrentCollar {d : Nat} (R : Nat → Nat → Prop)
    (x : Nat → Fin d → Nat) (p : Fin d → Option Nat) (n : Nat) : Prop :=
  ∃ q : Fin d → Option Nat, MaximalProfile R x q ∧
    Extends p q ∧ Extends q p ∧
    ∀ i, p i ≠ none → q i = some (x n i)

/-- No transient finite tuple survives arbitrarily late with every reserve
in a maximal infinite mask simultaneously arbitrarily deep. -/
theorem eventual_recurrent_collar {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (p : Fin d → Option Nat) (hDown : Downward R)
    (hp : MaximalProfile R x p) :
    ∃ H, ∀ n, H ≤ n → R H n →
      (∀ i, p i = none → H ≤ x n i) → RecurrentCollar R x p n := by
  classical
  apply Classical.byContradiction
  intro hNo
  have hBad : ∀ K, ∃ n, K ≤ n ∧ R K n ∧
      (∀ i, p i = none → K ≤ x n i) ∧ ¬ RecurrentCollar R x p n := by
    intro K
    apply Classical.byContradiction
    intro hK
    apply hNo
    refine ⟨K,?_⟩
    intro n hn hR hDeep
    apply Classical.byContradiction
    intro hRec
    exact hK ⟨n,hn,hR,hDeep,hRec⟩
  let S : Nat → Nat → Prop := fun K n =>
    R K n ∧ (∀ i, p i = none → K ≤ x n i) ∧ ¬ RecurrentCollar R x p n
  have hSDown : Downward S := by
    intro A B n hAB h
    refine ⟨hDown A B n hAB h.1,?_,h.2.2⟩
    intro i hi
    exact Nat.le_trans hAB (h.2.1 i hi)
  have hSLive : Live S := by
    intro K
    exact hBad K
  obtain ⟨q,hq⟩ := live_vector_profile d S x hSDown hSLive
  have hqR : Profile R x q := by
    intro K
    obtain ⟨n,hn,hS,hMatch⟩ := hq K
    exact ⟨n,hn,hS.1,hMatch⟩
  have hpq : Extends p q := by
    intro i hi
    cases hqi : q i with
    | none => rfl
    | some a =>
        obtain ⟨n,hn,hS,hMatch⟩ := hq (a+1)
        have hFixed : x n i = a := by
          simpa only [hqi,coordinateMatch] using hMatch i
        have hLarge : a+1 ≤ x n i := hS.2.1 i hi
        omega
  have hqp : Extends q p := hp.2 q hqR hpq
  have hqMax : MaximalProfile R x q := by
    refine ⟨hqR,?_⟩
    intro r hr hqr
    have hpr : Extends p r := fun i hi => hqr i (hpq i hi)
    have hrp : Extends r p := hp.2 r hr hpr
    exact fun i hi => hpq i (hrp i hi)
  obtain ⟨n,hn,hS,hMatch⟩ := hq 0
  apply hS.2.2
  refine ⟨q,hqMax,hpq,hqp,?_⟩
  intro i hi
  cases hqi : q i with
  | none => exact False.elim (hi (hqp i hqi))
  | some a =>
      have hFixed : x n i = a := by
        simpa only [hqi,coordinateMatch] using hMatch i
      exact congrArg some hFixed.symm

/-- The covering list contains only realized maximal profiles with the SAME
infinite mask. Every sufficiently late/deep actual finite tuple is represented
exactly; no assertion is made that every tuple in a numerical box recurs. -/
theorem finite_eventual_recurrent_collar_cover {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (p : Fin d → Option Nat) (hDown : Downward R)
    (hp : MaximalProfile R x p) :
    ∃ (profiles : List (Fin d → Option Nat)) (H : Nat),
      (∀ q, q ∈ profiles →
        MaximalProfile R x q ∧ Extends p q ∧ Extends q p) ∧
      ∀ n, H ≤ n → R H n → (∀ i, p i = none → H ≤ x n i) →
        ∃ q ∈ profiles, ∀ i, p i ≠ none → q i = some (x n i) := by
  classical
  obtain ⟨all,hAll⟩ := maximal_profiles_finite R x p hDown hp
  obtain ⟨H,hH⟩ := eventual_recurrent_collar R x p hDown hp
  let profiles := all.filter (fun q =>
    decide (MaximalProfile R x q ∧ Extends p q ∧ Extends q p))
  refine ⟨profiles,H,?_,?_⟩
  · intro q hMem
    exact of_decide_eq_true (List.mem_filter.mp hMem).2
  · intro n hn hR hDeep
    obtain ⟨q,hq,hpq,hqp,hFinite⟩ := hH n hn hR hDeep
    refine ⟨q,?_,hFinite⟩
    exact List.mem_filter.mpr
      ⟨hAll q hq.1 hpq,decide_eq_true ⟨hq,hpq,hqp⟩⟩

#print axioms eventual_recurrent_collar
#print axioms finite_eventual_recurrent_collar_cover
end N152CarrySeparation.CarrySwitchRecurrentCollars
