import Std

/-! REPORT_215 §4, equation (25): exact simultaneous suffix minima.
The moduli are arbitrary positive naturals. No decimal realization is assumed
or inferred from arithmetic feasibility. -/

namespace PaperSuffixBudgets

def leastAbove (d s : Nat) : Nat := d * (s / d + 1)

theorem leastAbove_gt (d s : Nat) (hd : 0 < d) : s < leastAbove d s := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp (show s / d < s / d + 1 by omega)
  simpa only [leastAbove, Nat.mul_comm] using h

theorem leastAbove_dvd (d s : Nat) : d ∣ leastAbove d s :=
  ⟨s / d + 1, rfl⟩

theorem leastAbove_min (d s t : Nat) (hd : 0 < d) (hst : s < t)
    (ht : d ∣ t) : leastAbove d s ≤ t := by
  obtain ⟨k, rfl⟩ := ht
  have hq : s / d < k := (Nat.div_lt_iff_lt_mul hd).mpr
    (by simpa only [Nat.mul_comm] using hst)
  exact Nat.mul_le_mul_left d (by omega)

theorem leastAbove_mono (d s t : Nat) (hd : 0 < d) (hst : s ≤ t) :
    leastAbove d s ≤ leastAbove d t :=
  leastAbove_min d s _ hd (by have := leastAbove_gt d t hd; omega)
    (leastAbove_dvd d t)

def PositiveModuli (ds : List Nat) : Prop := ∀ d ∈ ds, 0 < d

def Feasible : List Nat → List Nat → Prop
  | [], [] => True
  | d :: ds, g :: gs => 0 < g ∧ d ∣ (g + gs.sum) ∧ Feasible ds gs
  | _, _ => False

def optimalTotal : List Nat → Nat
  | [] => 0
  | d :: ds => leastAbove d (optimalTotal ds)

def optimalGains : List Nat → List Nat
  | [] => []
  | d :: ds => (optimalTotal (d :: ds) - optimalTotal ds) :: optimalGains ds

theorem positive_tail (d : Nat) (ds : List Nat) (h : PositiveModuli (d :: ds)) :
    0 < d ∧ PositiveModuli ds := by
  exact ⟨h d (by simp), fun e he => h e (by simp [he])⟩

theorem optimal_sum (ds : List Nat) (h : PositiveModuli ds) :
    (optimalGains ds).sum = optimalTotal ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      have hd := positive_tail d ds h
      have hg := leastAbove_gt d (optimalTotal ds) hd.1
      simp only [optimalGains, List.sum_cons, ih hd.2, optimalTotal]
      omega

theorem optimal_feasible (ds : List Nat) (h : PositiveModuli ds) :
    Feasible ds (optimalGains ds) := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
      have hd := positive_tail d ds h
      have hg := leastAbove_gt d (optimalTotal ds) hd.1
      change 0 < leastAbove d (optimalTotal ds) - optimalTotal ds ∧
        d ∣ (leastAbove d (optimalTotal ds) - optimalTotal ds + (optimalGains ds).sum) ∧
        Feasible ds (optimalGains ds)
      rw [optimal_sum ds hd.2]
      exact ⟨by omega, by simpa only [Nat.sub_add_cancel (by omega : optimalTotal ds ≤ leastAbove d (optimalTotal ds))]
        using leastAbove_dvd d (optimalTotal ds), ih hd.2⟩

theorem feasible_length (ds gs : List Nat) (h : Feasible ds gs) :
    gs.length = ds.length := by
  induction ds generalizing gs with
  | nil => cases gs <;> simp_all [Feasible]
  | cons d ds ih =>
      cases gs with
      | nil => exact False.elim h
      | cons g gs => simpa only [List.length_cons] using congrArg Nat.succ (ih gs h.2.2)

theorem optimal_min (ds gs : List Nat) (hd : PositiveModuli ds)
    (h : Feasible ds gs) : optimalTotal ds ≤ gs.sum := by
  induction ds generalizing gs with
  | nil => simp only [optimalTotal]; omega
  | cons d ds ih =>
      cases gs with
      | nil => exact False.elim h
      | cons g gs =>
          have hd' := positive_tail d ds hd
          have ht := ih gs hd'.2 h.2.2
          exact leastAbove_min d (optimalTotal ds) (g + gs.sum) hd'.1 (by have := h.1; omega) h.2.1

theorem feasible_drop (ds gs : List Nat) (h : Feasible ds gs) (j : Nat) :
    Feasible (ds.drop j) (gs.drop j) := by
  induction j generalizing ds gs with
  | zero => simpa using h
  | succ j ih =>
      cases ds with
      | nil =>
          cases gs with
          | nil => trivial
          | cons g gs => exact False.elim h
      | cons d ds =>
          cases gs with
          | nil => exact False.elim h
          | cons g gs => exact ih ds gs h.2.2

theorem positive_drop (ds : List Nat) (h : PositiveModuli ds) (j : Nat) :
    PositiveModuli (ds.drop j) := by
  intro d hd
  exact h d (List.mem_of_mem_drop hd)

theorem optimalGains_drop (ds : List Nat) (j : Nat) :
    (optimalGains ds).drop j = optimalGains (ds.drop j) := by
  induction ds generalizing j with
  | nil => simp [optimalGains]
  | cons d ds ih => cases j with
    | zero => rfl
    | succ j => exact ih j

/-- Every suffix of every feasible vector is bounded by the same constructed
vector, and that vector attains all the suffix lower bounds simultaneously. -/
theorem every_suffix_minimum (ds gs : List Nat) (hd : PositiveModuli ds)
    (h : Feasible ds gs) (j : Nat) :
    ((optimalGains ds).drop j).sum = optimalTotal (ds.drop j) ∧
      optimalTotal (ds.drop j) ≤ (gs.drop j).sum := by
  constructor
  · rw [optimalGains_drop, optimal_sum _ (positive_drop ds hd j)]
  · exact optimal_min _ _ (positive_drop ds hd j) (feasible_drop ds gs h j)

/-- The recursive construction is an attained minimum, not merely a bound.
It does not assert uniqueness of vectors attaining the minimum total. -/
theorem exact_minimum (ds : List Nat) (hd : PositiveModuli ds) :
    Feasible ds (optimalGains ds) ∧
      (optimalGains ds).sum = optimalTotal ds ∧
      ∀ gs, Feasible ds gs → optimalTotal ds ≤ gs.sum :=
  ⟨optimal_feasible ds hd, optimal_sum ds hd, fun gs h => optimal_min ds gs hd h⟩

end PaperSuffixBudgets

#print axioms PaperSuffixBudgets.leastAbove_min
#print axioms PaperSuffixBudgets.every_suffix_minimum
#print axioms PaperSuffixBudgets.exact_minimum
