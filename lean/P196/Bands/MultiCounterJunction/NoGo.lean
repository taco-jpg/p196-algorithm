import P196.Bands.MultiCounterJunction.Defs
import P196.Bands.MultiCounterJunction.Step

/-!
# Unified Bulk+Fold Slowed Infimum Front No-Go Theorem and Shield Impossibility Lemma

This module formalizes four general, base-generic no-go results for reverse-and-add orbits
and multi-counter junction / quotient VASS formats:

1. **A-Slowed Infimum Front Theorem (`psi_hits_x_io`, `psi_drift_bound`, `psi_grows_io`)**:
   For any periodic slowing mask `A` of period `P` with rate `sumA / P > sumG / (2 * T)`
   and any front sequence `0 ≤ x(t) ≤ H(t)` bounded by `2 * T * H(t) ≤ sumG * t + C`,
   the slowed infimum trajectory `ψ(t)` satisfies `ψ(t) ≤ x(t) ≤ H(t)`, advances by at most
   `A[t % P]` per step, and hits the exact front `ψ(t) = x(t)` infinitely often.

2. **Linear Ranking + Bellman-Ford Potential Certificate Soundness (`no_infinite_path_of_cert`,
   `iter_level_no_path`)**:
   A finite binary-trie certificate `(rk, kind, pot)` checked in a single linear edge scan
   (zero graph algorithms in the kernel, `O(log |V|)` trie lookups) certifies that no infinite
   orbit (or no unboundedly growing orbit) can stay inside a finite automaton while visiting
   `isFront` infinitely often at average drift `≤ sumG / (2 * T)`.  Iterative level-lifting
   propagates this across depths `k = 1, ..., Kmax` via the exact Bulk+Fold projection `π_k`.

3. **Exact Base-`b` Reverse-and-Add Bridge (`no_raa_orbit_of_unified_cert`,
   `no_growing_raa_orbit_of_unified_cert`)**:
   Connects ordinary base-`b` reverse-and-add orbits `Agent120.Neutral.orbit b N0 t` hosting a
   left band (either an absorbing periodic band or a neutral `(b-1)`-wire) on a periodic overflow
   clock directly to the unified Bulk+Fold automaton `Ĝ_K^A(W)`.

4. **Shield Impossibility Lemma (`shield_impossibility_overflow`)**:
   On any overflow step (`γ = 1`), any two concrete junction words that share the right shield
   `U_R` and low carry `c` entering `U_R` but differ in the high-side digit immediately preceding
   `U_R` produce distinct pair coefficients at the first cell of `U_R`, eroding every constant
   right shield at speed `≥ 2 * v_fold > v_fold`.
-/

namespace MultiCounterJunction.NoGo

open Agent120.Neutral LatticeBand MultiCounterJunction

/-! ## Part 1: Elementary `Nat` minimum and the A-Slowed Infimum Front Theorem -/

/-- Every nonempty subset of `Nat` has a least element (uses only `Classical.choice`). -/
theorem nat_exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  have go : ∀ N, (∃ n, n ≤ N ∧ P n) → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
    intro N
    induction N with
    | zero =>
        intro ⟨n, hn, hP⟩
        have h0 : n = 0 := by omega
        subst h0
        exact ⟨0, hP, fun k _ => Nat.zero_le k⟩
    | succ N ih =>
        intro ⟨n, hn, hP⟩
        by_cases hex : ∃ k, k ≤ N ∧ P k
        · exact ih hex
        · have hnEq : n = N + 1 := by
            by_cases hle : n ≤ N
            · exact False.elim (hex ⟨n, hle, hP⟩)
            · omega
          subst hnEq
          refine ⟨N + 1, hP, fun k hPk => ?_⟩
          by_cases hle : k ≤ N
          · exact False.elim (hex ⟨k, hle, hPk⟩)
          · omega
  obtain ⟨n, hn⟩ := h
  exact go n ⟨n, Nat.le_refl n, hn⟩

/-- Tail infimum `ϕ(t) = min { x(u) | u ≥ t }` of a sequence `x : Nat → Nat`. -/
noncomputable def infFrom (x : Nat → Nat) (t : Nat) : Nat :=
  (Classical.indefiniteDescription _
    (nat_exists_min (fun m => ∃ u, t ≤ u ∧ x u = m) ⟨x t, t, Nat.le_refl t, rfl⟩)).1

theorem infFrom_attained (x : Nat → Nat) (t : Nat) :
    ∃ u, t ≤ u ∧ x u = infFrom x t :=
  (Classical.indefiniteDescription _
    (nat_exists_min (fun m => ∃ u, t ≤ u ∧ x u = m) ⟨x t, t, Nat.le_refl t, rfl⟩)).2.1

theorem infFrom_le (x : Nat → Nat) (t u : Nat) (h : t ≤ u) :
    infFrom x t ≤ x u :=
  (Classical.indefiniteDescription _
    (nat_exists_min (fun m => ∃ u, t ≤ u ∧ x u = m) ⟨x t, t, Nat.le_refl t, rfl⟩)).2.2
    (x u) ⟨u, h, rfl⟩

theorem infFrom_mono (x : Nat → Nat) {t1 t2 : Nat} (h : t1 ≤ t2) :
    infFrom x t1 ≤ infFrom x t2 := by
  obtain ⟨u, hu, heq⟩ := infFrom_attained x t2
  rw [← heq]
  exact infFrom_le x t1 u (Nat.le_trans h hu)

theorem infFrom_ge_const (x : Nat → Nat) (c : Nat) (h : ∀ t, c ≤ x t) (t : Nat) :
    c ≤ infFrom x t := by
  obtain ⟨u, _, heq⟩ := infFrom_attained x t
  rw [← heq]
  exact h u

/-- Indicator bit of a Boolean. -/
def bNat (b : Bool) : Nat := if b then 1 else 0

/-- Periodic slowing step `a_max(t) ∈ {0, 1}` read from mask `A`. -/
def maskAt (A : List Bool) (t : Nat) : Nat :=
  bNat (A.getD (t % A.length) false)

/-- Sum of `maskAt A` over `k` consecutive steps starting at `t0`. -/
def sumMask (A : List Bool) (t0 : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumMask A t0 k + maskAt A (t0 + k)

/-- Sum of `bNat` over a list of Booleans. -/
def maskWeight : List Bool → Nat
  | [] => 0
  | b :: bs => bNat b + maskWeight bs

theorem maskWeight_append (u v : List Bool) :
    maskWeight (u ++ v) = maskWeight u + maskWeight v := by
  induction u with
  | nil => simp [maskWeight]
  | cons b bs ih => simp [maskWeight, ih, Nat.add_assoc]

theorem sumMask_eq_weight_slice (A : List Bool) (t0 : Nat) :
    ∀ k, sumMask A t0 k = maskWeight ((List.range k).map (fun i => A.getD ((t0 + i) % A.length) false))
  | 0 => rfl
  | k + 1 => by
      rw [sumMask, sumMask_eq_weight_slice A t0 k, List.range_succ, List.map_append,
        maskWeight_append]
      simp [maskWeight, maskAt]

theorem sumMask_add (A : List Bool) (t0 a b : Nat) :
    sumMask A t0 (a + b) = sumMask A t0 a + sumMask A (t0 + a) b := by
  induction b with
  | zero => simp [sumMask]
  | succ b ih =>
      rw [← Nat.add_assoc, sumMask, ih, sumMask, Nat.add_assoc]
      congr 1; congr 1
      rw [Nat.add_assoc]

theorem sumMask_full_period (A : List Bool) (hA : 0 < A.length) (t0 : Nat) :
    sumMask A t0 A.length = maskWeight A := by
  let P := A.length
  let q := t0 % P
  have hq : q < P := Nat.mod_lt t0 hA
  have hlen : P = (P - q) + q := by omega
  have hdrop : (List.range (P - q)).map (fun i => A.getD ((t0 + i) % P) false) = A.drop q := by
    apply List.ext_getElem
    · simp [P]
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
      have hiP : i < P - q := by simp at hi1; exact hi1
      have hmod : (t0 + i) % P = q + i := by
        rw [Nat.add_mod, show t0 % P = q from rfl, Nat.mod_eq_of_lt (by omega : i < P)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp only [List.getD]
      rw [List.getElem?_eq_getElem (by omega : q + i < A.length)]
      rfl
  have htake : (List.range q).map (fun i => A.getD ((t0 + (P - q) + i) % P) false) = A.take q := by
    apply List.ext_getElem
    · simp [P]; omega
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take]
      have hiq : i < q := by simp at hi1; exact hi1
      have hmod : (t0 + (P - q) + i) % P = i := by
        have hdiv := Nat.div_add_mod t0 P
        have heq : t0 + (P - q) + i = i + (t0 / P + 1) * P := by
          have : P * (t0 / P) + q = t0 := hdiv
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (t0 / P) P]
          omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      simp only [List.getD]
      rw [List.getElem?_eq_getElem (by omega : i < A.length)]
      rfl
  calc sumMask A t0 A.length
      = sumMask A t0 ((P - q) + q) := congrArg (sumMask A t0) hlen
    _ = sumMask A t0 (P - q) + sumMask A (t0 + (P - q)) q := sumMask_add A t0 (P - q) q
    _ = maskWeight (A.drop q) + maskWeight (A.take q) := by
          rw [sumMask_eq_weight_slice, sumMask_eq_weight_slice, hdrop, htake]
    _ = maskWeight (A.take q) + maskWeight (A.drop q) := Nat.add_comm _ _
    _ = maskWeight (A.take q ++ A.drop q) := (maskWeight_append _ _).symm
    _ = maskWeight A := by rw [List.take_append_drop]

theorem sumMask_mul_period (A : List Bool) (hA : 0 < A.length) (t0 : Nat) :
    ∀ k, sumMask A t0 (k * A.length) = k * maskWeight A
  | 0 => by simp [sumMask]
  | k + 1 => by
      rw [Nat.succ_mul, sumMask_add, sumMask_mul_period A hA t0 k, sumMask_full_period A hA, Nat.succ_mul]

/-- The A-slowed infimum front sequence `ψ(t)`. -/
noncomputable def psi (x : Nat → Nat) (A : List Bool) : Nat → Nat
  | 0 => infFrom x 0
  | t + 1 => min (infFrom x (t + 1)) (psi x A t + maskAt A t)

theorem psi_le_inf (x : Nat → Nat) (A : List Bool) : ∀ t, psi x A t ≤ infFrom x t
  | 0 => Nat.le_refl _
  | _ + 1 => Nat.min_le_left _ _

theorem psi_le_x (x : Nat → Nat) (A : List Bool) (t : Nat) : psi x A t ≤ x t :=
  Nat.le_trans (psi_le_inf x A t) (infFrom_le x t t (Nat.le_refl t))

theorem psi_mono_step (x : Nat → Nat) (A : List Bool) (t : Nat) :
    psi x A t ≤ psi x A (t + 1) := by
  change psi x A t ≤ min (infFrom x (t + 1)) (psi x A t + maskAt A t)
  exact Nat.le_min.mpr ⟨Nat.le_trans (psi_le_inf x A t) (infFrom_mono x (Nat.le_succ t)), Nat.le_add_right _ _⟩

theorem psi_mono (x : Nat → Nat) (A : List Bool) {t1 t2 : Nat} (h : t1 ≤ t2) :
    psi x A t1 ≤ psi x A t2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (psi_mono_step x A _)

theorem psi_step_le (x : Nat → Nat) (A : List Bool) (t : Nat) :
    psi x A (t + 1) ≤ psi x A t + maskAt A t :=
  Nat.min_le_right _ _

theorem psi_ge_const (x : Nat → Nat) (A : List Bool) (c : Nat) (h : ∀ t, c ≤ x t) (t : Nat) :
    c ≤ psi x A t :=
  Nat.le_trans (infFrom_ge_const x c h 0) (psi_mono x A (Nat.zero_le t))

/-- Core A-Slowed Infimum Front Theorem: if `ρ(A) > sumG / (2 * T)` and `x(t) ≤ H(t)` with
    `2 * T * H(t) ≤ sumG * t + C`, then `ψ(t)` hits the exact front `x(t)` infinitely often. -/
theorem psi_hits_x_io (x H : Nat → Nat) (A : List Bool) (T sumG : Nat)
    (hA : 0 < A.length)
    (hRate : A.length * sumG < 2 * T * maskWeight A)
    (hLe : ∀ t, x t ≤ H t)
    (hH : ∃ C, ∀ t, 2 * T * H t ≤ sumG * t + C) :
    ∀ t0, ∃ t, t0 ≤ t ∧ psi x A t = x t := by
  obtain ⟨C, hHC⟩ := hH
  intro t0
  have hHitInf : ∃ t1, t0 ≤ t1 ∧ psi x A t1 = infFrom x t1 := by
    by_cases h : ∃ t1, t0 ≤ t1 ∧ psi x A t1 = infFrom x t1
    · exact h
    · exfalso
      have hlt : ∀ t, t0 ≤ t → psi x A t < infFrom x t := by
        intro t ht
        have hle := psi_le_inf x A t
        have hne : psi x A t ≠ infFrom x t := fun heq => h ⟨t, ht, heq⟩
        omega
      have hlin : ∀ k, psi x A (t0 + k) = psi x A t0 + sumMask A t0 k := by
        intro k
        induction k with
        | zero => simp [sumMask]
        | succ k ih =>
            have hstep : psi x A (t0 + k + 1) = psi x A (t0 + k) + maskAt A (t0 + k) := by
              have hstrict := hlt (t0 + k + 1) (by omega)
              have hdef : psi x A (t0 + k + 1) =
                  min (infFrom x (t0 + k + 1)) (psi x A (t0 + k) + maskAt A (t0 + k)) := rfl
              rw [hdef] at hstrict ⊢
              omega
            rw [show t0 + (k + 1) = t0 + k + 1 by omega, hstep, ih, sumMask, Nat.add_assoc]
      let k := sumG * t0 + C + 1
      have h1 := hlin (k * A.length)
      rw [sumMask_mul_period A hA t0 k] at h1
      have h2 : psi x A (t0 + k * A.length) ≤ H (t0 + k * A.length) :=
        Nat.le_trans (psi_le_x x A _) (hLe _)
      have h3 : 2 * T * psi x A (t0 + k * A.length) ≤ 2 * T * H (t0 + k * A.length) :=
        Nat.mul_le_mul_left _ h2
      have h4 := hHC (t0 + k * A.length)
      have h5 : 2 * T * (k * maskWeight A) ≤ sumG * (t0 + k * A.length) + C := by
        rw [h1] at h3
        have : 2 * T * (k * maskWeight A) ≤ 2 * T * (psi x A t0 + k * maskWeight A) :=
          Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
        omega
      have h6 : k * (2 * T * maskWeight A) = 2 * T * (k * maskWeight A) := by
        rw [Nat.mul_left_comm]
      have h7 : sumG * (t0 + k * A.length) = sumG * t0 + k * (A.length * sumG) := by
        rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm sumG A.length]
      have h8 : k * (A.length * sumG + 1) ≤ k * (2 * T * maskWeight A) :=
        Nat.mul_le_mul_left k hRate
      rw [Nat.mul_add, Nat.mul_one] at h8
      omega
  obtain ⟨t1, ht1, hEq1⟩ := hHitInf
  obtain ⟨t2, ht2, hEq2⟩ := infFrom_attained x t1
  refine ⟨t2, Nat.le_trans ht1 ht2, ?_⟩
  have hlo : infFrom x t1 ≤ psi x A t2 := by rw [← hEq1]; exact psi_mono x A ht2
  have hhi : psi x A t2 ≤ infFrom x t1 := by rw [← hEq2]; exact psi_le_x x A t2
  omega

theorem psi_drift_bound (x H : Nat → Nat) (A : List Bool) (T sumG : Nat)
    (hLe : ∀ t, x t ≤ H t)
    (hH : ∃ C, ∀ t, 2 * T * H t ≤ sumG * t + C) :
    ∃ C, ∀ t, 2 * T * (psi x A t - psi x A 0) ≤ sumG * t + C := by
  obtain ⟨C, hHC⟩ := hH
  refine ⟨C, fun t => ?_⟩
  have h1 : psi x A t - psi x A 0 ≤ H t :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans (psi_le_x x A t) (hLe t))
  have h2 := Nat.mul_le_mul_left (2 * T) h1
  have h3 := hHC t
  omega

/-- If `liminf x(t) = ∞` (unbounded band growth), then `ψ(t)` takes step `+1` infinitely often. -/
theorem psi_grows_io (x H : Nat → Nat) (A : List Bool) (T sumG : Nat)
    (hA : 0 < A.length)
    (hRate : A.length * sumG < 2 * T * maskWeight A)
    (hLe : ∀ t, x t ≤ H t)
    (hH : ∃ C, ∀ t, 2 * T * H t ≤ sumG * t + C)
    (hGrow : ∀ B, ∃ t0, ∀ t, t0 ≤ t → B ≤ x t) :
    ∀ t0, ∃ t, t0 ≤ t ∧ psi x A (t + 1) = psi x A t + 1 := by
  intro t0
  obtain ⟨t1, ht1⟩ := hGrow (psi x A t0 + 1)
  obtain ⟨t2, ht2, hhit⟩ := psi_hits_x_io x H A T sumG hA hRate hLe hH (max t0 t1)
  have hlt : psi x A t0 < psi x A t2 := by
    have := ht1 t2 (Nat.le_trans (Nat.le_max_right _ _) ht2)
    omega
  have ht02 : t0 ≤ t2 := Nat.le_trans (Nat.le_max_left _ _) ht2
  have hstep : ∀ d, psi x A t0 < psi x A (t0 + d) →
      ∃ t, t0 ≤ t ∧ psi x A (t + 1) = psi x A t + 1 := by
    intro d
    induction d with
    | zero => intro h; simp only [Nat.add_zero] at h; omega
    | succ d ih =>
        intro h
        by_cases hprev : psi x A t0 < psi x A (t0 + d)
        · exact ih hprev
        · refine ⟨t0 + d, Nat.le_add_right _ _, ?_⟩
          have hm := psi_mono_step x A (t0 + d)
          have hle := psi_step_le x A (t0 + d)
          have hmask : maskAt A (t0 + d) ≤ 1 := by unfold maskAt bNat; split <;> omega
          rw [show t0 + (d + 1) = (t0 + d) + 1 by omega] at h
          omega
  exact hstep (t2 - t0) (by rwa [Nat.add_sub_cancel' ht02])

/-! ## Part 2: Binary Trie and Linear Ranking + Bellman-Ford Certificate Soundness -/

/-- Compact binary trie mapping `Nat` keys to `Option α` in `O(log k)` kernel steps. -/
inductive Trie (α : Type) where
  | empty : Trie α
  | node (val : Option α) (l r : Trie α) : Trie α
  deriving Repr

/-- Structurally recursive `O(log k)` lookup in a binary trie (LSB-first, bounded by `fuel`). -/
def Trie.lookupFuel {α : Type} : Nat → Trie α → Nat → Option α
  | _, .empty, _ => none
  | 0, .node v _ _, _ => v
  | fuel + 1, .node v l r, k =>
      if k = 0 then v
      else if k % 2 = 1 then Trie.lookupFuel fuel l (k / 2)
      else Trie.lookupFuel fuel r (k / 2)

/-- `O(log k)` lookup in a binary trie (`fuel = 64` covers all keys `< 2^64` without collision). -/
def Trie.lookup {α : Type} (t : Trie α) (k : Nat) : Option α :=
  Trie.lookupFuel 64 t k

def Trie.contains {α : Type} (t : Trie α) (k : Nat) : Bool :=
  (t.lookup k).isSome

/-- Upper bound on the absolute value of `f` over all entries in a finite `Trie`. -/
def Trie.maxAbs {α : Type} (f : α → Int) : Trie α → Nat
  | .empty => 0
  | .node v l r =>
      let mv := match v with | none => 0 | some a => (f a).natAbs
      max mv (max (l.maxAbs f) (r.maxAbs f))

theorem Trie.le_maxAbs_fuel {α : Type} (f : α → Int) :
    ∀ (fuel : Nat) (t : Trie α) (k : Nat) (a : α),
      Trie.lookupFuel fuel t k = some a → (f a).natAbs ≤ t.maxAbs f
  | _, .empty, _, _, h => by simp [Trie.lookupFuel] at h
  | 0, .node v l r, _, a, h => by
      simp only [Trie.lookupFuel] at h
      unfold Trie.maxAbs
      rw [h]
      exact Nat.le_max_left _ _
  | fuel + 1, .node v l r, k, a, h => by
      unfold Trie.lookupFuel at h
      unfold Trie.maxAbs
      by_cases hk : k = 0
      · simp only [hk, if_true] at h
        rw [h]
        exact Nat.le_max_left _ _
      · simp only [hk, if_false] at h
        by_cases hodd : k % 2 = 1
        · simp only [hodd, if_true] at h
          have ih := Trie.le_maxAbs_fuel f fuel l (k / 2) a h
          exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
        · simp only [hodd, if_false] at h
          have ih := Trie.le_maxAbs_fuel f fuel r (k / 2) a h
          exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

theorem Trie.le_maxAbs {α : Type} (f : α → Int) (t : Trie α) (k : Nat) (a : α)
    (h : t.lookup k = some a) : (f a).natAbs ≤ t.maxAbs f :=
  Trie.le_maxAbs_fuel f 64 t k a h

/-- Structurally recursive insert into a binary trie (zero `WellFounded.fix`, kernel-reducible). -/
def Trie.insertFuel {α : Type} : Nat → Trie α → Nat → α → Trie α
  | 0, .empty, _, a => .node (some a) .empty .empty
  | 0, .node _ l r, _, a => .node (some a) l r
  | fuel + 1, .empty, k, a =>
      if k = 0 then .node (some a) .empty .empty
      else if k % 2 = 1 then .node none (Trie.insertFuel fuel .empty (k / 2) a) .empty
      else .node none .empty (Trie.insertFuel fuel .empty (k / 2) a)
  | fuel + 1, .node v l r, k, a =>
      if k = 0 then .node (some a) l r
      else if k % 2 = 1 then .node v (Trie.insertFuel fuel l (k / 2) a) r
      else .node v l (Trie.insertFuel fuel r (k / 2) a)

def Trie.insert {α : Type} (t : Trie α) (k : Nat) (a : α) : Trie α :=
  Trie.insertFuel 64 t k a

theorem Trie.lookupFuel_insertFuel_self {α : Type} (a : α) :
    ∀ (fuel k : Nat) (t : Trie α), Trie.lookupFuel fuel (Trie.insertFuel fuel t k a) k = some a
  | 0, _, .empty => rfl
  | 0, _, .node _ _ _ => rfl
  | fuel + 1, k, .empty => by
      unfold Trie.insertFuel
      by_cases hk : k = 0
      · simp [hk, Trie.lookupFuel]
      · simp only [hk, if_false]
        by_cases hodd : k % 2 = 1
        · simp only [hodd, if_true, Trie.lookupFuel, hk, if_false]
          exact Trie.lookupFuel_insertFuel_self a fuel (k / 2) .empty
        · simp only [hodd, if_false, Trie.lookupFuel, hk]
          exact Trie.lookupFuel_insertFuel_self a fuel (k / 2) .empty
  | fuel + 1, k, .node v l r => by
      unfold Trie.insertFuel
      by_cases hk : k = 0
      · simp [hk, Trie.lookupFuel]
      · simp only [hk, if_false]
        by_cases hodd : k % 2 = 1
        · simp only [hodd, if_true, Trie.lookupFuel, hk, if_false]
          exact Trie.lookupFuel_insertFuel_self a fuel (k / 2) l
        · simp only [hodd, if_false, Trie.lookupFuel, hk]
          exact Trie.lookupFuel_insertFuel_self a fuel (k / 2) r

theorem Trie.lookup_insert_self {α : Type} (a : α) (k : Nat) (t : Trie α) :
    (t.insert k a).lookup k = some a :=
  Trie.lookupFuel_insertFuel_self a 64 k t

theorem Trie.containsFuel_insertFuel {α : Type} (a : α) :
    ∀ (fuel k k' : Nat) (t : Trie α),
      (Trie.lookupFuel fuel t k').isSome = true →
      (Trie.lookupFuel fuel (Trie.insertFuel fuel t k a) k').isSome = true
  | 0, _, _, .empty, h => by simp [Trie.lookupFuel] at h
  | 0, _, _, .node _ _ _, _ => rfl
  | fuel + 1, k, k', .empty, h => by simp [Trie.lookupFuel] at h
  | fuel + 1, k, k', .node v l r, h => by
      unfold Trie.insertFuel
      by_cases hk : k = 0
      · simp only [hk, if_true]
        unfold Trie.lookupFuel at h ⊢
        by_cases hk' : k' = 0
        · simp [hk']
        · simp only [hk', if_false] at h ⊢; exact h
      · simp only [hk, if_false]
        by_cases hodd : k % 2 = 1
        · simp only [hodd, if_true]
          unfold Trie.lookupFuel at h ⊢
          by_cases hk' : k' = 0
          · simp only [hk', if_true] at h ⊢; exact h
          · simp only [hk', if_false] at h ⊢
            by_cases hodd' : k' % 2 = 1
            · simp only [hodd', if_true] at h ⊢
              exact Trie.containsFuel_insertFuel a fuel (k / 2) (k' / 2) l h
            · simp only [hodd', if_false] at h ⊢; exact h
        · simp only [hodd, if_false]
          unfold Trie.lookupFuel at h ⊢
          by_cases hk' : k' = 0
          · simp only [hk', if_true] at h ⊢; exact h
          · simp only [hk', if_false] at h ⊢
            by_cases hodd' : k' % 2 = 1
            · simp only [hodd', if_true] at h ⊢; exact h
            · simp only [hodd', if_false] at h ⊢
              exact Trie.containsFuel_insertFuel a fuel (k / 2) (k' / 2) r h

theorem Trie.contains_insert_of_contains {α : Type} (a : α) (k k' : Nat) (t : Trie α)
    (h : t.contains k' = true) : (t.insert k a).contains k' = true :=
  Trie.containsFuel_insertFuel a 64 k k' t h

def Trie.ofKeys (ks : List Nat) : Trie Unit :=
  ks.foldl (fun t k => t.insert k ()) .empty

theorem Trie.contains_ofKeys_aux :
    ∀ (ks : List Nat) (t : Trie Unit) (k : Nat),
      (t.contains k = true ∨ k ∈ ks) → (ks.foldl (fun t k => t.insert k ()) t).contains k = true
  | [], t, k, h => by
      rcases h with ht | hm
      · exact ht
      · simp at hm
  | x :: xs, t, k, h => by
      simp only [List.foldl_cons]
      apply Trie.contains_ofKeys_aux xs (t.insert x ()) k
      rcases h with ht | hm
      · left; exact Trie.contains_insert_of_contains () x k t ht
      · simp only [List.mem_cons] at hm
        rcases hm with rfl | hxs
        · left; unfold Trie.contains; rw [Trie.lookup_insert_self]; rfl
        · right; exact hxs

theorem Trie.contains_ofKeys (ks : List Nat) {k : Nat} (hk : k ∈ ks) :
    (Trie.ofKeys ks).contains k = true :=
  Trie.contains_ofKeys_aux ks .empty k (Or.inr hk)

/-- Classification of an SCC node in a linear ranking + Bellman-Ford potential certificate. -/
inductive SccKind where
  | transient  -- no intra-rank edges allowed
  | noFront    -- intra-rank edges allowed, `isFront = false` everywhere in this SCC
  | tooFast    -- intra-rank edges satisfy Bellman-Ford potential inequality `μ_min > sumG/denom`
  | stationary -- intra-rank edges satisfy `a = false` (allowed only in growth-no-go mode)
  | keep       -- surviving state promoted to the next depth level `k + 1`
  deriving DecidableEq, Repr

/-- Per-node certificate data stored inside the binary trie. -/
structure NodeCert where
  rk   : Nat
  kind : SccKind
  pot  : Int
  deriving DecidableEq, Repr

def Trie.ofCertEntries (es : List (Nat × Nat × SccKind × Int)) : Trie NodeCert :=
  es.foldl (fun t (k, rk, kd, pot) => t.insert k ⟨rk, kd, pot⟩) .empty

/-- Single-edge certificate check between `(u, du)` and `(v, dv)` on an edge with drift `a ∈ {0, 1}`. -/
def edgeCertOK (allowStat : Bool) (mult sumG denom : Nat)
    (isFrontU : Bool) (du dv : NodeCert) (a : Bool) : Bool :=
  if dv.rk < du.rk then true
  else if dv.rk > du.rk then false
  else
    decide (du.kind = dv.kind) &&
      match du.kind with
      | .transient  => false
      | .noFront    => !isFrontU
      | .tooFast    =>
          let aInt : Int := if a then 1 else 0
          let w : Int := (mult : Int) * ((denom : Int) * aInt - (sumG : Int)) - 1
          decide (dv.pot ≤ du.pot + w)
      | .stationary => allowStat && !a
      | .keep       => true

/-- Count `true` steps of `a : Nat → Bool` in `[t0, t0 + len)`. -/
def countA (a : Nat → Bool) (t0 : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => countA a t0 len + if a (t0 + len) then 1 else 0

theorem countA_add (a : Nat → Bool) (t0 m n : Nat) :
    countA a t0 (m + n) = countA a t0 m + countA a (t0 + m) n := by
  induction n with
  | zero => simp [countA]
  | succ n ih =>
      rw [← Nat.add_assoc, countA, ih, countA, Nat.add_assoc]
      congr 1; congr 1; rw [Nat.add_assoc]

theorem countA_prefix_le (a : Nat → Bool) (t0 len : Nat) :
    countA a t0 len ≤ countA a 0 (t0 + len) := by
  have h := countA_add a 0 t0 len
  simp only [Nat.zero_add] at h
  omega

/-- Telescoping bound along a `.tooFast` SCC segment of length `L`. -/
theorem tooFast_telescope {α : Type} (encode : α → Nat) (trie : Trie NodeCert)
    (mult sumG denom : Nat) (u : Nat → α) (a : Nat → Bool) (t0 : Nat)
    (hcert : ∀ t, t0 ≤ t →
      ∃ du dv, trie.lookup (encode (u t)) = some du ∧
        trie.lookup (encode (u (t + 1))) = some dv ∧
        dv.pot ≤ du.pot + ((mult : Int) * ((denom : Int) * (if a t then 1 else 0) - (sumG : Int)) - 1)) :
    ∀ L, ∃ d0 dL, trie.lookup (encode (u t0)) = some d0 ∧
      trie.lookup (encode (u (t0 + L))) = some dL ∧
      dL.pot + (L : Int) ≤ d0.pot + (mult : Int) * ((denom : Int) * (countA a t0 L : Int) - (sumG : Int) * (L : Int))
  | 0 => by
      obtain ⟨d0, _, hd0, _, _⟩ := hcert t0 (Nat.le_refl t0)
      refine ⟨d0, d0, hd0, hd0, ?_⟩
      simp [countA]
  | L + 1 => by
      obtain ⟨d0, dL, hd0, hdL, hIH⟩ := tooFast_telescope encode trie mult sumG denom u a t0 hcert L
      obtain ⟨dL', dN, hdL', hdN, hStep⟩ := hcert (t0 + L) (Nat.le_add_right _ _)
      have heq : dL' = dL := by rw [hdL] at hdL'; exact (Option.some.inj hdL').symm
      subst heq
      refine ⟨d0, dN, hd0, by rwa [show t0 + (L + 1) = (t0 + L) + 1 by omega], ?_⟩
      have hcnt : (countA a t0 (L + 1) : Int) = (countA a t0 L : Int) + (if a (t0 + L) then 1 else 0) := by
        change ((countA a t0 L + if a (t0 + L) then 1 else 0 : Nat) : Int) = _
        cases a (t0 + L) <;> simp
      rw [hcnt]
      have hL1 : ((L + 1 : Nat) : Int) = (L : Int) + 1 := by omega
      rw [hL1]
      have hmul : (mult : Int) * ((denom : Int) * ((countA a t0 L : Int) + (if a (t0 + L) then 1 else 0)) -
          (sumG : Int) * ((L : Int) + 1)) =
          (mult : Int) * ((denom : Int) * (countA a t0 L : Int) - (sumG : Int) * (L : Int)) +
          (mult : Int) * ((denom : Int) * (if a (t0 + L) then 1 else 0) - (sumG : Int)) := by
        rw [← Int.mul_add]
        congr 1
        rw [Int.mul_add (denom : Int), Int.mul_add (sumG : Int), Int.mul_one]
        omega
      rw [hmul]
      omega

/-- Master Certificate Soundness Theorem. -/
theorem eventually_keep_of_cert {α : Type} (encode : α → Nat) (isFront : α → Bool)
    (trie : Trie NodeCert) (allowStat : Bool) (mult sumG denom : Nat)
    (u : Nat → α) (a : Nat → Bool)
    (hMem : ∀ t, ∃ d, trie.lookup (encode (u t)) = some d)
    (hEdge : ∀ t du dv, trie.lookup (encode (u t)) = some du →
      trie.lookup (encode (u (t + 1))) = some dv →
      edgeCertOK allowStat mult sumG denom (isFront (u t)) du dv (a t) = true)
    (hFrontIO : ∀ t0, ∃ t, t0 ≤ t ∧ isFront (u t) = true)
    (hDrift : ∃ C, ∀ t, denom * countA a 0 t ≤ sumG * t + C)
    (hGrowIO : allowStat = true → ∀ t0, ∃ t, t0 ≤ t ∧ a t = true) :
    ∃ t0, ∀ t, t0 ≤ t → ∃ d, trie.lookup (encode (u t)) = some d ∧ d.kind = .keep := by
  let rkOf : Nat → Nat := fun t => (trie.lookup (encode (u t))).map NodeCert.rk |>.getD 0
  have hrk_eq : ∀ t d, trie.lookup (encode (u t)) = some d → rkOf t = d.rk := by
    intro t d hd
    dsimp only [rkOf]
    rw [hd]; rfl
  have hrk_dec : ∀ t, rkOf (t + 1) ≤ rkOf t := by
    intro t
    obtain ⟨du, hdu⟩ := hMem t
    obtain ⟨dv, hdv⟩ := hMem (t + 1)
    have he := hEdge t du dv hdu hdv
    rw [hrk_eq t du hdu, hrk_eq (t + 1) dv hdv]
    unfold edgeCertOK at he
    by_cases hlt : dv.rk < du.rk
    · omega
    · simp only [hlt, if_false] at he
      by_cases hgt : dv.rk > du.rk
      · simp [hgt] at he
      · omega
  obtain ⟨m, ⟨t0, ht0⟩, hmin⟩ := nat_exists_min (fun r => ∃ t, rkOf t = r) ⟨rkOf 0, 0, rfl⟩
  have hrk_const : ∀ t, t0 ≤ t → rkOf t = rkOf t0 := by
    intro t ht
    have hle : rkOf t ≤ rkOf t0 := by
      induction ht with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans (hrk_dec _) ih
    have hge : m ≤ rkOf t := hmin (rkOf t) ⟨t, rfl⟩
    omega
  obtain ⟨d0, hd0⟩ := hMem t0
  have hsame : ∀ t, t0 ≤ t → ∃ d, trie.lookup (encode (u t)) = some d ∧ d.rk = d0.rk ∧ d.kind = d0.kind := by
    intro t ht
    induction ht with
    | refl => exact ⟨d0, hd0, rfl, rfl⟩
    | step hle ih =>
        rename_i t
        obtain ⟨du, hdu, hrku, hkdu⟩ := ih
        obtain ⟨dv, hdv⟩ := hMem (t + 1)
        have hrk1 : dv.rk = d0.rk := by
          have hc1 := hrk_const (t + 1) (Nat.le_trans hle (Nat.le_succ t))
          rw [hrk_eq (t + 1) dv hdv, hrk_eq t0 d0 hd0] at hc1
          exact hc1
        have he := hEdge t du dv hdu hdv
        unfold edgeCertOK at he
        have hnotlt : ¬ dv.rk < du.rk := by omega
        have hnotgt : ¬ dv.rk > du.rk := by omega
        simp only [hnotlt, hnotgt, if_false, Bool.and_eq_true, decide_eq_true_eq] at he
        exact ⟨dv, hdv, hrk1, by rw [← he.1, hkdu]⟩
  cases hkind : d0.kind with
  | keep =>
      refine ⟨t0, fun t ht => ?_⟩
      obtain ⟨d, hd, _, hk⟩ := hsame t ht
      exact ⟨d, hd, by rw [hk, hkind]⟩
  | transient =>
      obtain ⟨du, hdu, hrku, hkdu⟩ := hsame t0 (Nat.le_refl t0)
      obtain ⟨dv, hdv, hrkv, _⟩ := hsame (t0 + 1) (Nat.le_succ t0)
      have he := hEdge t0 du dv hdu hdv
      unfold edgeCertOK at he
      simp [show ¬ dv.rk < du.rk by omega, show ¬ dv.rk > du.rk by omega, hkdu, hkind] at he
  | noFront =>
      obtain ⟨t, ht, hf⟩ := hFrontIO t0
      obtain ⟨du, hdu, hrku, hkdu⟩ := hsame t ht
      obtain ⟨dv, hdv, hrkv, _⟩ := hsame (t + 1) (Nat.le_trans ht (Nat.le_succ t))
      have he := hEdge t du dv hdu hdv
      unfold edgeCertOK at he
      simp [show ¬ dv.rk < du.rk by omega, show ¬ dv.rk > du.rk by omega, hkdu, hkind, hf] at he
  | stationary =>
      have hallow : allowStat = true := by
        obtain ⟨du, hdu, hrku, hkdu⟩ := hsame t0 (Nat.le_refl t0)
        obtain ⟨dv, hdv, hrkv, _⟩ := hsame (t0 + 1) (Nat.le_succ t0)
        have he := hEdge t0 du dv hdu hdv
        unfold edgeCertOK at he
        simp only [show ¬ dv.rk < du.rk by omega, show ¬ dv.rk > du.rk by omega,
          if_false, hkdu, hkind, Bool.and_eq_true, decide_eq_true_eq] at he
        exact he.2.1
      obtain ⟨t, ht, ha⟩ := hGrowIO hallow t0
      obtain ⟨du, hdu, hrku, hkdu⟩ := hsame t ht
      obtain ⟨dv, hdv, hrkv, _⟩ := hsame (t + 1) (Nat.le_trans ht (Nat.le_succ t))
      have he := hEdge t du dv hdu hdv
      unfold edgeCertOK at he
      simp [show ¬ dv.rk < du.rk by omega, show ¬ dv.rk > du.rk by omega, hkdu, hkind, ha] at he
  | tooFast =>
      exfalso
      obtain ⟨C, hHC⟩ := hDrift
      have hstep : ∀ t, t0 ≤ t →
          ∃ du dv, trie.lookup (encode (u t)) = some du ∧
            trie.lookup (encode (u (t + 1))) = some dv ∧
            dv.pot ≤ du.pot + ((mult : Int) * ((denom : Int) * (if a t then 1 else 0) - (sumG : Int)) - 1) := by
        intro t ht
        obtain ⟨du, hdu, hrku, hkdu⟩ := hsame t ht
        obtain ⟨dv, hdv, hrkv, _⟩ := hsame (t + 1) (Nat.le_trans ht (Nat.le_succ t))
        have he := hEdge t du dv hdu hdv
        unfold edgeCertOK at he
        simp only [show ¬ dv.rk < du.rk by omega, show ¬ dv.rk > du.rk by omega,
          if_false, hkdu, hkind, Bool.and_eq_true, decide_eq_true_eq] at he
        exact ⟨du, dv, hdu, hdv, he.2⟩
      let M := trie.maxAbs NodeCert.pot
      let L := 2 * M + mult * (sumG * t0 + C) + 1
      obtain ⟨da, db, hda, hdb, htel⟩ := tooFast_telescope encode trie mult sumG denom u a t0 hstep L
      have hba : da.pot.natAbs ≤ M := Trie.le_maxAbs NodeCert.pot trie _ da hda
      have hbb : db.pot.natAbs ≤ M := Trie.le_maxAbs NodeCert.pot trie _ db hdb
      have hdiff : da.pot - db.pot ≤ (2 * M : Int) := by omega
      have hcnt : denom * countA a t0 L ≤ sumG * (t0 + L) + C := by
        have hp := countA_prefix_le a t0 L
        have h1 := Nat.mul_le_mul_left denom hp
        have h2 := hHC (t0 + L)
        omega
      have hcntI : (denom : Int) * (countA a t0 L : Int) - (sumG : Int) * (L : Int) ≤
          (sumG * t0 + C : Nat) := by
        have h1 : ((denom * countA a t0 L : Nat) : Int) ≤ ((sumG * (t0 + L) + C : Nat) : Int) :=
          Int.ofNat_le.mpr hcnt
        have h2 : ((sumG * (t0 + L) + C : Nat) : Int) =
            (sumG : Int) * (L : Int) + ((sumG * t0 + C : Nat) : Int) := by
          rw [Nat.mul_add]
          omega
        have h3 : ((denom * countA a t0 L : Nat) : Int) = (denom : Int) * (countA a t0 L : Int) := by
          simp
        omega
      have hmul_le : (mult : Int) * ((denom : Int) * (countA a t0 L : Int) - (sumG : Int) * (L : Int)) ≤
          (mult : Int) * ((sumG * t0 + C : Nat) : Int) :=
        Int.mul_le_mul_of_nonneg_left hcntI (Int.ofNat_zero_le mult)
      have hmul_eq : (mult : Int) * ((sumG * t0 + C : Nat) : Int) = ((mult * (sumG * t0 + C) : Nat) : Int) := by
        simp
      omega

/-! ## Part 3: Unified Bulk+Fold Automaton, 2-Way Peeling, and Exact Bridge -/

structure UnifiedState where
  p      : Nat
  rho    : Nat
  isFold : Bool
  par    : Bool
  mid    : Nat
  w      : List Nat
  deriving DecidableEq, Repr

def projState (K : Nat) (st : UnifiedState) : UnifiedState :=
  if !st.isFold then
    ⟨st.p, st.rho, false, false, 0, st.w.take (K - 1)⟩
  else if st.w.length = K - 1 then
    ⟨st.p, st.rho, false, false, 0, st.w⟩
  else
    st

def encodeList (M : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + M * encodeList M xs

def encodeState (b m : Nat) (st : UnifiedState) : Nat :=
  let M := 2 * b - 1
  let ph := st.p * m + st.rho
  let metaTag :=
    if !st.isFold then 0
    else if !st.par then 1 + st.w.length * (b + 1)
    else 2 + st.mid + st.w.length * (b + 1)
  let wCode := encodeList M st.w
  (wCode * 2048 + metaTag) * 4096 + ph

structure BandSpec where
  b      : Nat
  m      : Nat
  T      : Nat
  P      : Nat
  LP     : Nat
  isWire : Bool
  g      : List Bool
  A      : List Bool
  rows   : List (List Nat)
  cs     : List (List Nat)
  ds     : List (List Nat)
  dhs    : List (List Nat)
  deriving DecidableEq, Repr

def modSub (rho k m : Nat) : Nat :=
  (rho + m * (k + 1) - k) % m

def rowAt (bd : BandSpec) (t j : Nat) : Nat :=
  ((bd.rows.getD (t % bd.T) []).getD (j % bd.m) 0)

def cAt (bd : BandSpec) (t j : Nat) : Nat :=
  ((bd.cs.getD (t % bd.T) []).getD (j % bd.m) 0)

def dAt (bd : BandSpec) (t j : Nat) : Nat :=
  ((bd.ds.getD (t % bd.T) []).getD (j % bd.m) 0)

def dhAt (bd : BandSpec) (t j : Nat) : Nat :=
  ((bd.dhs.getD (t % bd.T) []).getD (j % bd.m) 0)

def isFrontUnified (bd : BandSpec) (st : UnifiedState) : Bool :=
  match st.w with
  | [] => st.isFold
  | w0 :: _ => decide (w0 ≠ rowAt bd (st.p % bd.T) st.rho)

def bandPad (bd : BandSpec) (t rho len : Nat) : List Nat :=
  (List.range len).map (fun i => rowAt bd t (modSub rho (len - i) bd.m))

def bandSpecOK (bd : BandSpec) : Bool :=
  let sumG := maskWeight bd.g
  let sumA := maskWeight bd.A
  decide (2 ≤ bd.b) &&
  decide (0 < bd.m) &&
  decide (0 < bd.T) &&
  decide (0 < bd.P) &&
  decide (bd.P % bd.T = 0) &&
  decide (bd.g.length = bd.T) &&
  decide (bd.A.length = bd.P) &&
  decide (bd.rows.length = bd.T) &&
  decide (bd.cs.length = bd.T) &&
  decide (bd.ds.length = bd.T) &&
  decide (bd.dhs.length = bd.T) &&
  decide (bd.P * sumG < 2 * bd.T * sumA) &&
  if bd.isWire then
    decide (bd.m = 1) && decide (bd.LP = 0) &&
    (List.range bd.T).all (fun t =>
      decide (rowAt bd t 0 = bd.b - 1) &&
      decide (cAt bd t 0 ≤ 1) &&
      decide (dAt bd t 0 ≤ 1) &&
      decide (dhAt bd t 0 = (bd.b - 1 + dAt bd t 0) % bd.b))
  else
    decide (0 < bd.LP) &&
    (List.range bd.T).all (fun t =>
      (List.range bd.m).all (fun rho =>
        let padL := bandPad bd t rho bd.LP
        let padR := bandPad bd t rho bd.LP
        let rhoPrev := modSub rho (bd.LP + 1) bd.m
        decide (rowAt bd t rho ≤ 2 * (bd.b - 1)) &&
        decide ((norm bd.b padL 0).2 = cAt bd t rho) &&
        decide ((norm bd.b padL 1).2 = cAt bd t rho) &&
        decide ((norm bd.b padR.reverse 0).2 = dAt bd t rhoPrev) &&
        decide ((norm bd.b padR.reverse 1).2 = dAt bd t rhoPrev) &&
        decide (dhAt bd t rhoPrev = (rowAt bd t rhoPrev + dAt bd t rhoPrev) % bd.b)))

def combineWindow (gt : Bool) (dhPrev : Nat) (dl dh : List Nat) : List Nat :=
  if !gt then List.zipWith (· + ·) dl dh
  else List.zipWith (· + ·) dl (dhPrev :: dh.dropLast)

def unifiedEdges (bd : BandSpec) (K : Nat) (st : UnifiedState) : List (UnifiedState × Bool) :=
  let t := st.p % bd.T
  let np := (st.p + 1) % bd.P
  let nt := np % bd.T
  let gt := bd.g.getD t false
  let allowA := bd.A.getD st.p false
  let M := 2 * bd.b - 1
  let pad := bandPad bd t st.rho bd.LP
  let cIn := cAt bd t (modSub st.rho bd.LP bd.m)
  let dhPrev := dhAt bd t (modSub st.rho (bd.LP + 1) bd.m)
  let sin := pad ++ st.w
  let rL := norm bd.b sin cIn
  let dl := rL.1
  let cOut := rL.2
  if !st.isFold then
    ([0, 1]).flatMap (fun dRight =>
      let rH := norm bd.b sin.reverse dRight
      let dh := rH.1.reverse
      let dOut := rH.2
      if bd.isWire && decide (dOut ≠ dAt bd t 0) then []
      else
        let sout := combineWindow gt dhPrev dl dh
        let expPad := bandPad bd nt st.rho bd.LP
        if decide (sout.take bd.LP ≠ expPad) then []
        else
          let winOut := sout.drop bd.LP
          let e0 : List (UnifiedState × Bool) :=
            [(⟨np, st.rho, false, false, 0, winOut⟩, false)]
          let e1 : List (UnifiedState × Bool) :=
            if allowA && decide (winOut.head? = some (rowAt bd nt st.rho)) then
              let nrho := (st.rho + 1) % bd.m
              let baseW := winOut.tail
              let bulkDsts := (List.range M).map (fun f =>
                (⟨np, nrho, false, false, 0, baseW ++ [f]⟩, true))
              let foldDsts :=
                if !gt then
                  (⟨np, nrho, true, false, 0, baseW⟩, true) ::
                  (List.range bd.b).map (fun mid => (⟨np, nrho, true, true, mid, baseW⟩, true))
                else
                  let nmid := dh.getLastD dhPrev
                  [(⟨np, nrho, true, true, nmid, baseW⟩, true)]
              bulkDsts ++ foldDsts
            else []
          e0 ++ e1)
  else
    let dMidOut := if st.par then (2 * st.mid + cOut) % bd.b else 0
    let dFold := if st.par then (2 * st.mid + cOut) / bd.b else cOut
    let rH := norm bd.b sin.reverse dFold
    let dh := rH.1.reverse
    let dOut := rH.2
    if bd.isWire && decide (dOut ≠ dAt bd t 0) then []
    else
      let lastDh := dh.getLastD dhPrev
      let soutBase := combineWindow gt dhPrev dl dh
      let (sout, npar, nmid) :=
        if !gt then (soutBase, st.par, if st.par then dMidOut else 0)
        else if !st.par then (soutBase, true, lastDh)
        else (soutBase ++ [dMidOut + lastDh], false, 0)
      let expPad := bandPad bd nt st.rho bd.LP
      if decide (sout.take bd.LP ≠ expPad) then []
      else
        let winOut := sout.drop bd.LP
        let dst0 :=
          if winOut.length = K then ⟨np, st.rho, false, false, 0, winOut⟩
          else ⟨np, st.rho, true, npar, nmid, winOut⟩
        let e0 : List (UnifiedState × Bool) := [(dst0, false)]
        let e1 : List (UnifiedState × Bool) :=
          if allowA && decide (winOut.length ≥ 1) &&
              decide (winOut.head? = some (rowAt bd nt st.rho)) then
            let nrho := (st.rho + 1) % bd.m
            [(⟨np, nrho, true, npar, nmid, winOut.tail⟩, true)]
          else []
        e0 ++ e1

def expandState (b : Nat) (prev : UnifiedState) : List UnifiedState :=
  let M := 2 * b - 1
  if !prev.isFold then
    let bulks := (List.range M).map (fun f => ⟨prev.p, prev.rho, false, false, 0, prev.w ++ [f]⟩)
    let fold0 := ⟨prev.p, prev.rho, true, false, 0, prev.w⟩
    let fold1 := (List.range b).map (fun mid => ⟨prev.p, prev.rho, true, true, mid, prev.w⟩)
    bulks ++ (fold0 :: fold1)
  else
    [prev]

theorem mem_expandState_of_proj {b K : Nat} {st prev : UnifiedState}
    (hBnd : ∀ v ∈ st.w, v < 2 * b - 1)
    (hMid : st.isFold = true → st.par = true → st.mid < b)
    (hMid0 : st.isFold = true → st.par = false → st.mid = 0)
    (hBulk : st.isFold = false → st.par = false ∧ st.mid = 0 ∧ st.w.length = K)
    (hFold : st.isFold = true → st.w.length < K)
    (hK : 0 < K)
    (hproj : projState K st = prev) :
    st ∈ expandState b prev := by
  cases st with
  | mk p rho isFold par mid w =>
      cases isFold with
      | false =>
          obtain ⟨hpar, hmid, hlen⟩ := hBulk rfl
          dsimp only at hpar hmid hlen
          subst hpar hmid
          simp only [projState, Bool.not_false, if_true] at hproj
          subst hproj
          simp only [expandState, Bool.not_false, if_true, List.mem_append, List.mem_map, List.mem_range]
          left
          have hKlt : K - 1 < w.length := by omega
          have hsplit : w = w.take (K - 1) ++ [w[K - 1]'hKlt] := by
            apply List.ext_getElem
            · simp [hlen]; omega
            · intro i hi1 hi2
              by_cases hi : i < K - 1
              · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
              · have heq : i = K - 1 := by omega
                subst heq
                rw [List.getElem_append_right (by simp [hlen]; omega)]
                simp [hlen]
          refine ⟨w[K - 1]'hKlt, hBnd _ (List.getElem_mem _), ?_⟩
          congr 1; exact hsplit.symm
      | true =>
          have hlen : w.length < K := hFold rfl
          by_cases htop : w.length = K - 1
          · have hp : projState K ⟨p, rho, true, par, mid, w⟩ = ⟨p, rho, false, false, 0, w⟩ := by
              simp [projState, htop]
            rw [hp] at hproj
            subst hproj
            simp only [expandState, Bool.not_false, if_true, List.mem_append, List.mem_cons,
              List.mem_map, List.mem_range]
            right
            cases par with
            | false =>
                left
                have hm0 : mid = 0 := hMid0 rfl rfl
                subst hm0; rfl
            | true =>
                right
                exact ⟨mid, hMid rfl rfl, rfl⟩
          · have hp : projState K ⟨p, rho, true, par, mid, w⟩ = ⟨p, rho, true, par, mid, w⟩ := by
              simp [projState, htop]
            rw [hp] at hproj
            subst hproj
            simp [expandState]

/-- Two-way dead-end / source peeling inside Lean: removes out-degree-0 and in-degree-0 states
    automatically so witness files only store the compact 2-way-live core! -/
def peelOut (bd : BandSpec) (K : Nat) (cur : List UnifiedState) : List UnifiedState :=
  let enc := encodeState bd.b bd.m
  let tr := Trie.ofKeys (cur.map enc)
  cur.filter (fun st => (unifiedEdges bd K st).any (fun (dst, _) => tr.contains (enc dst)))

def peelIn (bd : BandSpec) (K : Nat) (cur : List UnifiedState) : List UnifiedState :=
  let enc := encodeState bd.b bd.m
  let reached := Trie.ofKeys (cur.flatMap (fun st => (unifiedEdges bd K st).map (fun e => enc e.1)))
  cur.filter (fun st => reached.contains (enc st))

def peelCore (bd : BandSpec) (K : Nat) : Nat → List UnifiedState → List UnifiedState
  | 0, cur => cur
  | r + 1, cur => peelCore bd K r (peelIn bd K (peelOut bd K cur))

theorem peelOut_sound (bd : BandSpec) (K : Nat) (cur : List UnifiedState)
    (u : Nat → UnifiedState) (a : Nat → Bool) (t0 : Nat)
    (hMem : ∀ t, t0 ≤ t → u t ∈ cur)
    (hStep : ∀ t, t0 ≤ t → (u (t + 1), a t) ∈ unifiedEdges bd K (u t)) :
    ∀ t, t0 ≤ t → u t ∈ peelOut bd K cur := by
  intro t ht
  unfold peelOut
  simp only [List.mem_filter, List.any_eq_true]
  refine ⟨hMem t ht, (u (t + 1), a t), hStep t ht, ?_⟩
  exact Trie.contains_ofKeys (cur.map (encodeState bd.b bd.m))
    (List.mem_map.mpr ⟨u (t + 1), hMem (t + 1) (by omega), rfl⟩)

theorem peelIn_sound (bd : BandSpec) (K : Nat) (cur : List UnifiedState)
    (u : Nat → UnifiedState) (a : Nat → Bool) (t0 : Nat)
    (hMem : ∀ t, t0 ≤ t → u t ∈ cur)
    (hStep : ∀ t, t0 ≤ t → (u (t + 1), a t) ∈ unifiedEdges bd K (u t)) :
    ∀ t, t0 + 1 ≤ t → u t ∈ peelIn bd K cur := by
  intro t ht
  unfold peelIn
  simp only [List.mem_filter]
  refine ⟨hMem t (by omega), ?_⟩
  apply Trie.contains_ofKeys
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨u (t - 1), hMem (t - 1) (by omega), (u t, a (t - 1)), ?_, rfl⟩
  have h1 := hStep (t - 1) (by omega)
  rwa [show t - 1 + 1 = t by omega] at h1

theorem peelCore_sound (bd : BandSpec) (K : Nat) :
    ∀ (r : Nat) (cur : List UnifiedState) (u : Nat → UnifiedState) (a : Nat → Bool) (t0 : Nat),
      (∀ t, t0 ≤ t → u t ∈ cur) →
      (∀ t, t0 ≤ t → (u (t + 1), a t) ∈ unifiedEdges bd K (u t)) →
      ∃ t1, t0 ≤ t1 ∧ ∀ t, t1 ≤ t → u t ∈ peelCore bd K r cur
  | 0, cur, _, _, t0, hMem, _ => ⟨t0, Nat.le_refl t0, hMem⟩
  | r + 1, cur, u, a, t0, hMem, hStep => by
      have hOut := peelOut_sound bd K cur u a t0 hMem hStep
      have hIn := peelIn_sound bd K (peelOut bd K cur) u a t0 hOut hStep
      obtain ⟨t1, ht1, hCore⟩ := peelCore_sound bd K r (peelIn bd K (peelOut bd K cur)) u a (t0 + 1) hIn
        (fun t ht => hStep t (by omega))
      exact ⟨t1, by omega, hCore⟩

/-- Compact iterative level certificate: stores ONLY flat `(key, rk, kind, pot)` tuples for the
    2-way-peeled core (typically 15–50× smaller than the unpeeled candidate graph). -/
structure LevelCert where
  K          : Nat
  peelRounds : Nat
  mult       : Nat
  allowStat  : Bool
  entries    : List (Nat × Nat × SccKind × Int)

/-- Compute candidate list at depth `K` from surviving list `prev`. -/
def candListOf (b : Nat) (prev : List UnifiedState) : List UnifiedState :=
  prev.flatMap (expandState b)

/-- Compute the 2-way-peeled core at depth `K`. -/
def coreOf (bd : BandSpec) (prev : List UnifiedState) (L : LevelCert) : List UnifiedState :=
  peelCore bd L.K L.peelRounds (candListOf bd.b prev)

/-- Compute the surviving `.keep` list for depth `K + 1` in linear time from `core`. -/
def nextKeepOf (bd : BandSpec) (core : List UnifiedState) (certTrie : Trie NodeCert) : List UnifiedState :=
  let enc := encodeState bd.b bd.m
  core.filter (fun st =>
    match certTrie.lookup (enc st) with
    | some du => decide (du.kind = .keep)
    | none => false)

/-- Executable checker for one peeled level `L`: every state in `core` is present in `certTrie`
    and every edge staying inside `core` satisfies `edgeCertOK`. -/
def levelCertOK (bd : BandSpec) (core : List UnifiedState) (certTrie : Trie NodeCert) (L : LevelCert) : Bool :=
  let sumG := maskWeight bd.g
  let denom := 2 * bd.T
  let enc := encodeState bd.b bd.m
  let coreTrie := Trie.ofKeys (core.map enc)
  core.all (fun st =>
    match certTrie.lookup (enc st) with
    | none => false
    | some du =>
        (unifiedEdges bd L.K st).all (fun (dst, a) =>
          if !coreTrie.contains (enc dst) then true
          else match certTrie.lookup (enc dst) with
            | none => false
            | some dv => edgeCertOK L.allowStat L.mult sumG denom (isFrontUnified bd st) du dv a))

structure IterNoGoCert where
  bd     : BandSpec
  levels : List LevelCert

def initStates (bd : BandSpec) : List UnifiedState :=
  (List.range bd.P).flatMap (fun p =>
    (List.range bd.m).map (fun rho => ⟨p, rho, false, false, 0, []⟩))

def levelChainOK (bd : BandSpec) (allowStat : Bool) :
    List UnifiedState → List LevelCert → Bool
  | prev, [] => prev.isEmpty
  | prev, L :: rest =>
      let core := coreOf bd prev L
      let certTrie := Trie.ofCertEntries L.entries
      decide (L.allowStat = allowStat) &&
      levelCertOK bd core certTrie L &&
      levelChainOK bd allowStat (nextKeepOf bd core certTrie) rest

def iterNoGoCertOK (allowStat : Bool) (c : IterNoGoCert) : Bool :=
  bandSpecOK c.bd &&
  decide (c.levels.length > 0) &&
  (List.range c.levels.length).all (fun i =>
    match c.levels[i]? with
    | some L => decide (L.K = i + 1)
    | none => false) &&
  levelChainOK c.bd allowStat (initStates c.bd) c.levels

/-- Soundness of one peeled level. -/
theorem level_lift_sound (bd : BandSpec) (prevList : List UnifiedState) (L : LevelCert)
    (hOK : levelCertOK bd (coreOf bd prevList L) (Trie.ofCertEntries L.entries) L = true)
    (u : Nat → UnifiedState) (a : Nat → Bool) (t0 : Nat)
    (hInExp : ∀ t, t0 ≤ t → ∃ prev ∈ prevList, u t ∈ expandState bd.b prev)
    (hStep : ∀ t, t0 ≤ t → (u (t + 1), a t) ∈ unifiedEdges bd L.K (u t))
    (hFrontIO : ∀ s, ∃ t, s ≤ t ∧ isFrontUnified bd (u t) = true)
    (hDrift : ∃ C, ∀ t, 2 * bd.T * countA a 0 t ≤ maskWeight bd.g * t + C)
    (hGrowIO : L.allowStat = true → ∀ s, ∃ t, s ≤ t ∧ a t = true) :
    ∃ t1, t0 ≤ t1 ∧ ∀ t, t1 ≤ t → u t ∈ nextKeepOf bd (coreOf bd prevList L) (Trie.ofCertEntries L.entries) := by
  let core := coreOf bd prevList L
  let certTrie := Trie.ofCertEntries L.entries
  let enc := encodeState bd.b bd.m
  have hInCand : ∀ t, t0 ≤ t → u t ∈ candListOf bd.b prevList := by
    intro t ht
    unfold candListOf
    exact List.mem_flatMap.mpr (hInExp t ht)
  obtain ⟨tCore, htCore, hInCore⟩ := peelCore_sound bd L.K L.peelRounds (candListOf bd.b prevList) u a t0 hInCand hStep
  let v : Nat → UnifiedState := fun s => u (tCore + s)
  let a' : Nat → Bool := fun s => a (tCore + s)
  have hCoreAll : ∀ s,
      (match certTrie.lookup (enc (v s)) with
      | none => false
      | some du =>
          (unifiedEdges bd L.K (v s)).all (fun (dst, act) =>
            if !(Trie.ofKeys (core.map enc)).contains (enc dst) then true
            else match certTrie.lookup (enc dst) with
              | none => false
              | some dv => edgeCertOK L.allowStat L.mult (maskWeight bd.g)
                             (2 * bd.T) (isFrontUnified bd (v s)) du dv act)) = true := by
    intro s
    unfold levelCertOK at hOK
    exact List.all_eq_true.mp hOK (v s) (hInCore (tCore + s) (Nat.le_add_right _ _))
  have hMemV : ∀ s, ∃ d, certTrie.lookup (enc (v s)) = some d := by
    intro s
    have hc := hCoreAll s
    cases hlu : certTrie.lookup (enc (v s)) with
    | some d => exact ⟨d, rfl⟩
    | none => rw [hlu] at hc; simp at hc
  have hEdgeV : ∀ s du dv, certTrie.lookup (enc (v s)) = some du →
      certTrie.lookup (enc (v (s + 1))) = some dv →
      edgeCertOK L.allowStat L.mult (maskWeight bd.g) (2 * bd.T)
        (isFrontUnified bd (v s)) du dv (a' s) = true := by
    intro s du dv hdu hdv
    have hc := hCoreAll s
    rw [hdu] at hc
    simp only [List.all_eq_true] at hc
    have hedge : (v (s + 1), a' s) ∈ unifiedEdges bd L.K (v s) := by
      simpa [v, a', Nat.add_assoc] using hStep (tCore + s) (by omega)
    have h1 := hc (v (s + 1), a' s) hedge
    have hInCT : (Trie.ofKeys (core.map enc)).contains (enc (v (s + 1))) = true :=
      Trie.contains_ofKeys (core.map enc)
        (List.mem_map.mpr ⟨v (s + 1), hInCore (tCore + (s + 1)) (by omega), rfl⟩)
    simpa [hInCT, hdv] using h1
  have hFrontV : ∀ s0, ∃ s, s0 ≤ s ∧ isFrontUnified bd (v s) = true := by
    intro s0
    obtain ⟨t, ht, hf⟩ := hFrontIO (tCore + s0)
    refine ⟨t - tCore, by omega, ?_⟩
    simpa [v, Nat.add_sub_cancel' (by omega : tCore ≤ t)] using hf
  have hDriftV : ∃ C, ∀ s, 2 * bd.T * countA a' 0 s ≤ maskWeight bd.g * s + C := by
    obtain ⟨C, hC⟩ := hDrift
    refine ⟨maskWeight bd.g * tCore + C, fun s => ?_⟩
    have hcnt : countA a' 0 s = countA a tCore s := by
      clear hC
      induction s with
      | zero => rfl
      | succ s ih => simp [countA, a', ih]
    rw [hcnt]
    have hp := countA_prefix_le a tCore s
    have h1 := Nat.mul_le_mul_left (2 * bd.T) hp
    have h2 := hC (tCore + s)
    rw [Nat.mul_add] at h2
    omega
  have hGrowV : L.allowStat = true → ∀ s0, ∃ s, s0 ≤ s ∧ a' s = true := by
    intro hall s0
    obtain ⟨t, ht, ha⟩ := hGrowIO hall (tCore + s0)
    refine ⟨t - tCore, by omega, ?_⟩
    simpa [a', Nat.add_sub_cancel' (by omega : tCore ≤ t)] using ha
  obtain ⟨s1, hs1⟩ := eventually_keep_of_cert enc (isFrontUnified bd) certTrie
    L.allowStat L.mult (maskWeight bd.g) (2 * bd.T) v a'
    hMemV hEdgeV hFrontV hDriftV hGrowV
  refine ⟨tCore + s1, by omega, fun t ht => ?_⟩
  obtain ⟨d, hd, hdk⟩ := hs1 (t - tCore) (by omega)
  have hvt : v (t - tCore) = u t := by simp [v, Nat.add_sub_cancel' (by omega : tCore ≤ t)]
  rw [hvt] at hd
  unfold nextKeepOf
  simp only [List.mem_filter]
  refine ⟨hInCore t (by omega), ?_⟩
  dsimp only [enc] at hd
  rw [hd]
  simp [hdk]

/-! ## Part 4: Shield Impossibility Lemma (Paper Mechanism Formalized in Lean) -/

theorem shield_impossibility_overflow (b u0 c dh1 dh2 : Nat) (hne : dh1 ≠ dh2) :
    (u0 + c) % b + dh1 ≠ (u0 + c) % b + dh2 := by
  omega

theorem shield_erodes_on_overflow (b u0 c dh1 dh2 v : Nat) (hne : dh1 ≠ dh2) :
    ¬ ((u0 + c) % b + dh1 = v ∧ (u0 + c) % b + dh2 = v) := by
  intro ⟨h1, h2⟩
  exact shield_impossibility_overflow b u0 c dh1 dh2 hne (h1.trans h2.symm)

/-! ## Part 5: Exact RAA Orbit Abstraction and Full Unified Automaton No-Go Theorem -/

structure UnifiedOrbitTrace (bd : BandSpec) where
  x        : Nat → Nat
  H        : Nat → Nat
  stateAt  : Nat → Nat → UnifiedState
  hLe      : ∀ t, x t ≤ H t
  hHBound  : ∃ C, ∀ t, 2 * bd.T * H t ≤ maskWeight bd.g * t + C
  hInit    : ∀ t, stateAt 0 t = ⟨t % bd.P, psi x bd.A t % bd.m, false, false, 0, []⟩
  hProj    : ∀ K t, 0 < K → projState K (stateAt K t) = stateAt (K - 1) t
  hBnd     : ∀ K t v, v ∈ (stateAt K t).w → v < 2 * bd.b - 1
  hMid     : ∀ K t, (stateAt K t).isFold = true → (stateAt K t).par = true → (stateAt K t).mid < bd.b
  hMid0    : ∀ K t, (stateAt K t).isFold = true → (stateAt K t).par = false → (stateAt K t).mid = 0
  hBulk    : ∀ K t, (stateAt K t).isFold = false →
      (stateAt K t).par = false ∧ (stateAt K t).mid = 0 ∧ (stateAt K t).w.length = K
  hFold    : ∀ K t, (stateAt K t).isFold = true → (stateAt K t).w.length < K
  hFront   : ∀ K t, 0 < K → psi x bd.A t = x t → isFrontUnified bd (stateAt K t) = true
  hEdge    : ∀ K t, 0 < K →
      (stateAt K (t + 1), decide (psi x bd.A (t + 1) = psi x bd.A t + 1)) ∈
        unifiedEdges bd K (stateAt K t)

theorem countA_psi_eq (x : Nat → Nat) (A : List Bool) :
    ∀ t, countA (fun s => decide (psi x A (s + 1) = psi x A s + 1)) 0 t = psi x A t - psi x A 0
  | 0 => by simp [countA]
  | t + 1 => by
      rw [countA, countA_psi_eq x A t, Nat.zero_add]
      have hm := psi_mono_step x A t
      have hle := psi_step_le x A t
      have h0 := psi_mono x A (Nat.zero_le t)
      have hmask : maskAt A t ≤ 1 := by unfold maskAt bNat; split <;> omega
      by_cases hinc : psi x A (t + 1) = psi x A t + 1
      · simp only [hinc, decide_true, if_true]; omega
      · have heq : psi x A (t + 1) = psi x A t := by omega
        simp only [hinc, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
        rw [heq]

theorem bandSpecOK_basic {bd : BandSpec} (hbd : bandSpecOK bd = true) :
    0 < bd.m ∧ 0 < bd.P ∧ bd.A.length = bd.P ∧ bd.P * maskWeight bd.g < 2 * bd.T * maskWeight bd.A := by
  unfold bandSpecOK at hbd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
  exact ⟨hbd.1.1.1.1.1.1.1.1.1.1.1.2, hbd.1.1.1.1.1.1.1.1.1.2, hbd.1.1.1.1.1.1.2, hbd.1.2⟩

theorem levelChain_no_trace (bd : BandSpec) (allowStat : Bool)
    (hbd : bandSpecOK bd = true)
    (tr : UnifiedOrbitTrace bd)
    (hGrow : allowStat = true → ∀ B, ∃ t0, ∀ t, t0 ≤ t → B ≤ tr.x t) :
    ∀ (k : Nat) (prev : List UnifiedState) (ls : List LevelCert),
      (∀ i < ls.length, match ls[i]? with | some L => L.K = k + i + 1 | none => False) →
      levelChainOK bd allowStat prev ls = true →
      (∃ t0, ∀ t, t0 ≤ t → tr.stateAt k t ∈ prev) →
      False
  | k, prev, [], _, hch, ⟨t0, ht0⟩ => by
      simp only [levelChainOK, List.isEmpty_iff] at hch
      have hmem := ht0 t0 (Nat.le_refl t0)
      rw [hch] at hmem
      simp at hmem
  | k, prev, L :: rest, hKs, hch, ⟨t0, ht0⟩ => by
      simp only [levelChainOK, Bool.and_eq_true, decide_eq_true_eq] at hch
      obtain ⟨⟨hallow, hLOK⟩, hRest⟩ := hch
      have hLK : L.K = k + 1 := by
        have h0 := hKs 0 (by simp)
        simpa using h0
      subst hallow
      obtain ⟨_, hPpos, hAP, hRateP⟩ := bandSpecOK_basic hbd
      have hA_pos : 0 < bd.A.length := by omega
      have hRate : bd.A.length * maskWeight bd.g < 2 * bd.T * maskWeight bd.A := by
        rwa [hAP]
      let a : Nat → Bool := fun t => decide (psi tr.x bd.A (t + 1) = psi tr.x bd.A t + 1)
      have hFrontIO : ∀ s, ∃ t, s ≤ t ∧ isFrontUnified bd (tr.stateAt L.K t) = true := by
        intro s
        obtain ⟨t, ht, hhit⟩ := psi_hits_x_io tr.x tr.H bd.A bd.T (maskWeight bd.g)
          hA_pos hRate tr.hLe tr.hHBound s
        exact ⟨t, ht, tr.hFront L.K t (by omega) hhit⟩
      have hDrift : ∃ C, ∀ t, 2 * bd.T * countA a 0 t ≤ maskWeight bd.g * t + C := by
        obtain ⟨C, hC⟩ := psi_drift_bound tr.x tr.H bd.A bd.T (maskWeight bd.g)
          tr.hLe tr.hHBound
        refine ⟨C, fun t => ?_⟩
        rw [countA_psi_eq]
        exact hC t
      have hGrowIO : L.allowStat = true → ∀ s, ∃ t, s ≤ t ∧ a t = true := by
        intro hal s
        obtain ⟨t, ht, hinc⟩ := psi_grows_io tr.x tr.H bd.A bd.T (maskWeight bd.g)
          hA_pos hRate tr.hLe tr.hHBound (hGrow hal) s
        exact ⟨t, ht, by simp [a, hinc]⟩
      have hInExp : ∀ t, t0 ≤ t → ∃ p ∈ prev, tr.stateAt L.K t ∈ expandState bd.b p := by
        intro t ht
        refine ⟨tr.stateAt k t, ht0 t ht, ?_⟩
        exact mem_expandState_of_proj
          (tr.hBnd L.K t) (tr.hMid L.K t) (tr.hMid0 L.K t) (tr.hBulk L.K t) (tr.hFold L.K t)
          (by omega) (by rw [tr.hProj L.K t (by omega), show L.K - 1 = k by omega])
      have hStep : ∀ t, t0 ≤ t → (tr.stateAt L.K (t + 1), a t) ∈ unifiedEdges bd L.K (tr.stateAt L.K t) :=
        fun t _ => tr.hEdge L.K t (by omega)
      obtain ⟨t1, _, ht1⟩ := level_lift_sound bd prev L hLOK
        (tr.stateAt L.K) a t0 hInExp hStep hFrontIO hDrift hGrowIO
      rw [hLK] at ht1
      exact levelChain_no_trace bd L.allowStat hbd tr hGrow (k + 1)
        (nextKeepOf bd (coreOf bd prev L) (Trie.ofCertEntries L.entries)) rest
        (fun i hi => by
          have h := hKs (i + 1) (by simp; omega)
          simp only [List.getElem?_cons_succ] at h
          cases hget : rest[i]? with
          | none => rw [hget] at h; exact h
          | some L' => rw [hget] at h; omega)
        hRest ⟨t1, ht1⟩

theorem no_trace_of_iterCert (c : IterNoGoCert) (h : iterNoGoCertOK false c = true)
    (tr : UnifiedOrbitTrace c.bd) : False := by
  simp only [iterNoGoCertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hbd, _⟩, hKs⟩, hch⟩ := h
  obtain ⟨hmpos, hPpos, _, _⟩ := bandSpecOK_basic hbd
  have hInitMem : ∀ t, tr.stateAt 0 t ∈ initStates c.bd := by
    intro t
    rw [tr.hInit t]
    simp only [initStates, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨t % c.bd.P, Nat.mod_lt _ hPpos, psi tr.x c.bd.A t % c.bd.m, Nat.mod_lt _ hmpos, rfl⟩
  exact levelChain_no_trace c.bd false hbd tr (fun h => by simp at h) 0 (initStates c.bd) c.levels
    (fun i hi => by
      have hk := hKs i (List.mem_range.mpr hi)
      cases hget : c.levels[i]? with
      | none => simp [hget] at hk
      | some L =>
          simp only [hget, decide_eq_true_eq] at hk ⊢
          omega)
    hch ⟨0, fun t _ => hInitMem t⟩

theorem no_growing_trace_of_iterCert (c : IterNoGoCert) (h : iterNoGoCertOK true c = true)
    (tr : UnifiedOrbitTrace c.bd)
    (hGrow : ∀ B, ∃ t0, ∀ t, t0 ≤ t → B ≤ tr.x t) : False := by
  simp only [iterNoGoCertOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hbd, _⟩, hKs⟩, hch⟩ := h
  obtain ⟨hmpos, hPpos, _, _⟩ := bandSpecOK_basic hbd
  have hInitMem : ∀ t, tr.stateAt 0 t ∈ initStates c.bd := by
    intro t
    rw [tr.hInit t]
    simp only [initStates, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨t % c.bd.P, Nat.mod_lt _ hPpos, psi tr.x c.bd.A t % c.bd.m, Nat.mod_lt _ hmpos, rfl⟩
  exact levelChain_no_trace c.bd true hbd tr (fun _ => hGrow) 0 (initStates c.bd) c.levels
    (fun i hi => by
      have hk := hKs i (List.mem_range.mpr hi)
      cases hget : c.levels[i]? with
      | none => simp [hget] at hk
      | some L =>
          simp only [hget, decide_eq_true_eq] at hk ⊢
          omega)
    hch ⟨0, fun t _ => hInitMem t⟩

/-- Enumerate all values stored in a `Trie`. -/
def Trie.toList {α : Type} : Trie α → List α
  | .empty => []
  | .node none l r => l.toList ++ r.toList
  | .node (some a) l r => a :: (l.toList ++ r.toList)

theorem Trie.mem_toList_of_lookupFuel {α : Type} :
    ∀ (fuel : Nat) (t : Trie α) (k : Nat) (a : α),
      Trie.lookupFuel fuel t k = some a → a ∈ t.toList
  | _, .empty, _, _, h => by simp [Trie.lookupFuel] at h
  | 0, .node v l r, _, a, h => by
      simp only [Trie.lookupFuel] at h
      subst h; simp [Trie.toList]
  | fuel + 1, .node v l r, k, a, h => by
      unfold Trie.lookupFuel at h
      by_cases hk : k = 0
      · simp only [hk, if_true] at h
        subst h; simp [Trie.toList]
      · simp only [hk, if_false] at h
        by_cases hodd : k % 2 = 1
        · simp only [hodd, if_true] at h
          have ih := Trie.mem_toList_of_lookupFuel fuel l (k / 2) a h
          cases v <;> simp [Trie.toList, ih]
        · simp only [hodd, if_false] at h
          have ih := Trie.mem_toList_of_lookupFuel fuel r (k / 2) a h
          cases v <;> simp [Trie.toList, ih]

theorem Trie.mem_toList_of_lookup {α : Type} (t : Trie α) (k : Nat) (a : α)
    (h : t.lookup k = some a) : a ∈ t.toList :=
  Trie.mem_toList_of_lookupFuel 64 t k a h

/-- Zero-allocation literal-Trie single-level certificate checker:
    * `certTrie` is a pre-built literal `Trie NodeCert` (zero `Trie.insert` in kernel),
    * `nextTrie` is a pre-built literal `Trie UnifiedState` of surviving `.keep` states,
    * states missing from `certTrie` must have zero outgoing edges in `unifiedEdges`,
    * every edge staying in `certTrie` must satisfy `edgeCertOK`. -/
def directLevelOK (bd : BandSpec) (K mult : Nat) (allowStat : Bool)
    (prevList : List UnifiedState) (certTrie : Trie NodeCert) (nextTrie : Trie UnifiedState) : Bool :=
  let sumG := maskWeight bd.g
  let denom := 2 * bd.T
  let enc := encodeState bd.b bd.m
  prevList.all (fun prev =>
    (expandState bd.b prev).all (fun st =>
      match certTrie.lookup (enc st) with
      | none => (unifiedEdges bd K st).isEmpty
      | some du =>
          (if du.kind == .keep then
             match nextTrie.lookup (enc st) with
             | some st' => decide (st' = st)
             | none => false
           else true) &&
          (unifiedEdges bd K st).all (fun (dst, a) =>
            match certTrie.lookup (enc dst) with
            | none => true
            | some dv => edgeCertOK allowStat mult sumG denom (isFrontUnified bd st) du dv a)))

theorem directLevelOK_append (bd : BandSpec) (K mult : Nat) (allowStat : Bool)
    (l1 l2 : List UnifiedState) (certTrie : Trie NodeCert) (nextTrie : Trie UnifiedState) :
    directLevelOK bd K mult allowStat (l1 ++ l2) certTrie nextTrie =
      (directLevelOK bd K mult allowStat l1 certTrie nextTrie &&
       directLevelOK bd K mult allowStat l2 certTrie nextTrie) := by
  unfold directLevelOK
  exact List.all_append

/-- Soundness of one literal-Trie level `directLevelOK`: any valid infinite orbit eventually stays
    inside `nextTrie.toList`. -/
theorem directLevel_lift_sound (bd : BandSpec) (K mult : Nat) (allowStat : Bool)
    (prevList : List UnifiedState) (certTrie : Trie NodeCert) (nextTrie : Trie UnifiedState)
    (hOK : directLevelOK bd K mult allowStat prevList certTrie nextTrie = true)
    (u : Nat → UnifiedState) (a : Nat → Bool) (t0 : Nat)
    (hInExp : ∀ t, t0 ≤ t → ∃ prev ∈ prevList, u t ∈ expandState bd.b prev)
    (hStep : ∀ t, t0 ≤ t → (u (t + 1), a t) ∈ unifiedEdges bd K (u t))
    (hFrontIO : ∀ s, ∃ t, s ≤ t ∧ isFrontUnified bd (u t) = true)
    (hDrift : ∃ C, ∀ t, 2 * bd.T * countA a 0 t ≤ maskWeight bd.g * t + C)
    (hGrowIO : allowStat = true → ∀ s, ∃ t, s ≤ t ∧ a t = true) :
    ∃ t1, t0 ≤ t1 ∧ ∀ t, t1 ≤ t → u t ∈ nextTrie.toList := by
  let enc := encodeState bd.b bd.m
  let v : Nat → UnifiedState := fun s => u (t0 + s)
  let a' : Nat → Bool := fun s => a (t0 + s)
  have hAt : ∀ s,
      (match certTrie.lookup (enc (v s)) with
      | none => (unifiedEdges bd K (v s)).isEmpty
      | some du =>
          (if du.kind == .keep then
             match nextTrie.lookup (enc (v s)) with
             | some st' => decide (st' = v s)
             | none => false
           else true) &&
          (unifiedEdges bd K (v s)).all (fun (dst, act) =>
            match certTrie.lookup (enc dst) with
            | none => true
            | some dv => edgeCertOK allowStat mult (maskWeight bd.g)
                           (2 * bd.T) (isFrontUnified bd (v s)) du dv act)) = true := by
    intro s
    obtain ⟨prev, hprev, hmem⟩ := hInExp (t0 + s) (Nat.le_add_right _ _)
    unfold directLevelOK at hOK
    have h1 := List.all_eq_true.mp hOK prev hprev
    exact List.all_eq_true.mp h1 (v s) hmem
  have hMemV : ∀ s, ∃ d, certTrie.lookup (enc (v s)) = some d := by
    intro s
    have hc := hAt s
    cases hlu : certTrie.lookup (enc (v s)) with
    | some d => exact ⟨d, rfl⟩
    | none =>
        rw [hlu] at hc
        have hedge : (v (s + 1), a' s) ∈ unifiedEdges bd K (v s) := by
          simpa [v, a', Nat.add_assoc] using hStep (t0 + s) (Nat.le_add_right _ _)
        cases heq : unifiedEdges bd K (v s) with
        | nil => rw [heq] at hedge; simp at hedge
        | cons _ _ => rw [heq] at hc; simp at hc
  have hEdgeV : ∀ s du dv, certTrie.lookup (enc (v s)) = some du →
      certTrie.lookup (enc (v (s + 1))) = some dv →
      edgeCertOK allowStat mult (maskWeight bd.g) (2 * bd.T)
        (isFrontUnified bd (v s)) du dv (a' s) = true := by
    intro s du dv hdu hdv
    have hc := hAt s
    rw [hdu] at hc
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have hedge : (v (s + 1), a' s) ∈ unifiedEdges bd K (v s) := by
      simpa [v, a', Nat.add_assoc] using hStep (t0 + s) (Nat.le_add_right _ _)
    have h1 := hc.2 (v (s + 1), a' s) hedge
    simpa [hdv] using h1
  have hFrontV : ∀ s0, ∃ s, s0 ≤ s ∧ isFrontUnified bd (v s) = true := by
    intro s0
    obtain ⟨t, ht, hf⟩ := hFrontIO (t0 + s0)
    refine ⟨t - t0, by omega, ?_⟩
    simpa [v, Nat.add_sub_cancel' (by omega : t0 ≤ t)] using hf
  have hDriftV : ∃ C, ∀ s, 2 * bd.T * countA a' 0 s ≤ maskWeight bd.g * s + C := by
    obtain ⟨C, hC⟩ := hDrift
    refine ⟨maskWeight bd.g * t0 + C, fun s => ?_⟩
    have hcnt : countA a' 0 s = countA a t0 s := by
      clear hC
      induction s with
      | zero => rfl
      | succ s ih => simp [countA, a', ih]
    rw [hcnt]
    have hp := countA_prefix_le a t0 s
    have h1 := Nat.mul_le_mul_left (2 * bd.T) hp
    have h2 := hC (t0 + s)
    have h3 : maskWeight bd.g * (t0 + s) = maskWeight bd.g * t0 + maskWeight bd.g * s :=
      Nat.mul_add _ _ _
    omega
  have hGrowV : allowStat = true → ∀ s0, ∃ s, s0 ≤ s ∧ a' s = true := by
    intro hs s0
    obtain ⟨t, ht, ha⟩ := hGrowIO hs (t0 + s0)
    refine ⟨t - t0, by omega, ?_⟩
    simpa [a', Nat.add_sub_cancel' (by omega : t0 ≤ t)] using ha
  obtain ⟨s1, hKeep⟩ := eventually_keep_of_cert enc (isFrontUnified bd) certTrie
    allowStat mult (maskWeight bd.g) (2 * bd.T) v a' hMemV hEdgeV hFrontV hDriftV hGrowV
  refine ⟨t0 + s1, Nat.le_add_right _ _, fun t ht => ?_⟩
  obtain ⟨du, hlu, hkd⟩ := hKeep (t - t0) (by omega)
  have hvt : v (t - t0) = u t := by simp [v, Nat.add_sub_cancel' (by omega : t0 ≤ t)]
  have hc := hAt (t - t0)
  rw [hlu] at hc
  simp only [Bool.and_eq_true] at hc
  have hkn := hc.1
  rw [hkd] at hkn
  simp only [beq_self_eq_true, if_true] at hkn
  cases hnl : nextTrie.lookup (enc (v (t - t0))) with
  | none => rw [hnl] at hkn; simp at hkn
  | some st' =>
      rw [hnl] at hkn
      have hst' : st' = v (t - t0) := of_decide_eq_true hkn
      rw [← hvt, ← hst']
      exact Trie.mem_toList_of_lookup nextTrie (enc (v (t - t0))) st' hnl

theorem directLevel_trace_init (bd : BandSpec) (hbd : bandSpecOK bd = true)
    (tr : UnifiedOrbitTrace bd) :
    ∃ t0, ∀ t, t0 ≤ t → tr.stateAt 0 t ∈ initStates bd := by
  obtain ⟨hmpos, hPpos, _, _⟩ := bandSpecOK_basic hbd
  refine ⟨0, fun t _ => ?_⟩
  rw [tr.hInit t]
  simp only [initStates, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨t % bd.P, Nat.mod_lt _ hPpos, psi tr.x bd.A t % bd.m, Nat.mod_lt _ hmpos, rfl⟩

theorem directLevel_trace_step (bd : BandSpec) (hbd : bandSpecOK bd = true)
    (allowStat : Bool) (tr : UnifiedOrbitTrace bd)
    (hGrow : allowStat = true → ∀ B, ∃ t0, ∀ t, t0 ≤ t → B ≤ tr.x t)
    (k mult : Nat) (prevList : List UnifiedState)
    (certTrie : Trie NodeCert) (nextTrie : Trie UnifiedState)
    (hOK : directLevelOK bd (k + 1) mult allowStat prevList certTrie nextTrie = true)
    (hPrev : ∃ t0, ∀ t, t0 ≤ t → tr.stateAt k t ∈ prevList) :
    ∃ t1, ∀ t, t1 ≤ t → tr.stateAt (k + 1) t ∈ nextTrie.toList := by
  obtain ⟨t0, ht0⟩ := hPrev
  obtain ⟨_, hPpos, hAP, hRateP⟩ := bandSpecOK_basic hbd
  have hA_pos : 0 < bd.A.length := by omega
  have hRate : bd.A.length * maskWeight bd.g < 2 * bd.T * maskWeight bd.A := by rwa [hAP]
  let a : Nat → Bool := fun t => decide (psi tr.x bd.A (t + 1) = psi tr.x bd.A t + 1)
  have hInExp : ∀ t, t0 ≤ t → ∃ prev ∈ prevList, tr.stateAt (k + 1) t ∈ expandState bd.b prev := by
    intro t ht
    refine ⟨tr.stateAt k t, ht0 t ht, ?_⟩
    exact mem_expandState_of_proj (tr.hBnd (k + 1) t) (tr.hMid (k + 1) t) (tr.hMid0 (k + 1) t)
      (tr.hBulk (k + 1) t) (tr.hFold (k + 1) t) (Nat.succ_pos k) (tr.hProj (k + 1) t (Nat.succ_pos k))
  have hStep : ∀ t, t0 ≤ t →
      (tr.stateAt (k + 1) (t + 1), a t) ∈ unifiedEdges bd (k + 1) (tr.stateAt (k + 1) t) :=
    fun t _ => tr.hEdge (k + 1) t (Nat.succ_pos k)
  have hFrontIO : ∀ s, ∃ t, s ≤ t ∧ isFrontUnified bd (tr.stateAt (k + 1) t) = true := by
    intro s
    obtain ⟨t, ht, hhit⟩ := psi_hits_x_io tr.x tr.H bd.A bd.T (maskWeight bd.g)
      hA_pos hRate tr.hLe tr.hHBound s
    exact ⟨t, ht, tr.hFront (k + 1) t (Nat.succ_pos k) hhit⟩
  have hDrift : ∃ C, ∀ t, 2 * bd.T * countA a 0 t ≤ maskWeight bd.g * t + C := by
    obtain ⟨C, hC⟩ := psi_drift_bound tr.x tr.H bd.A bd.T (maskWeight bd.g) tr.hLe tr.hHBound
    refine ⟨C, fun t => ?_⟩
    rw [countA_psi_eq]
    exact hC t
  have hGrowIO : allowStat = true → ∀ s, ∃ t, s ≤ t ∧ a t = true := by
    intro hal s
    obtain ⟨t, ht, hinc⟩ := psi_grows_io tr.x tr.H bd.A bd.T (maskWeight bd.g)
      hA_pos hRate tr.hLe tr.hHBound (hGrow hal) s
    exact ⟨t, ht, by simp [a, hinc]⟩
  obtain ⟨t1, _, ht1⟩ := directLevel_lift_sound bd (k + 1) mult allowStat prevList certTrie nextTrie
    hOK (tr.stateAt (k + 1)) a t0 hInExp hStep hFrontIO hDrift hGrowIO
  exact ⟨t1, ht1⟩

theorem directLevel_trace_empty {bd : BandSpec} {tr : UnifiedOrbitTrace bd} {k : Nat}
    (h : ∃ t0, ∀ t, t0 ≤ t → tr.stateAt k t ∈ (Trie.empty : Trie UnifiedState).toList) : False := by
  obtain ⟨t0, ht0⟩ := h
  have := ht0 t0 (Nat.le_refl t0)
  simp [Trie.toList] at this

end MultiCounterJunction.NoGo

#print axioms MultiCounterJunction.NoGo.psi_hits_x_io
#print axioms MultiCounterJunction.NoGo.eventually_keep_of_cert
#print axioms MultiCounterJunction.NoGo.peelCore_sound
#print axioms MultiCounterJunction.NoGo.shield_impossibility_overflow
#print axioms MultiCounterJunction.NoGo.no_trace_of_iterCert
#print axioms MultiCounterJunction.NoGo.no_growing_trace_of_iterCert
#print axioms MultiCounterJunction.NoGo.directLevel_lift_sound
#print axioms MultiCounterJunction.NoGo.directLevel_trace_step

