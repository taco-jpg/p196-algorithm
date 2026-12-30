import P196.PeriodicBulkInterfaces.FiveCut124.Cuts
import P196.Drafts.ComplementaryBulk.AlternatingCharge.AlternatingCharge

/-!
Necessary alternating residues for the existing U5 exterior interfaces.
This reuses the existing normalization congruence. It supplies no exterior.
-/
namespace U5Mod11

open Agent2Exterior DecimalColumnEncoding DecimalColumnReachability

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem nongrowth_residue (B C : List Nat) (low high : Nat)
    (hl : (normalize B 0).2 = low)
    (hg : (normalize B.reverse high).2 = 0)
    (hc : C = List.zipWith (· + ·) (normalize B 0).1
      (normalize B.reverse high).1.reverse) :
    alternatingSum C % 11 =
      (2 * alternatingSum B - paritySign B.length * ((low : Int) + high)) % 11 := by
  have hd := normalize_alternating_mod11 B 0
  have hr := normalize_alternating_mod11 B.reverse high
  rw [hl] at hd
  rw [hg] at hr
  simp only [Int.natCast_zero, Int.add_zero, Int.mul_zero,
    alternatingSum_reverse, List.length_reverse] at hd hr
  rw [hc, alternatingSum_zip_add _ _ (by simp [normalize_length])]
  simp only [alternatingSum_reverse, normalize_length, List.length_reverse]
  rcases paritySign_cases B.length with hp | hp <;>
    simp only [hp, Int.one_mul, Int.neg_one_mul, Int.neg_neg] at * <;> omega

theorem growth_residue (B C U : List Nat) (low high lag : Nat)
    (hl : (normalize B 0).2 = low)
    (hg : (normalize B.reverse high).2 = 1)
    (hu : (normalize B.reverse high).1.reverse = U ++ [lag])
    (hc : C = List.zipWith (· + ·) (normalize B 0).1 (1 :: U)) :
    alternatingSum C % 11 =
      (-paritySign B.length * ((low : Int) - high + lag)) % 11 := by
  have hd := normalize_alternating_mod11 B 0
  have hr := normalize_alternating_mod11 B.reverse high
  rw [hl] at hd
  rw [hg] at hr
  simp only [Int.natCast_zero, Int.add_zero, Int.natCast_one, Int.mul_one,
    alternatingSum_reverse, List.length_reverse] at hd hr
  have hlen : B.length = U.length + 1 := by
    have h := congrArg List.length hu
    simpa only [List.length_reverse, normalize_length, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add] using h
  have hp : paritySign B.length = -paritySign U.length := by
    rw [hlen, paritySign]
  have hu' := congrArg alternatingSum hu
  simp only [alternatingSum_reverse, normalize_length, List.length_reverse,
    alternatingSum_append, alternatingSum, Int.sub_zero] at hu'
  have heq : (normalize B 0).1.length = (1 :: U).length := by
    simpa only [normalize_length, List.length_cons] using hlen
  rw [hc, alternatingSum_zip_add _ _ heq]
  simp only [alternatingSum, Int.natCast_one]
  rcases paritySign_cases U.length with hs | hs <;>
    simp only [hp, hs, Int.one_mul, Int.neg_one_mul, Int.neg_neg] at * <;> omega

def low (j : Fin 5) (t : Fin 124) : Nat := carry ((U5Cuts.cut j).low t)
def high (j : Fin 5) (t : Fin 124) : Nat := carry ((U5Cuts.cut j).high t)
def lag (j : Fin 5) (t : Fin 124) : Nat := ((U5Cuts.cut j).lag t).val

/-- Exact physical prefix equations at one fixed cut of the existing U5 bulk.
The lists contain the first 32 raw pair coefficients, ordered from outside inward.
The upper normalization runs in the reverse spatial direction. -/
structure PhysicalPrefixCycle32 (j : Fin 5) (B : Fin 124 → List Nat) : Prop where
  width : ∀ t, (B t).length = 32
  bounded : ∀ t, ∀ x ∈ B t, x ≤ 18
  lower : ∀ t, (normalize (B t) 0).2 = low j t
  upper : ∀ t, (normalize (B t).reverse (high j t)).2 = carry (U5Cuts.growth t)
  nongrowth : ∀ t, U5Cuts.growth t = false →
    B (nextPhase t) = List.zipWith (· + ·) (normalize (B t) 0).1
      (normalize (B t).reverse (high j t)).1.reverse
  growth : ∀ t, U5Cuts.growth t = true → ∃ U : List Nat,
    (normalize (B t).reverse (high j t)).1.reverse = U ++ [lag j t] ∧
    B (nextPhase t) = List.zipWith (· + ·) (normalize (B t) 0).1 (1 :: U)

/-- The residue update for an even-width physical prefix. -/
def residueStep (j : Fin 5) (t : Fin 124) (a : Int) : Int :=
  if U5Cuts.growth t then (-((low j t : Int) - high j t + lag j t)) % 11
  else (2 * a - ((low j t : Int) + high j t)) % 11

theorem physical_prefix_step (j : Fin 5) (B : Fin 124 → List Nat)
    (physical : PhysicalPrefixCycle32 j B) (t : Fin 124) :
    alternatingSum (B (nextPhase t)) % 11 =
      residueStep j t (alternatingSum (B t) % 11) := by
  have hp : paritySign (B t).length = 1 := by
    rw [physical.width t]
    decide
  cases hg : U5Cuts.growth t with
  | false =>
    have hu : (normalize (B t).reverse (high j t)).2 = 0 := by
      simpa only [hg, carry, Bool.false_eq_true, ↓reduceIte] using physical.upper t
    have h := nongrowth_residue (B t) (B (nextPhase t)) (low j t) (high j t)
      (physical.lower t) hu (physical.nongrowth t hg)
    simp only [hp, Int.one_mul] at h
    simp only [residueStep, hg, Bool.false_eq_true, ↓reduceIte]
    omega
  | true =>
    have hu : (normalize (B t).reverse (high j t)).2 = 1 := by
      simpa only [hg, carry, Bool.true_eq, ↓reduceIte] using physical.upper t
    rcases physical.growth t hg with ⟨U, hU, hC⟩
    have h := growth_residue (B t) (B (nextPhase t)) U (low j t) (high j t) (lag j t)
      (physical.lower t) hu hU hC
    simpa only [hp, Int.neg_one_mul, residueStep, hg, Bool.true_eq, ↓reduceIte] using h

def phase (n : Nat) : Fin 124 := ⟨n % 124, Nat.mod_lt _ (by decide)⟩

theorem phase_next (n : Nat) : nextPhase (phase n) = phase (n + 1) := by
  apply Fin.ext
  simp only [nextPhase, phase]
  omega

def residueRun (j : Fin 5) (seed : Int) : Nat → Int
  | 0 => seed % 11
  | n + 1 => residueStep j (phase n) (residueRun j seed n)

/-- The growth at phase zero removes the initial residue from every later value. -/
theorem residueRun_reset (j : Fin 5) (seed₁ seed₂ : Int) (n : Nat) :
    residueRun j seed₁ (n + 1) = residueRun j seed₂ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change residueStep j (phase (n + 1)) (residueRun j seed₁ (n + 1)) =
      residueStep j (phase (n + 1)) (residueRun j seed₂ (n + 1))
    rw [ih]

theorem residueRun_seed_independent (j : Fin 5) (seed₁ seed₂ : Int)
    (n : Nat) (positive : 1 ≤ n) : residueRun j seed₁ n = residueRun j seed₂ n := by
  cases n with
  | zero => omega
  | succ n => exact residueRun_reset j seed₁ seed₂ n

def expectedPhaseZero (j : Fin 5) : Int := [9, 7, 7, 9, 1].getD j.val 0

/-- Five finite runs, using the published clock and cut data directly. -/
theorem residueRun_period : ∀ j : Fin 5, residueRun j 0 124 = expectedPhaseZero j := by
  decide +kernel

theorem physical_prefix_run (j : Fin 5) (B : Fin 124 → List Nat)
    (physical : PhysicalPrefixCycle32 j B) (n : Nat) :
    alternatingSum (B (phase n)) % 11 = residueRun j (alternatingSum (B 0)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := physical_prefix_step j B physical (phase n)
    rw [phase_next, ih] at h
    exact h

/-- A cyclic width-32 physical exterior at cut `j` must have this phase-zero residue. -/
theorem physical_prefix_phase_zero (j : Fin 5) (B : Fin 124 → List Nat)
    (physical : PhysicalPrefixCycle32 j B) :
    alternatingSum (B 0) % 11 = expectedPhaseZero j := by
  have h := physical_prefix_run j B physical 124
  change alternatingSum (B 0) % 11 = residueRun j (alternatingSum (B 0)) 124 at h
  rw [residueRun_seed_independent j (alternatingSum (B 0)) 0 124 (by decide),
    residueRun_period j] at h
  exact h

#print axioms nongrowth_residue
#print axioms growth_residue
#print axioms physical_prefix_step
#print axioms residueRun_period
#print axioms physical_prefix_phase_zero

end U5Mod11
