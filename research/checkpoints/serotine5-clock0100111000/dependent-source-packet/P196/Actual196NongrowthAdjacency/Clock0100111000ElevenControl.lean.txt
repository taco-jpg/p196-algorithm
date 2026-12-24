import P196.Actual196NongrowthAdjacency.Clock0100111000Control

/-!
An eleven-divisible initial row with the same paired sums and first successor.
Positive-time proofs consume the original ordinary_control; rows1--10 are not
reevaluated. Native acceptance remains pending.
-/

namespace P196.Actual196NongrowthAdjacency.Clock0100111000ElevenControl
open DecimalDigits Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def witness : Nat := 297909402934

def traceValue (t : Nat) : Nat :=
  if t = 0 then witness else Clock0100111000Control.traceValue t

private theorem first_step :
    step witness = Clock0100111000Control.traceValue 1 := by decide

private theorem first_orbit_eq :
    orbit witness 1 = orbit Clock0100111000Control.witness 1 := by
  have hnew : orbit witness 1 = Clock0100111000Control.traceValue 1 := first_step
  exact hnew.trans (Clock0100111000Control.ordinary_control.1 1 (by decide)).symm

private theorem orbit_after_one (t : Nat) :
    orbit witness (1 + t) = orbit Clock0100111000Control.witness (1 + t) := by
  rw [LychrelCertificates.orbit_add witness 1 t,
    LychrelCertificates.orbit_add Clock0100111000Control.witness 1 t, first_orbit_eq]

private theorem orbit_eq_positive (t : Nat) (ht : 0 < t) :
    orbit witness t = orbit Clock0100111000Control.witness t := by
  have hi : 1 + (t - 1) = t := by omega
  simpa only [hi] using orbit_after_one (t - 1)

private theorem paired_zero_table : ∀ i : Fin 12,
    columnSum (Clock0100111000Control.digit witness) 12 i.val =
      columnSum (Clock0100111000Control.digit Clock0100111000Control.witness) 12 i.val := by decide

private theorem canonical_zero :
    Canonical witness (Clock0100111000Control.digit witness) 12 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i _
  have hm := Nat.mod_lt (witness / 10 ^ i) (by decide : 0 < 10)
  change witness / 10 ^ i % 10 ≤ 9
  omega

private theorem nonpalindrome_zero : ¬ Palindrome witness := by decide

private theorem carry_zero :
    carry (columnSum (Clock0100111000Control.digit witness) 12) 12 = 0 := by
  have hsums : ∀ i, i < 12 →
      columnSum (Clock0100111000Control.digit witness) 12 i =
        columnSum (Clock0100111000Control.digit Clock0100111000Control.witness) 12 i :=
    fun i hi => paired_zero_table ⟨i, hi⟩
  have heq := FoldedDecimal.carry_congr_upto
    (columnSum (Clock0100111000Control.digit witness) 12)
    (columnSum (Clock0100111000Control.digit Clock0100111000Control.witness) 12)
    12 hsums 12 (by decide)
  rcases Clock0100111000Control.ordinary_control.2 with ⟨_, _, hcarry, _⟩
  have hzero := hcarry 0 (by decide)
  change carry (columnSum (Clock0100111000Control.digit Clock0100111000Control.witness) 12) 12 = 0 at hzero
  exact heq.trans hzero

private theorem feasible : Clock0100111000Control.Feasible witness := by
  rcases Clock0100111000Control.ordinary_control.2 with
    ⟨_, hcanonical, hclock, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, hpalindrome, hfirst⟩
  have hnewCanonical : ∀ t, t ≤ 10 →
      Canonical (orbit witness t) (Clock0100111000Control.digit (orbit witness t)) (Clock0100111000Control.width t) := by
    intro t ht
    by_cases hz : t = 0
    · subst t
      change Canonical witness (Clock0100111000Control.digit witness) 12
      exact canonical_zero
    · rw [orbit_eq_positive t (by omega)]
      exact hcanonical t ht
  have hnewClock : ∀ t, t < 10 →
      carry (columnSum (Clock0100111000Control.digit (orbit witness t)) (Clock0100111000Control.width t))
        (Clock0100111000Control.width t) = Clock0100111000Control.clock t := by
    intro t ht
    by_cases hz : t = 0
    · subst t
      change carry (columnSum (Clock0100111000Control.digit witness) 12) 12 = 0
      exact carry_zero
    · rw [orbit_eq_positive t (by omega)]
      exact hclock t ht
  have holdBranch :
      Clock0100111000Control.coefficient Clock0100111000Control.witness 1 0 = 13 ∧
      (Clock0100111000Control.coefficient Clock0100111000Control.witness 1 1 = 5 ∨ Clock0100111000Control.coefficient Clock0100111000Control.witness 1 1 = 14) ∧
      (Clock0100111000Control.coefficient Clock0100111000Control.witness 1 2 = 5 ∨ Clock0100111000Control.coefficient Clock0100111000Control.witness 1 2 = 14) ∧
      (Clock0100111000Control.coefficient Clock0100111000Control.witness 1 3 = 3 ∨ Clock0100111000Control.coefficient Clock0100111000Control.witness 1 3 = 12) ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 2 0 = 4 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 2 1 = 9 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 2 2 = 10 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 2 3 = 8 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 3 0 = 9 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 3 1 = 9 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 3 2 = 0 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 3 3 = 17 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 4 0 = 18 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 4 1 = 18 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 4 2 = 1 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 4 3 = 15 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 6 0 = 10 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 6 1 = 8 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 6 2 = 10 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 6 3 = 8 ∧
      Clock0100111000Control.coefficient Clock0100111000Control.witness 5 3 = 7 ∧
      Clock0100111000Control.cut Clock0100111000Control.witness 3 2 = 0 ∧
      Clock0100111000Control.cut Clock0100111000Control.witness 3 3 = 1 ∧
      Clock0100111000Control.cut Clock0100111000Control.witness 3 4 = 1 ∧
      Clock0100111000Control.cut Clock0100111000Control.witness 4 3 = 1 ∧
      Clock0100111000Control.cut Clock0100111000Control.witness 5 3 = 0 :=
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  have hnewBranch :
      Clock0100111000Control.coefficient witness 1 0 = 13 ∧
      (Clock0100111000Control.coefficient witness 1 1 = 5 ∨ Clock0100111000Control.coefficient witness 1 1 = 14) ∧
      (Clock0100111000Control.coefficient witness 1 2 = 5 ∨ Clock0100111000Control.coefficient witness 1 2 = 14) ∧
      (Clock0100111000Control.coefficient witness 1 3 = 3 ∨ Clock0100111000Control.coefficient witness 1 3 = 12) ∧
      Clock0100111000Control.coefficient witness 2 0 = 4 ∧
      Clock0100111000Control.coefficient witness 2 1 = 9 ∧
      Clock0100111000Control.coefficient witness 2 2 = 10 ∧
      Clock0100111000Control.coefficient witness 2 3 = 8 ∧
      Clock0100111000Control.coefficient witness 3 0 = 9 ∧
      Clock0100111000Control.coefficient witness 3 1 = 9 ∧
      Clock0100111000Control.coefficient witness 3 2 = 0 ∧
      Clock0100111000Control.coefficient witness 3 3 = 17 ∧
      Clock0100111000Control.coefficient witness 4 0 = 18 ∧
      Clock0100111000Control.coefficient witness 4 1 = 18 ∧
      Clock0100111000Control.coefficient witness 4 2 = 1 ∧
      Clock0100111000Control.coefficient witness 4 3 = 15 ∧
      Clock0100111000Control.coefficient witness 6 0 = 10 ∧
      Clock0100111000Control.coefficient witness 6 1 = 8 ∧
      Clock0100111000Control.coefficient witness 6 2 = 10 ∧
      Clock0100111000Control.coefficient witness 6 3 = 8 ∧
      Clock0100111000Control.coefficient witness 5 3 = 7 ∧
      Clock0100111000Control.cut witness 3 2 = 0 ∧
      Clock0100111000Control.cut witness 3 3 = 1 ∧
      Clock0100111000Control.cut witness 3 4 = 1 ∧
      Clock0100111000Control.cut witness 4 3 = 1 ∧
      Clock0100111000Control.cut witness 5 3 = 0 := by
    simpa only [Clock0100111000Control.coefficient, Clock0100111000Control.cut,
      orbit_eq_positive 1 (by decide), orbit_eq_positive 2 (by decide),
      orbit_eq_positive 3 (by decide), orbit_eq_positive 4 (by decide),
      orbit_eq_positive 5 (by decide), orbit_eq_positive 6 (by decide)]
      using holdBranch
  rcases hnewBranch with ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25⟩
  refine ⟨by decide, hnewCanonical, hnewClock,
    k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, ?_, ?_⟩
  · rw [orbit_eq_positive 10 (by decide)]
    exact hpalindrome
  · intro t ht hp
    by_cases hz : t = 0
    · subst t
      exact nonpalindrome_zero hp
    · rw [orbit_eq_positive t (by omega)] at hp
      exact hfirst t ht hp

private theorem trace (t : Nat) (ht : t ≤ 10) :
    orbit witness t = traceValue t := by
  by_cases hz : t = 0
  · subst t
    rfl
  · simp only [traceValue, if_neg hz]
    rw [orbit_eq_positive t (by omega)]
    exact Clock0100111000Control.ordinary_control.1 t ht

/-- An eleven-divisible positive ordinary control with the same positive-time
history, branch clauses, exact14 coefficient and first palindrome10. -/
theorem eleven_divisible_ordinary_control :
    11 ∣ witness ∧
    witness % 11 = 0 ∧
    columnSum (Clock0100111000Control.digit (orbit witness 1)) 12 2 = 14 ∧
    (∀ t, t ≤ 10 → orbit witness t = traceValue t) ∧
    Clock0100111000Control.Feasible witness := by
  have hcoefficient :
      columnSum (Clock0100111000Control.digit (orbit witness 1)) 12 2 = 14 := by
    rw [orbit_eq_positive 1 (by decide)]
    exact Clock0100111000Control.row_one_third_coefficient_eq_fourteen
  exact ⟨by decide, by decide, hcoefficient, trace, feasible⟩

#print axioms eleven_divisible_ordinary_control

end P196.Actual196NongrowthAdjacency.Clock0100111000ElevenControl
