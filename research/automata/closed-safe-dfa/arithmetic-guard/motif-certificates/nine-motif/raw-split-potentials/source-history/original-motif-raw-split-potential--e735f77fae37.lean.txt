import Std
import Lean.Elab.Tactic.Omega

/-!
A canonical finite maximum over all decimal digit splits of one raw
coefficient. This removes an auxiliary split-history requirement from
a conditional raw-window potential lifting. No potential table, path
projection, cap bound or returned-cycle exclusion is proved here.
All arguments are symbolic finite induction; no grid is evaluated.
SOURCE_ONLY_UNCOMPILED.
-/
namespace P196.OriginalMotifRawSplitPotential

set_option autoImplicit false
set_option Elab.async false

private def splitDigit (q j : Nat) : Nat :=
  if q - 9 + j ≤ (if q ≤ 9 then q else 9)
  then q - 9 + j else (if q ≤ 9 then q else 9)

private theorem splitDigit_bounds (q j : Nat) (hq : q ≤ 18) :
    splitDigit q j ≤ 9 ∧ q - splitDigit q j ≤ 9 ∧
      splitDigit q j + (q - splitDigit q j) = q := by
  by_cases hq9 : q ≤ 9
  · by_cases hGuard : q - 9 + j ≤ q
    · simp only [splitDigit, if_pos hq9, if_pos hGuard] <;> omega
    · simp only [splitDigit, if_pos hq9, if_neg hGuard] <;> omega
  · by_cases hGuard : q - 9 + j ≤ 9
    · simp only [splitDigit, if_neg hq9, if_pos hGuard] <;> omega
    · simp only [splitDigit, if_neg hq9, if_neg hGuard] <;> omega

private theorem splitDigit_complete (q a u : Nat)
    (ha : a ≤ 9) (hu : u ≤ 9) (hSum : a + u = q) :
    ∃ j : Nat, j ≤ 9 ∧ splitDigit q j = a := by
  let j := a - (q - 9)
  have hj : j ≤ 9 := by dsimp only [j]; omega
  have hEqual : q - 9 + j = a := by dsimp only [j]; omega
  refine ⟨j, hj, ?_⟩
  by_cases hq9 : q ≤ 9
  · have hGuard : q - 9 + j ≤ q := by omega
    simpa only [splitDigit, if_pos hq9, if_pos hGuard] using hEqual
  · have hGuard : q - 9 + j ≤ 9 := by omega
    simpa only [splitDigit, if_neg hq9, if_pos hGuard] using hEqual

private def prefixMax (v : Nat → Int) : Nat → Int
  | 0 => v 0
  | n + 1 =>
      if prefixMax v n ≤ v (n + 1) then v (n + 1) else prefixMax v n

private theorem prefixMax_spec (v : Nat → Int) (n : Nat) :
    (∃ j : Nat, j ≤ n ∧ prefixMax v n = v j) ∧
      ∀ j : Nat, j ≤ n → v j ≤ prefixMax v n := by
  induction n with
  | zero =>
    constructor
    · exact ⟨0, by omega, rfl⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst j
      change v 0 ≤ v 0
      omega
  | succ n ih =>
    obtain ⟨⟨j, hj, hAttain⟩, hUpper⟩ := ih
    by_cases hChoose : prefixMax v n ≤ v (n + 1)
    · simp only [prefixMax, if_pos hChoose]
      constructor
      · exact ⟨n + 1, by omega, rfl⟩
      · intro k hk
        by_cases hkLast : k = n + 1
        · subst k
          omega
        · have hkOld : k ≤ n := by omega
          have hBound := hUpper k hkOld
          omega
    · simp only [prefixMax, if_neg hChoose]
      constructor
      · exact ⟨j, by omega, hAttain⟩
      · intro k hk
        by_cases hkLast : k = n + 1
        · subst k
          omega
        · exact hUpper k (by omega)

/-- Maximum over all valid decimal digit splits of q, when q is at most18.
The definition is total; the public bounds and transport keep that guard. -/
def rawSplitPotential (F : Nat → Nat → Int) (q : Nat) : Int :=
  prefixMax (fun j => F (splitDigit q j) (q - splitDigit q j)) 9

private theorem raw_split_potential_witness
    (F : Nat → Nat → Int) (q : Nat) (hq : q ≤ 18) :
    ∃ a u : Nat, a ≤ 9 ∧ u ≤ 9 ∧ a + u = q ∧
      rawSplitPotential F q = F a u := by
  obtain ⟨j, _hj, hAttain⟩ :=
    (prefixMax_spec (fun j => F (splitDigit q j) (q - splitDigit q j)) 9).1
  obtain ⟨ha, hu, hSum⟩ := splitDigit_bounds q j hq
  refine ⟨splitDigit q j, q - splitDigit q j, ha, hu, hSum, ?_⟩
  simpa only [rawSplitPotential] using hAttain

private theorem raw_split_potential_upper
    (F : Nat → Nat → Int) (q a u : Nat)
    (ha : a ≤ 9) (hu : u ≤ 9) (hSum : a + u = q) :
    F a u ≤ rawSplitPotential F q := by
  obtain ⟨j, hj, hDigit⟩ := splitDigit_complete q a u ha hu hSum
  have hRest : q - a = u := by omega
  have hUpper :=
    (prefixMax_spec (fun j => F (splitDigit q j) (q - splitDigit q j)) 9).2 j hj
  simpa only [rawSplitPotential, hDigit, hRest] using hUpper

/-- Any common interval bound on valid digit splits also bounds the
canonical raw potential. No nonnegative assumption is needed. -/
theorem raw_split_potential_bounds
    (F : Nat → Nat → Int) (q : Nat) (hq : q ≤ 18) (L U : Int)
    (hBounds : ∀ a u : Nat, a ≤ 9 → u ≤ 9 → a + u = q →
      L ≤ F a u ∧ F a u ≤ U) :
    L ≤ rawSplitPotential F q ∧ rawSplitPotential F q ≤ U := by
  obtain ⟨a, u, ha, hu, hSum, hAttain⟩ :=
    raw_split_potential_witness F q hq
  rw [hAttain]
  exact hBounds a u ha hu hSum

/-- A local inequality valid for every source split lifts to the canonical
raw potentials using one actual valid target split. A returned choice of
auxiliary digit splits is not a premise. -/
theorem raw_split_potential_transport
    (F G : Nat → Nat → Int) (q q' a' u' : Nat) (w : Int)
    (hq : q ≤ 18) (ha' : a' ≤ 9) (hu' : u' ≤ 9)
    (hTarget : a' + u' = q')
    (hStep : ∀ a u : Nat, a ≤ 9 → u ≤ 9 → a + u = q →
      F a u + w ≤ G a' u') :
    rawSplitPotential F q + w ≤ rawSplitPotential G q' := by
  obtain ⟨a, u, ha, hu, hSum, hAttain⟩ :=
    raw_split_potential_witness F q hq
  have hSource := hStep a u ha hu hSum
  have hTargetUpper := raw_split_potential_upper G q' a' u' ha' hu' hTarget
  rw [hAttain]
  omega

#print axioms P196.OriginalMotifRawSplitPotential.rawSplitPotential
#print axioms P196.OriginalMotifRawSplitPotential.raw_split_potential_bounds
#print axioms P196.OriginalMotifRawSplitPotential.raw_split_potential_transport

end P196.OriginalMotifRawSplitPotential
