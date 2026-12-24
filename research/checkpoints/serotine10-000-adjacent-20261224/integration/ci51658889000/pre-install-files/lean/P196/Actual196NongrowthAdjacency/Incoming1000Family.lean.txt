import P196.Actual196NongrowthAdjacency.IncomingHighLift
import P196.Agent1Pr104Repair.DelayedOverlapGate

/-!
The already-verified delayed-overlap family has a genuine overflowing
predecessor. Only that incoming binding and the ordinary composition are new.
The existing three-step family dynamics are reused without reproving them.
-/
namespace P196.Actual196NongrowthAdjacency.Incoming1000
open DecimalDigits FoldedDecimal Lychrel196
open DelayedOverlapGate IncomingHighLift
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem not_palindrome_of_odd_column (n : Nat) (d : Nat → Nat)
    (L i : Nat) (hcan : Canonical n d L) (hi : i < L)
    (ho : columnSum d L i % 2 = 1) : ¬ Palindrome n := by
  intro hp
  have hpv : Palindrome (value d L) := by
    rw [hcan.2.2.2]
    exact hp
  have hs := (palindrome_value_iff d L hcan.2.1 (Or.inr hcan.2.2.1)).mp hpv
  have hdi := hs i hi
  simp only [columnSum, reflected] at ho
  rw [← hdi] at ho
  omega

def FirstHitFamily (r : Nat) : Prop :=
  ∃ n d0 d1 d2 d3 d4, 0 < n ∧
    Canonical n d0 (2*r+6) ∧
    Canonical (orbit n 1) d1 (2*r+7) ∧
    Canonical (orbit n 2) d2 (2*r+7) ∧
    Canonical (orbit n 3) d3 (2*r+7) ∧
    Canonical (orbit n 4) d4 (2*r+7) ∧
    carry (columnSum d0 (2*r+6)) (2*r+6) = 1 ∧
    carry (columnSum d1 (2*r+7)) (2*r+7) = 0 ∧
    carry (columnSum d2 (2*r+7)) (2*r+7) = 0 ∧
    carry (columnSum d3 (2*r+7)) (2*r+7) = 0 ∧
    (∀ j, j < 4 → ¬ Palindrome (orbit n j)) ∧ Palindrome (orbit n 4) ∧
    (∀ i, i < 2*r+6 →
      columnSum d0 (2*r+6) i = highLift (component r 1 1 5) i) ∧
    (∀ i, i < 2*r+7 →
      columnSum d1 (2*r+7) i = initial r 1 1 5 i)

/-- Arbitrarily long complete ordinary controls for incoming1000.
Every source, digit representation, carry and time is part of ONE history.
This disproves universal exclusion of this history; it is not an orbit196
membership statement or a resolution of the196 conjecture. -/
theorem incoming1000_first_hit_family (r : Nat) (hr : 1 ≤ r) :
    FirstHitFamily r := by
  have hd : Domain r 1 1 5 := by unfold Domain; omega
  have hL : 0 < 2*r+6 := by omega
  have heven : (2*r+6) % 2 = 0 := by omega
  have houter : 0 < component r 1 1 5 0 := by simp [component]
  have hbound : ∀ i, i < 2*r+6 → component r 1 1 5 i ≤ 9 :=
    fun i _ => component_low r 1 1 5 hd i
  have hsym := component_symmetric r 1 1 5 hr
  have hzero : component r 1 1 5 (2*r+6) = 0 := by
    simp only [component]
    repeat (first | omega | split)
  obtain ⟨n, d0, hn, hc0, hrep0⟩ :=
    highLift_realizable_even (component r 1 1 5) (2*r+6)
      hL heven houter hbound hsym
  obtain ⟨hov, d1, hc1raw, hrep1raw⟩ :=
    canonical_highLift_successor n d0 (component r 1 1 5) (2*r+6)
      hc0 houter hbound hsym hzero hrep0
  have hc1 : Canonical (step n) d1 (2*r+7) := by
    simpa only [Nat.add_assoc] using hc1raw
  have hrep1 : ∀ i, i < 2*r+7 → columnSum d1 (2*r+7) i = initial r 1 1 5 i := by
    intro i hi
    have h := hrep1raw i (by omega)
    have hw : 2*r+6+1 = 2*r+7 := by omega
    rw [hw] at h
    apply h.trans
    change shiftOne (component r 1 1 5) i = initial r 1 1 5 i
    exact (initial_is_overlap r 1 1 5 hr i).symm
  have hcomponent_one : component r 1 1 5 1 = 0 := by
    simp only [component]
    repeat (first | omega | split)
  have hn0 : ¬ Palindrome n := by
    apply not_palindrome_of_odd_column n d0 (2*r+6) 1 hc0 (by omega)
    rw [hrep0 1 (by omega)]
    simp only [highLift, hcomponent_one]
    decide
  have hn1 : ¬ Palindrome (step n) := by
    apply not_palindrome_of_odd_column (step n) d1 (2*r+7) 0 hc1 (by omega)
    rw [hrep1 0 (by omega)]
    simp [initial, fiveWord]
  have hsafe := numeric_two_step_safety (step n) d1 r 1 1 5 hd hc1 hrep1
  have hpal : Palindrome (orbit n 4) :=
    (numeric_third_palindrome_iff (step n) d1 r 1 1 5 hd hc1 hrep1).mpr
      ⟨by decide, rfl, rfl⟩
  obtain ⟨d2, hc2, hrep2⟩ := numeric_middle (step n) d1 r 1 1 5 hd hc1 hrep1
  obtain ⟨d3, hc3, hrep3⟩ := numeric_return (step n) d1 r 1 1 5 hd hc1 hrep1
  have hz1 : carry (columnSum d1 (2*r+7)) (2*r+7) = 0 :=
    (carry_congr_upto _ _ _ hrep1 _ (Nat.le_refl _)).trans
      (initial_no_overflow r 1 1 5 hd)
  have hz2 : carry (columnSum d2 (2*r+7)) (2*r+7) = 0 :=
    (carry_congr_upto _ _ _ hrep2 _ (Nat.le_refl _)).trans
      (middle_no_overflow r 1 1 5 hd)
  have hreturnedzero : carry (returned r 1 1 5) (2*r+7) = 0 :=
    NormalizationBridge.outer_small_no_overflow _ _
      (returned_admissible r 1 1 5 hd) (by simp [returned, fiveWord])
  have hz3 : carry (columnSum d3 (2*r+7)) (2*r+7) = 0 :=
    (carry_congr_upto _ _ _ hrep3 _ (Nat.le_refl _)).trans hreturnedzero
  let d4 := DecimalDigits.output (columnSum d3 (2*r+7))
  have hc4 : Canonical (orbit n 4) d4 (2*r+7) :=
    canonical_next_no_overflow (orbit n 3) d3 (2*r+7) hc3 hz3
  refine ⟨n, d0, d1, d2, d3, d4, hn, hc0, hc1, hc2, hc3, hc4,
    hov, hz1, hz2, hz3, ?_, hpal, hrep0, hrep1⟩
  intro j hj
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl
  · exact hn0
  · exact hn1
  · exact hsafe.1
  · exact hsafe.2

#print axioms incoming1000_first_hit_family
end P196.Actual196NongrowthAdjacency.Incoming1000

