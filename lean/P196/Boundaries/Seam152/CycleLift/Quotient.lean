import P196.Boundaries.Seam152.CycleLift.Target

/-! Exact bounded-integer representation of a width18 raw seam charge.
This supplies only the arithmetic interface for already proved congruences;
it does not assert which residues occur or modify a numerical model. -/
namespace N152Audit

open Agent2Exterior

private theorem even_charge_bounds (n : Nat) (Q : List Nat)
    (hlen : Q.length = 2 * n) (hb : ∀ v ∈ Q, v ≤ 18) :
    -(18 * (n : Int)) ≤ alternatingSum Q ∧ alternatingSum Q ≤ 18 * (n : Int) := by
  induction n generalizing Q with
  | zero =>
    have he : Q = [] := List.length_eq_zero_iff.mp (by omega)
    subst Q
    decide
  | succ n ih =>
    cases Q with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons a rest =>
      cases rest with
      | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
      | cons b tail =>
        have hl : tail.length = 2 * n := by
          simp only [List.length_cons] at hlen
          omega
        have ha : a ≤ 18 := hb a (by simp only [List.mem_cons, true_or])
        have hbb : b ≤ 18 := hb b (by simp only [List.mem_cons, true_or, or_true])
        have ht : ∀ v ∈ tail, v ≤ 18 := by
          intro v hv
          exact hb v (by simp only [List.mem_cons]; exact Or.inr (Or.inr hv))
        have hi := ih tail hl ht
        simp only [alternatingSum, Int.natCast_add, Int.natCast_one]
        omega

theorem charge18_bounds (Q : List Nat) (hlen : Q.length = 18)
    (hb : ∀ v ∈ Q, v ≤ 18) :
    (-162 : Int) ≤ alternatingSum Q ∧ alternatingSum Q ≤ 162 := by
  exact even_charge_bounds 9 Q hlen hb

theorem charge18_quotient_bounds (Q : List Nat) (hlen : Q.length = 18)
    (hb : ∀ v ∈ Q, v ≤ 18) :
    (-15 : Int) ≤ alternatingSum Q / 11 ∧ alternatingSum Q / 11 ≤ 14 := by
  have h := charge18_bounds Q hlen hb
  omega

/-- Tight canonical quotient range, without any restriction beyond the
original width/coefficient bounds and the stated residue. -/
theorem residue_iff_tight_quotient (Q : List Nat) (r : Nat)
    (hlen : Q.length = 18) (hb : ∀ v ∈ Q, v ≤ 18) (hr : r < 11) :
    alternatingSum Q % 11 = (r : Int) ↔
      ∃ z : Int, -15 ≤ z ∧ z ≤ 14 ∧ alternatingSum Q - r - 11 * z = 0 := by
  constructor
  · intro hmod
    refine ⟨alternatingSum Q / 11, ?_⟩
    have hz := charge18_quotient_bounds Q hlen hb
    omega
  · rintro ⟨z, _, _, he⟩
    omega

/-- The original fixed-P196 MILP quotient domain[-16,16] is also safe.
This matches its existing affine-row format exactly. -/
theorem residue_iff_original_quotient (Q : List Nat) (r : Nat)
    (hlen : Q.length = 18) (hb : ∀ v ∈ Q, v ≤ 18) (hr : r < 11) :
    alternatingSum Q % 11 = (r : Int) ↔
      ∃ z : Int, -16 ≤ z ∧ z ≤ 16 ∧ alternatingSum Q - r - 11 * z = 0 := by
  constructor
  · intro hmod
    obtain ⟨z, hzlo, hzhi, he⟩ := (residue_iff_tight_quotient Q r hlen hb hr).mp hmod
    exact ⟨z, by omega, by omega, he⟩
  · rintro ⟨z, _, _, he⟩
    omega

#print axioms charge18_bounds
#print axioms charge18_quotient_bounds
#print axioms residue_iff_tight_quotient
#print axioms residue_iff_original_quotient

end N152Audit
