import P196.Boundaries.Scalar240.Charges.PhaseCharge

/-! A bounded quotient interface for the existing phase-charge theorem.
No cap, new query, exclusion, or SAT-encoder correctness is asserted. -/
namespace W20ScalarT240.ChargeQuotient
open Agent2Exterior
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def splitCharge : List Nat → Nat × Nat
  | [] => (0, 0)
  | a :: xs => (a + (splitCharge xs).2, (splitCharge xs).1)

theorem splitCharge_alt (xs : List Nat) :
    alternatingSum xs = ((splitCharge xs).1 : Int) - (splitCharge xs).2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [alternatingSum, splitCharge] at *
    omega

theorem splitCharge_bounds (xs : List Nat) (hb : ∀ x ∈ xs, x ≤ 18) :
    (splitCharge xs).1 ≤ 18 * ((xs.length + 1) / 2) ∧
    (splitCharge xs).2 ≤ 18 * (xs.length / 2) := by
  induction xs with
  | nil => simp [splitCharge]
  | cons a xs ih =>
    have ha : a ≤ 18 := hb a (by simp)
    have ht : ∀ x ∈ xs, x ≤ 18 := by
      intro x hx
      exact hb x (by simp [hx])
    have hs := ih ht
    simp only [splitCharge, List.length_cons]
    constructor <;> omega

theorem bounded_quotient_iff (E O q : Nat)
    (hE : E ≤ 216) (hO : O ≤ 198) (hq : q < 11) :
    ((E : Int) - (O : Int)) % 11 = (q : Int) ↔
      ∃ k : Fin 38, E + 198 = O + 11 * k.val + q := by
  constructor
  · intro hm
    let d := E + 198 - O
    have hd : d ≤ 414 := by dsimp [d]; omega
    have hr : d % 11 = q := by dsimp [d]; omega
    refine ⟨⟨d / 11, by omega⟩, ?_⟩
    have hh := Nat.mod_add_div d 11
    dsimp only
    dsimp [d] at *
    omega
  · rintro ⟨k, hk⟩
    omega

theorem caps_charge_quotient (rows : List (List Nat))
    (h : capsB 23 rows = true) (t : Nat) (ht : t < 240) :
    ∃ k : Fin 38,
      (splitCharge (rows.getD t [])).1 + 198 =
      (splitCharge (rows.getD t [])).2 + 11 * k.val +
        oddWidthCharges.getD t 0 := by
  have hc := h
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  have he := List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨_, hlen⟩, _⟩, hb⟩, _⟩, _⟩, _⟩, _⟩
  have hb' : ∀ x ∈ rows.getD t [], x ≤ 18 := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using hb
  have hs := splitCharge_bounds (rows.getD t []) hb'
  rw [hlen] at hs
  have hE : (splitCharge (rows.getD t [])).1 ≤ 216 := by omega
  have hO : (splitCharge (rows.getD t [])).2 ≤ 198 := by omega
  have hq := caps_phase_charge_table 23 rows h t ht
  change alternatingSum (rows.getD t []) % 11 =
    (oddWidthCharges.getD t 0 : Int) at hq
  have hqbound : oddWidthCharges.getD t 0 < 11 := by omega
  rw [splitCharge_alt] at hq
  exact (bounded_quotient_iff _ _ _ hE hO hqbound).mp hq

end W20ScalarT240.ChargeQuotient
