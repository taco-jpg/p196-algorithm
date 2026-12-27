import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenNineteenSupport

/-!
SOURCE_ONLY_UNCOMPILED.
A symbolic next-column refinement on the SAME actual Eight17 history.
The original seventeen binders, fourteen premises and five implications remain.
Twenty and Nineteen are explicit pending source dependencies. No accepted
object is recompiled or replayed here, and no finite history model is executed.
All new reflected cuts are the actual U,T,R carries at L-12.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- Coordinates: U10,U11,Q11 and the three SAME reflected U,T,R cuts at L-12. -/
def qFourTwelfthRows : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(17, 4, 4, 1, 0, 1),
   (17, 5, 9, 0, 1, 0),
   (17, 5, 13, 1, 1, 0),
   (17, 6, 9, 1, 0, 0),
   (17, 6, 18, 0, 1, 1),
   (18, 7, 4, 0, 0, 1),
   (18, 8, 13, 0, 1, 0),
   (18, 8, 18, 1, 1, 1)]

def QFourTwelfthSupport (u x q a b c : Nat) : Prop :=
  (u, x, q, a, b, c) ∈ qFourTwelfthRows

private theorem small_carry (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := by
  omega

private theorem large_carry (x b : Nat) (hx : 10 ≤ x) (hX : x ≤ 18)
    (hb : b ≤ 1) : (x + b) / 10 = 1 := by
  omega

private theorem first_six_bounds (a y : Nat) (ha : a ≤ 1)
    (hy : y = (3 + a) % 10 + (3 + 0) % 10) :
    6 ≤ y ∧ y ≤ 7 := by
  omega

private theorem second_six_bounds (x a y : Nat)
    (hx : 6 ≤ x) (hX : x ≤ 7) (ha : a ≤ 1)
    (hy : y = (x + a) % 10 + (x + 1) % 10) :
    13 ≤ y ∧ y ≤ 16 := by
  omega

private theorem nine_emission (b r : Nat) (hb : b ≤ 1)
    (hr : r = (15 + 0) % 10 + (15 + b) % 10) :
    r = 10 + b := by
  omega

private theorem nine_join (b c r q : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (hr : r = 10 + b)
    (hq : q = (r + 1) % 10 + (r + c) % 10) (hq4 : q = 4) :
    b = 1 ∧ c = 1 ∧ r = 11 := by
  have hform : q = 1 + 2 * b + c := by
    rw [hr] at hq
    omega
  omega

/-- This is a structural filter of the already recorded nineteen rows. -/
private theorem q_four_filter :
    OuterElevenTenEightSeventeenNineteenSupport.nineteenRows.filter
      (fun p => decide (p.2.1 = 4)) =
      [(17, 4, 5, 0), (18, 4, 14, 1)] := by
  rfl

private theorem q_four_cases (u q9 q10 k : Nat)
    (h : OuterElevenTenEightSeventeenNineteenSupport.NineteenSupport u q9 q10 k)
    (hq9 : q9 = 4) :
    (u = 17 ∧ q10 = 5 ∧ k = 0) ∨
    (u = 18 ∧ q10 = 14 ∧ k = 1) := by
  have hm : (u, q9, q10, k) ∈
      OuterElevenTenEightSeventeenNineteenSupport.nineteenRows.filter
        (fun p => decide (p.2.1 = 4)) :=
    List.mem_filter.mpr ⟨h.1, decide_eq_true_eq.mpr hq9⟩
  rw [q_four_filter] at hm
  simp only [List.mem_cons, List.mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨hu, _hq9, hq10, hk⟩ | ⟨hu, _hq9, hq10, hk⟩
  · exact Or.inl ⟨hu, hq10, hk⟩
  · exact Or.inr ⟨hu, hq10, hk⟩

private theorem width_twelve (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 10 ≤ L) (hq0 : q 0 = 11)
    (hq9 : q 9 = 4) (hq10 : q 10 = 5 ∨ q 10 = 14) : 12 ≤ L := by
  have hc : L = 10 ∨ L = 11 ∨ 12 ≤ L := by omega
  rcases hc with h10 | h11 | h12
  · have hs := hq.2.2.2.1 0 hq.1
    have hi : L - 1 - 0 = 9 := by rw [h10]
    rw [hi, hq0, hq9] at hs
    exact False.elim ((by decide : (11 : Nat) ≠ 4) hs)
  · have hs := hq.2.2.2.1 0 hq.1
    have hi : L - 1 - 0 = 10 := by rw [h11]
    rw [hi, hq0] at hs
    rcases hq10 with h5 | h14
    · rw [h5] at hs
      exact False.elim ((by decide : (11 : Nat) ≠ 5) hs)
    · rw [h14] at hs
      exact False.elim ((by decide : (11 : Nat) ≠ 14) hs)
  · exact h12

/-- Prefix joins are derived from the supplied complete rows, without a prefix model. -/
private theorem prefix_links
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hL : 12 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (h6 : U 6 = 3) (h7 : U 7 = 4) (h8 : U 8 = 9) (h9 : U 9 = 17)
    (hcut : carry U (L - 10) = 1) (hq9 : Q U L 9 = 4) :
    T U L 9 = 15 ∧ R U L 9 = 11 ∧
    carry U 10 = 1 ∧ carry (T U L) 10 = 1 ∧ carry (R U L) 10 = 1 ∧
    Q U L 7 = 0 ∧ Q U L 8 = 0 := by
  have hi6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 12) hL
  have hi7 : 7 < L := Nat.lt_of_lt_of_le (by decide : 7 < 12) hL
  have hi8 : 8 < L := Nat.lt_of_lt_of_le (by decide : 8 < 12) hL
  have hi9 : 9 < L := Nat.lt_of_lt_of_le (by decide : 9 < 12) hL
  have hu6 : carry U 6 ≤ 1 :=
    carry_bounded U L hU.2.2.1 6 (Nat.le_of_lt hi6)
  have ht6 : carry (T U L) 6 ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 6 (Nat.le_of_lt hi6)
  have hr6 : carry (R U L) 6 ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 6 (Nat.le_of_lt hi6)
  have hb : carry (T U L) (L - 10) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hc : carry (R U L) (L - 10) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hUHigh9 : carry U (L - 9) = 1 := by
    have h := (folded_carry_transition U L 9 hi9 hU.2.2.2.1).2
    rw [h9] at h
    simpa only [Nat.sub_sub, hcut] using h
  have hUHigh8 : carry U (L - 8) = 1 := by
    have h := (folded_carry_transition U L 8 hi8 hU.2.2.2.1).2
    rw [h8] at h
    simpa only [Nat.sub_sub, hUHigh9] using h
  have hUHigh7 : carry U (L - 7) = 0 := by
    have h := (folded_carry_transition U L 7 hi7 hU.2.2.2.1).2
    rw [h7] at h
    simpa only [Nat.sub_sub, hUHigh8] using h
  have hULow7 : carry U 7 = 0 := by
    change (U 6 + carry U 6) / 10 = 0
    rw [h6]
    exact small_carry 3 _ (by decide) hu6
  have hULow8 : carry U 8 = 0 := by
    change (U 7 + carry U 7) / 10 = 0
    rw [h7, hULow7]
  have hULow9 : carry U 9 = 0 := by
    change (U 8 + carry U 8) / 10 = 0
    rw [h8, hULow8]
  have hULow10 : carry U 10 = 1 := by
    change (U 9 + carry U 9) / 10 = 1
    rw [h9, hULow9]
  have hT6 : 6 ≤ T U L 6 ∧ T U L 6 ≤ 7 := by
    have he : T U L 6 = (U 6 + carry U 6) % 10 +
        (U 6 + carry U (L - 7)) % 10 := by
      simpa only [T, Nat.sub_sub] using
        folded_emission_no_overflow U L 6 hi6 hU.2.2.2.1 hcU
    rw [h6, hUHigh7] at he
    exact first_six_bounds _ _ hu6 he
  have hT7 : T U L 7 = 9 := by
    have he : T U L 7 = (U 7 + carry U 7) % 10 +
        (U 7 + carry U (L - 8)) % 10 := by
      simpa only [T, Nat.sub_sub] using
        folded_emission_no_overflow U L 7 hi7 hU.2.2.2.1 hcU
    rw [h7, hULow7, hUHigh8] at he
    exact he
  have hT8 : T U L 8 = 9 := by
    have he : T U L 8 = (U 8 + carry U 8) % 10 +
        (U 8 + carry U (L - 9)) % 10 := by
      simpa only [T, Nat.sub_sub] using
        folded_emission_no_overflow U L 8 hi8 hU.2.2.2.1 hcU
    rw [h8, hULow8, hUHigh9] at he
    exact he
  have hT9 : T U L 9 = 15 := by
    have he : T U L 9 = (U 9 + carry U 9) % 10 +
        (U 9 + carry U (L - 10)) % 10 := by
      simpa only [T, Nat.sub_sub] using
        folded_emission_no_overflow U L 9 hi9 hU.2.2.2.1 hcU
    rw [h9, hULow9, hcut] at he
    exact he
  have hTLow7 : carry (T U L) 7 = 0 := by
    change (T U L 6 + carry (T U L) 6) / 10 = 0
    exact small_carry _ _ (Nat.le_trans hT6.2 (by decide)) ht6
  have hTLow8 : carry (T U L) 8 = 0 := by
    change (T U L 7 + carry (T U L) 7) / 10 = 0
    rw [hT7, hTLow7]
  have hTLow9 : carry (T U L) 9 = 0 := by
    change (T U L 8 + carry (T U L) 8) / 10 = 0
    rw [hT8, hTLow8]
  have hTLow10 : carry (T U L) 10 = 1 := by
    change (T U L 9 + carry (T U L) 9) / 10 = 1
    rw [hT9, hTLow9]
  have hTHigh9 : carry (T U L) (L - 9) = 1 := by
    have he : carry (T U L) (L - 9) =
        (T U L 9 + carry (T U L) (L - 10)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition (T U L) L 9 hi9 hT.2.2.2.1).2
    rw [hT9] at he
    exact he.trans (large_carry 15 _ (by decide) (by decide) hb)
  have hTHigh8 : carry (T U L) (L - 8) = 1 := by
    have he := (folded_carry_transition (T U L) L 8 hi8 hT.2.2.2.1).2
    rw [hT8] at he
    simpa only [Nat.sub_sub, hTHigh9] using he
  have hTHigh7 : carry (T U L) (L - 7) = 1 := by
    have he := (folded_carry_transition (T U L) L 7 hi7 hT.2.2.2.1).2
    rw [hT7] at he
    simpa only [Nat.sub_sub, hTHigh8] using he
  have hR6 : 13 ≤ R U L 6 ∧ R U L 6 ≤ 16 := by
    have he : R U L 6 = (T U L 6 + carry (T U L) 6) % 10 +
        (T U L 6 + carry (T U L) (L - 7)) % 10 := by
      simpa only [R, Nat.sub_sub] using
        folded_emission_no_overflow (T U L) L 6 hi6 hT.2.2.2.1 hcT
    rw [hTHigh7] at he
    exact second_six_bounds _ _ _ hT6.1 hT6.2 ht6 he
  have hR7 : R U L 7 = 9 := by
    have he : R U L 7 = (T U L 7 + carry (T U L) 7) % 10 +
        (T U L 7 + carry (T U L) (L - 8)) % 10 := by
      simpa only [R, Nat.sub_sub] using
        folded_emission_no_overflow (T U L) L 7 hi7 hT.2.2.2.1 hcT
    rw [hT7, hTLow7, hTHigh8] at he
    exact he
  have hR8 : R U L 8 = 9 := by
    have he : R U L 8 = (T U L 8 + carry (T U L) 8) % 10 +
        (T U L 8 + carry (T U L) (L - 9)) % 10 := by
      simpa only [R, Nat.sub_sub] using
        folded_emission_no_overflow (T U L) L 8 hi8 hT.2.2.2.1 hcT
    rw [hT8, hTLow8, hTHigh9] at he
    exact he
  have hR9form : R U L 9 = 10 + carry (T U L) (L - 10) := by
    have he : R U L 9 = (T U L 9 + carry (T U L) 9) % 10 +
        (T U L 9 + carry (T U L) (L - 10)) % 10 := by
      simpa only [R, Nat.sub_sub] using
        folded_emission_no_overflow (T U L) L 9 hi9 hT.2.2.2.1 hcT
    rw [hT9, hTLow9] at he
    exact nine_emission _ _ hb he
  have hRLow7 : carry (R U L) 7 = 1 := by
    change (R U L 6 + carry (R U L) 6) / 10 = 1
    exact large_carry _ _ (Nat.le_trans (by decide) hR6.1)
      (Nat.le_trans hR6.2 (by decide)) hr6
  have hRLow8 : carry (R U L) 8 = 1 := by
    change (R U L 7 + carry (R U L) 7) / 10 = 1
    rw [hR7, hRLow7]
  have hRLow9 : carry (R U L) 9 = 1 := by
    change (R U L 8 + carry (R U L) 8) / 10 = 1
    rw [hR8, hRLow8]
  have hQ9 : Q U L 9 = (R U L 9 + 1) % 10 +
      (R U L 9 + carry (R U L) (L - 10)) % 10 := by
    simpa only [Q, Nat.sub_sub, hRLow9] using
      folded_emission_no_overflow (R U L) L 9 hi9 hR.2.2.2.1 hcR
  obtain ⟨_hb1, hc1, hR9⟩ :=
    nine_join _ _ _ _ hb hc hR9form hQ9 hq9
  have hRLow10 : carry (R U L) 10 = 1 := by
    change (R U L 9 + carry (R U L) 9) / 10 = 1
    rw [hR9, hRLow9]
  have hRHigh9 : carry (R U L) (L - 9) = 1 := by
    have he := (folded_carry_transition (R U L) L 9 hi9 hR.2.2.2.1).2
    rw [hR9] at he
    simpa only [Nat.sub_sub, hc1] using he
  have hRHigh8 : carry (R U L) (L - 8) = 1 := by
    have he := (folded_carry_transition (R U L) L 8 hi8 hR.2.2.2.1).2
    rw [hR8] at he
    simpa only [Nat.sub_sub, hRHigh9] using he
  have hQ7 : Q U L 7 = 0 := by
    have he : Q U L 7 = (R U L 7 + carry (R U L) 7) % 10 +
        (R U L 7 + carry (R U L) (L - 8)) % 10 := by
      simpa only [Q, Nat.sub_sub] using
        folded_emission_no_overflow (R U L) L 7 hi7 hR.2.2.2.1 hcR
    rw [hR7, hRLow7, hRHigh8] at he
    exact he
  have hQ8 : Q U L 8 = 0 := by
    have he : Q U L 8 = (R U L 8 + carry (R U L) 8) % 10 +
        (R U L 8 + carry (R U L) (L - 9)) % 10 := by
      simpa only [Q, Nat.sub_sub] using
        folded_emission_no_overflow (R U L) L 8 hi8 hR.2.2.2.1 hcR
    rw [hR8, hRLow8, hRHigh9] at he
    exact he
  exact ⟨hT9, hR9, hULow10, hTLow10, hRLow10, hQ7, hQ8⟩

/-- The two remaining old rows fix the next reflected U,T,R cuts. -/
private theorem tenth_cuts (u a b c v w q : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hv : v = (u + 1) % 10 + (u + a) % 10)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hq : q = (w + 1) % 10 + (w + c) % 10)
    (hcase : (u = 17 ∧ q = 5) ∨ (u = 18 ∧ q = 14)) :
    (u = 17 ∧ q = 5 ∧ a = 0 ∧ b = 1 ∧ c = 0 ∧ v = 15 ∧ w = 12) ∨
    (u = 18 ∧ q = 14 ∧ a = 0 ∧ b = 1 ∧ c = 1 ∧ v = 17 ∧ w = 16) := by
  rcases hcase with ⟨hu, hq5⟩ | ⟨hu, hq14⟩
  · subst u
    have hvf : v = 15 + a := by omega
    have hwf : w = 11 + 2 * a + b := by
      rw [hvf] at hw
      omega
    have hqf : q = 3 + 4 * a + 2 * b + c := by
      rw [hwf] at hq
      omega
    exact Or.inl ⟨rfl, hq5, by omega, by omega, by omega, by omega, by omega⟩
  · subst u
    have hvf : v = 17 + a := by omega
    have hwf : w = 15 + 2 * a + b := by
      rw [hvf] at hw
      omega
    have hqf : q = 11 + 4 * a + 2 * b + c := by
      rw [hwf] at hq
      omega
    exact Or.inr ⟨rfl, hq14, by omega, by omega, by omega, by omega, by omega⟩

/-- Two actual high cuts and a small second successor restrict a single column. -/
private theorem high_pair_small
    (x a b y z : Nat) (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hX : (x + a) / 10 = 1)
    (hy : y = x % 10 + (x + a) % 10)
    (hY : (y + b) / 10 = 1)
    (hz : z = y % 10 + (y + b) % 10) (hsmall : z ≤ 9) :
    x = 9 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 := by
  have hxlo : 9 ≤ x := by omega
  by_cases h9 : x = 9
  · exact Or.inl h9
  · have h10 : 10 ≤ x := by omega
    have hxm : x % 10 = x - 10 := by omega
    have hxam : (x + a) % 10 = x + a - 10 := by omega
    rw [hxm, hxam] at hy
    have hylo : 9 ≤ y := by omega
    by_cases hy9 : y = 9
    · omega
    · have hy10 : 10 ≤ y := by omega
      have hy18 : y ≤ 18 := by omega
      have hym : y % 10 = y - 10 := by omega
      have hybm : (y + b) % 10 = y + b - 10 := by omega
      rw [hym, hybm] at hz
      omega

/-- The growth delay uses Q10 and its actual reflected cut, not a free bit. -/
private theorem growing_ports
    (v q a b x : Nat) (hq : q ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hcut : a = (q + b) / 10)
    (hx : x = (q + v / 10) % 10 + (v + a) % 10)
    (hX : x = 9 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17)
    (hv : v = 5 ∨ v = 14) :
    (v = 5 ∧ (q = 4 ∨ q = 9 ∨ q = 13 ∨ q = 18)) ∨
    (v = 14 ∧ (q = 4 ∨ q = 13 ∨ q = 18)) := by
  have haCases : a = 0 ∨ a = 1 := by omega
  rcases hv with hv5 | hv14
  · subst v
    apply Or.inl
    refine ⟨rfl, ?_⟩
    rcases haCases with ha0 | ha1
    · rw [ha0] at hcut hx
      rcases hX with h | h | h | h | h <;> omega
    · rw [ha1] at hcut hx
      rcases hX with h | h | h | h | h <;> omega
  · subst v
    apply Or.inr
    refine ⟨rfl, ?_⟩
    rcases haCases with ha0 | ha1
    · rw [ha0] at hcut hx
      rcases hX with h | h | h | h | h <;> omega
    · rw [ha1] at hcut hx
      rcases hX with h | h | h | h | h <;> omega

private theorem scalar_ports17
    (x a b c v w q : Nat) (hx : x ≤ 18) (hvB : v ≤ 18) (hwB : w ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (x + a) / 10 = 0)
    (hv : v = (x + 1) % 10 + (x + a) % 10)
    (hT : (v + b) / 10 = 1)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hR : (w + c) / 10 = 0)
    (hq : q = (w + 1) % 10 + (w + c) % 10)
    (hcover : q = 4 ∨ q = 9 ∨ q = 13 ∨ q = 18) :
    QFourTwelfthSupport 17 x q a b c := by
  have hx9 : x ≤ 9 := by omega
  have hx8 : x ≤ 8 := by
    have hsplit : x ≤ 8 ∨ x = 9 := by omega
    rcases hsplit with hgood | hxEq
    · exact hgood
    · have ha0 : a = 0 := by omega
      rw [hxEq, ha0] at hv
      have hv9 : v = 9 := by omega
      have hb1 : b = 1 := by omega
      rw [hv9, hb1] at hw
      have hw0 : w = 0 := by omega
      rw [hw0] at hq
      rcases hcover with h | h | h | h <;> omega
  have hvf : v = 2 * x + 1 + a := by omega
  have hv10 : 10 ≤ v := by
    have hsplit : 10 ≤ v ∨ v = 9 := by omega
    rcases hsplit with hgood | hv9
    · exact hgood
    · have hb1 : b = 1 := by omega
      rw [hv9, hb1] at hw
      have hw0 : w = 0 := by omega
      rw [hw0] at hq
      rcases hcover with h | h | h | h <;> omega
  have hwf : w + 20 = 2 * v + 1 + b := by omega
  have hw9 : w ≤ 9 := by omega
  have hforms : (w ≤ 8 ∧ q = 2 * w + 1 + c) ∨
      (w = 9 ∧ c = 0 ∧ q = 9) := by
    by_cases h9 : w = 9
    · exact Or.inr ⟨h9, by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  clear hU hv hT hw hR hq
  have hcases :
      (x = 4 ∧ q = 4 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
      (x = 5 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (x = 5 ∧ q = 13 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
      (x = 6 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
      (x = 6 ∧ q = 18 ∧ a = 0 ∧ b = 1 ∧ c = 1) := by
    rcases hforms with ⟨hw8, hqf⟩ | ⟨hw9eq, hc0, hq9⟩
    · rcases hcover with h | h | h | h <;> omega
    · omega
  rcases hcases with h | h | h | h | h
  all_goals rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals simp only [QFourTwelfthSupport, qFourTwelfthRows,
    List.mem_cons, List.mem_singleton, Prod.mk.injEq]
  all_goals omega

private theorem scalar_ports18
    (x a b c v w q : Nat) (hx : x ≤ 18) (hvB : v ≤ 18) (hwB : w ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (x + a) / 10 = 0)
    (hv : v = (x + 1) % 10 + (x + a) % 10)
    (hT : (v + b) / 10 = 1)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hR : (w + c) / 10 = 1)
    (hq : q = (w + 1) % 10 + (w + c) % 10)
    (hcover : q = 4 ∨ q = 13 ∨ q = 18) :
    QFourTwelfthSupport 18 x q a b c := by
  have hx9 : x ≤ 9 := by omega
  have hx8 : x ≤ 8 := by
    have hsplit : x ≤ 8 ∨ x = 9 := by omega
    rcases hsplit with hgood | hxEq
    · exact hgood
    · have ha0 : a = 0 := by omega
      rw [hxEq, ha0] at hv
      have hv9 : v = 9 := by omega
      have hb1 : b = 1 := by omega
      rw [hv9, hb1] at hw
      have hw0 : w = 0 := by omega
      omega
  have hvf : v = 2 * x + 1 + a := by omega
  have hv10 : 10 ≤ v := by
    have hsplit : 10 ≤ v ∨ v = 9 := by omega
    rcases hsplit with hgood | hv9
    · exact hgood
    · have hb1 : b = 1 := by omega
      rw [hv9, hb1] at hw
      have hw0 : w = 0 := by omega
      omega
  have hwf : w + 20 = 2 * v + 1 + b := by omega
  have hw10 : 10 ≤ w := by
    have hsplit : 10 ≤ w ∨ w = 9 := by omega
    rcases hsplit with hgood | hw9
    · exact hgood
    · have hc1 : c = 1 := by omega
      rw [hw9, hc1] at hq
      have hq0 : q = 0 := by omega
      rcases hcover with h | h | h <;> omega
  have hqf : q + 20 = 2 * w + 1 + c := by omega
  clear hU hv hT hw hR hq
  have hcases :
      (x = 7 ∧ q = 4 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
      (x = 8 ∧ q = 13 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
      (x = 8 ∧ q = 18 ∧ a = 1 ∧ b = 1 ∧ c = 1) := by
    rcases hcover with h | h | h <;> omega
  rcases hcases with h | h | h
  all_goals rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals simp only [QFourTwelfthSupport, qFourTwelfthRows,
    List.mem_cons, List.mem_singleton, Prod.mk.injEq]
  all_goals omega

private theorem zero_emission_small (a b y : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hy : y = (0 + a) % 10 + (0 + b) % 10) : y ≤ 2 := by
  omega

/-- The future restriction is transported through the SAME growing Q and nongrowing B,C. -/
private theorem future_ports
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 12 ≤ L)
    (hg : carry q L = 1)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hcB : carry (nextColumns q L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hq7 : q 7 = 0) (hq8 : q 8 = 0) (hq9 : q 9 = 4)
    (hcase : (q 10 = 5 ∧ carry q (L - 10) = 0) ∨
      (q 10 = 14 ∧ carry q (L - 10) = 1))
    (hplateau : OuterElevenTenEightSeventeenTwentySupport.NinePlateau
      (nextColumns q L) (L + 1))
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) 11 ≤ 9) :
    (q 10 = 5 ∧ (q 11 = 4 ∨ q 11 = 9 ∨ q 11 = 13 ∨ q 11 = 18)) ∨
    (q 10 = 14 ∧ (q 11 = 4 ∨ q 11 = 13 ∨ q 11 = 18)) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  let D := nextColumns C (L + 1)
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hcB, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hi7 : 7 < L := Nat.lt_of_lt_of_le (by decide : 7 < 12) hL
  have hi8 : 8 < L := Nat.lt_of_lt_of_le (by decide : 8 < 12) hL
  have hi9 : 9 < L := Nat.lt_of_lt_of_le (by decide : 9 < 12) hL
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 12) hL
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 12) hL
  have hiB8 : 8 < L + 1 := Nat.lt_trans hi8 (Nat.lt_succ_self L)
  have hiB11 : 11 < L + 1 := Nat.lt_trans hi11 (Nat.lt_succ_self L)
  have hqLow7 : carry q 7 ≤ 1 :=
    carry_bounded q L hq.2.2.1 7 (Nat.le_of_lt hi7)
  have hk : carry q (L - 10) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L - 10) (Nat.sub_le L 10)
  have ha : carry q (L - 11) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hb : carry q (L - 12) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L - 12) (Nat.sub_le L 12)
  have hQLow8 : carry q 8 = 0 := by
    change (q 7 + carry q 7) / 10 = 0
    rw [hq7]
    exact small_carry 0 _ (by decide) hqLow7
  have hQLow9 : carry q 9 = 0 := by
    change (q 8 + carry q 8) / 10 = 0
    rw [hq8, hQLow8]
  have hQLow10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9, hQLow9]
  have hQLow11 : carry q 11 = q 10 / 10 := by
    change (q 10 + carry q 10) / 10 = q 10 / 10
    rw [hQLow10, Nat.add_zero]
  have hQHigh9 : carry q (L - 9) = 0 := by
    have he : carry q (L - 9) = (q 9 + carry q (L - 10)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition q L 9 hi9 hq.2.2.2.1).2
    rw [hq9] at he
    exact he.trans (small_carry 4 _ (by decide) hk)
  have hQHigh8 : carry q (L - 8) = 0 := by
    have he := (folded_carry_transition q L 8 hi8 hq.2.2.2.1).2
    rw [hq8] at he
    simpa only [Nat.sub_sub, hQHigh9] using he
  have hd7 : extended q L (L - 8) = 0 := by
    simpa only [Nat.sub_sub, hq7, hQHigh8] using
      folded_delay_update q L 7 hi7 hq.2.2.2.1
  have hd8 : extended q L (L - 9) = 0 := by
    simpa only [Nat.sub_sub, hq8, hQHigh9] using
      folded_delay_update q L 8 hi8 hq.2.2.2.1
  have hd9 : extended q L (L - 10) = (q 9 + carry q (L - 10)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update q L 9 hi9 hq.2.2.2.1
  have hd10 : extended q L (L - 11) = (q 10 + carry q (L - 11)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update q L 10 hi10 hq.2.2.2.1
  have hB8 : B 8 = 0 := by
    simpa only [B, hq8, hQLow8, hd7] using
      folded_emission_overflow q L 8 hi8 hg
  have hB9 : B 9 = 4 := by
    simpa only [B, hq9, hQLow9, hd8] using
      folded_emission_overflow q L 9 hi9 hg
  have hB10 : B 10 = 9 := by
    have he : B 10 = q 10 % 10 + (4 + carry q (L - 10)) % 10 := by
      simpa only [B, hQLow10, Nat.add_zero, hd9, hq9] using
        folded_emission_overflow q L 10 hi10 hg
    rcases hcase with ⟨h5, h0⟩ | ⟨h14, h1⟩
    · rw [h5, h0] at he
      exact he
    · rw [h14, h1] at he
      exact he
  have hB11 : B 11 = (q 11 + q 10 / 10) % 10 +
      (q 10 + carry q (L - 11)) % 10 := by
    simpa only [B, hQLow11, hd10] using
      folded_emission_overflow q L 11 hi11 hg
  have hBLow8 : carry B 8 ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 8 (Nat.le_of_lt hiB8)
  have hBHigh9 : carry B ((L + 1) - 9) ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 9) (Nat.sub_le (L + 1) 9)
  have hCLow8 : carry C 8 ≤ 1 :=
    carry_bounded C (L + 1) hC.2.2.1 8 (Nat.le_of_lt hiB8)
  have hBLow9 : carry B 9 = 0 := by
    change (B 8 + carry B 8) / 10 = 0
    rw [hB8]
    exact small_carry 0 _ (by decide) hBLow8
  have hBLow10 : carry B 10 = 0 := by
    change (B 9 + carry B 9) / 10 = 0
    rw [hB9, hBLow9]
  have hBLow11 : carry B 11 = 0 := by
    change (B 10 + carry B 10) / 10 = 0
    rw [hB10, hBLow10]
  have hC8 : C 8 ≤ 2 := by
    have he : C 8 = (0 + carry B 8) % 10 +
        (0 + carry B ((L + 1) - 9)) % 10 := by
      simpa only [C, Nat.sub_sub, hB8] using
        folded_emission_no_overflow B (L + 1) 8 hiB8 hB.2.2.2.1 hcB
    exact zero_emission_small _ _ _ hBLow8 hBHigh9 he
  obtain ⟨_hB10old, _hBHigh10, _hCHigh10, hBHigh11, hCHigh11,
    hC9, hC10, _hD9, _hD10⟩ := hplateau
  have hCLow9 : carry C 9 = 0 := by
    change (C 8 + carry C 8) / 10 = 0
    exact small_carry _ _ (Nat.le_trans hC8 (by decide)) hCLow8
  have hCLow10 : carry C 10 = 0 := by
    change (C 9 + carry C 9) / 10 = 0
    rw [hC9, hCLow9]
  have hCLow11 : carry C 11 = 0 := by
    change (C 10 + carry C 10) / 10 = 0
    rw [hC10, hCLow10]
  have hBnext : carry B ((L + 1) - 12) ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 12)
      (Nat.sub_le (L + 1) 12)
  have hCnext : carry C ((L + 1) - 12) ≤ 1 :=
    carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 12)
      (Nat.sub_le (L + 1) 12)
  have hBrec : carry B ((L + 1) - 11) =
      (B 11 + carry B ((L + 1) - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition B (L + 1) 11 hiB11 hB.2.2.2.1).2
  have hC11 : C 11 = B 11 % 10 +
      (B 11 + carry B ((L + 1) - 12)) % 10 := by
    simpa only [C, Nat.sub_sub, hBLow11, Nat.add_zero] using
      folded_emission_no_overflow B (L + 1) 11 hiB11 hB.2.2.2.1 hcB
  have hCrec : carry C ((L + 1) - 11) =
      (C 11 + carry C ((L + 1) - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition C (L + 1) 11 hiB11 hC.2.2.2.1).2
  have hD11 : D 11 = C 11 % 10 +
      (C 11 + carry C ((L + 1) - 12)) % 10 := by
    simpa only [D, Nat.sub_sub, hCLow11, Nat.add_zero] using
      folded_emission_no_overflow C (L + 1) 11 hiB11 hC.2.2.2.1 hcC
  have hBCases := high_pair_small (B 11)
    (carry B ((L + 1) - 12)) (carry C ((L + 1) - 12)) (C 11) (D 11)
    (hB.2.2.1 11 hiB11) hBnext hCnext (hBrec.symm.trans hBHigh11)
    hC11 (hCrec.symm.trans hCHigh11) hD11 hsmall
  have hqrec : carry q (L - 11) = (q 11 + carry q (L - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition q L 11 hi11 hq.2.2.2.1).2
  have hq10 : q 10 = 5 ∨ q 10 = 14 := by
    rcases hcase with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  exact growing_ports (q 10) (q 11) (carry q (L - 11))
    (carry q (L - 12)) (B 11) (hq.2.2.1 11 hi11) ha hb hqrec hB11 hBCases hq10

private theorem physical_twelfth
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hL : 12 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (h6 : U 6 = 3) (h7 : U 7 = 4) (h8 : U 8 = 9) (h9 : U 9 = 17)
    (hcut : carry U (L - 10) = 1) (hq9 : Q U L 9 = 4)
    (hcase : (U 10 = 17 ∧ Q U L 10 = 5 ∧ carry (Q U L) (L - 10) = 0) ∨
      (U 10 = 18 ∧ Q U L 10 = 14 ∧ carry (Q U L) (L - 10) = 1))
    (hplateau : OuterElevenTenEightSeventeenTwentySupport.NinePlateau
      (nextColumns (Q U L) L) (L + 1))
    (hsmall : nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) 11 ≤ 9) :
    QFourTwelfthSupport (U 10) (U 11) (Q U L 11)
      (carry U (L - 12)) (carry (T U L) (L - 12)) (carry (R U L) (L - 12)) := by
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 12) hL
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 12) hL
  obtain ⟨_hT9, _hR9, hULow10, hTLow10, hRLow10, hQ7, hQ8⟩ :=
    prefix_links U L hU hT hR hL hcU hcT hcR h6 h7 h8 h9 hcut hq9
  have hshort : (U 10 = 17 ∧ Q U L 10 = 5) ∨
      (U 10 = 18 ∧ Q U L 10 = 14) := by
    rcases hcase with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr ⟨h.1, h.2.1⟩
  have hfuturecase : (Q U L 10 = 5 ∧ carry (Q U L) (L - 10) = 0) ∨
      (Q U L 10 = 14 ∧ carry (Q U L) (L - 10) = 1) := by
    rcases hcase with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have hfut := future_ports (Q U L) L hQ hL hg hB hcB hcC
    hQ7 hQ8 hq9 hfuturecase hplateau hsmall
  have ha10 : carry U (L - 11) ≤ 1 :=
    carry_bounded U L hU.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hb10 : carry (T U L) (L - 11) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hc10 : carry (R U L) (L - 11) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hT10 : T U L 10 = (U 10 + 1) % 10 +
      (U 10 + carry U (L - 11)) % 10 := by
    simpa only [T, Nat.sub_sub, hULow10] using
      folded_emission_no_overflow U L 10 hi10 hU.2.2.2.1 hcU
  have hR10 : R U L 10 = (T U L 10 + 1) % 10 +
      (T U L 10 + carry (T U L) (L - 11)) % 10 := by
    simpa only [R, Nat.sub_sub, hTLow10] using
      folded_emission_no_overflow (T U L) L 10 hi10 hT.2.2.2.1 hcT
  have hQ10 : Q U L 10 = (R U L 10 + 1) % 10 +
      (R U L 10 + carry (R U L) (L - 11)) % 10 := by
    simpa only [Q, Nat.sub_sub, hRLow10] using
      folded_emission_no_overflow (R U L) L 10 hi10 hR.2.2.2.1 hcR
  have hcuts := tenth_cuts (U 10) (carry U (L - 11))
    (carry (T U L) (L - 11)) (carry (R U L) (L - 11))
    (T U L 10) (R U L 10) (Q U L 10)
    ha10 hb10 hc10 hT10 hR10 hQ10 hshort
  have hUr : 10 ≤ U 10 ∧ U 10 ≤ 18 := by
    rcases hshort with ⟨hu, _⟩ | ⟨hu, _⟩
    · rw [hu]
      exact ⟨by decide, by decide⟩
    · rw [hu]
      exact ⟨by decide, by decide⟩
  have hTr : 10 ≤ T U L 10 ∧ T U L 10 ≤ 18 := by
    rcases hcuts with h | h
    · rw [h.2.2.2.2.2.1]
      exact ⟨by decide, by decide⟩
    · rw [h.2.2.2.2.2.1]
      exact ⟨by decide, by decide⟩
  have hRr : 10 ≤ R U L 10 ∧ R U L 10 ≤ 18 := by
    rcases hcuts with h | h
    · rw [h.2.2.2.2.2.2]
      exact ⟨by decide, by decide⟩
    · rw [h.2.2.2.2.2.2]
      exact ⟨by decide, by decide⟩
  have hULow11 : carry U 11 = 1 := by
    change (U 10 + carry U 10) / 10 = 1
    rw [hULow10]
    exact large_carry _ 1 hUr.1 hUr.2 (by decide)
  have hTLow11 : carry (T U L) 11 = 1 := by
    change (T U L 10 + carry (T U L) 10) / 10 = 1
    rw [hTLow10]
    exact large_carry _ 1 hTr.1 hTr.2 (by decide)
  have hRLow11 : carry (R U L) 11 = 1 := by
    change (R U L 10 + carry (R U L) 10) / 10 = 1
    rw [hRLow10]
    exact large_carry _ 1 hRr.1 hRr.2 (by decide)
  have ha : carry U (L - 12) ≤ 1 :=
    carry_bounded U L hU.2.2.1 (L - 12) (Nat.sub_le L 12)
  have hb : carry (T U L) (L - 12) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 12) (Nat.sub_le L 12)
  have hc : carry (R U L) (L - 12) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 12) (Nat.sub_le L 12)
  have hUrec : carry U (L - 11) = (U 11 + carry U (L - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition U L 11 hi11 hU.2.2.2.1).2
  have hTrec : carry (T U L) (L - 11) =
      (T U L 11 + carry (T U L) (L - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (T U L) L 11 hi11 hT.2.2.2.1).2
  have hRrec : carry (R U L) (L - 11) =
      (R U L 11 + carry (R U L) (L - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (R U L) L 11 hi11 hR.2.2.2.1).2
  have hT11 : T U L 11 = (U 11 + 1) % 10 +
      (U 11 + carry U (L - 12)) % 10 := by
    simpa only [T, Nat.sub_sub, hULow11] using
      folded_emission_no_overflow U L 11 hi11 hU.2.2.2.1 hcU
  have hR11 : R U L 11 = (T U L 11 + 1) % 10 +
      (T U L 11 + carry (T U L) (L - 12)) % 10 := by
    simpa only [R, Nat.sub_sub, hTLow11] using
      folded_emission_no_overflow (T U L) L 11 hi11 hT.2.2.2.1 hcT
  have hQ11 : Q U L 11 = (R U L 11 + 1) % 10 +
      (R U L 11 + carry (R U L) (L - 12)) % 10 := by
    simpa only [Q, Nat.sub_sub, hRLow11] using
      folded_emission_no_overflow (R U L) L 11 hi11 hR.2.2.2.1 hcR
  rcases hcuts with ⟨hu, hq10, ha0, hb1, hc0, _ht10, _hr10⟩ |
      ⟨hu, hq10, ha0, hb1, hc1, _ht10, _hr10⟩
  · rw [ha0] at hUrec
    rw [hb1] at hTrec
    rw [hc0] at hRrec
    rcases hfut with ⟨_hq5, hcover⟩ | ⟨hq14, _hcover⟩
    · rw [hu]
      exact scalar_ports17 (U 11) (carry U (L - 12))
        (carry (T U L) (L - 12)) (carry (R U L) (L - 12))
        (T U L 11) (R U L 11) (Q U L 11)
        (hU.2.2.1 11 hi11) (hT.2.2.1 11 hi11) (hR.2.2.1 11 hi11)
        ha hb hc hUrec.symm hT11 hTrec.symm hR11 hRrec.symm hQ11 hcover
    · exact False.elim ((by decide : (5 : Nat) ≠ 14) (hq10.symm.trans hq14))
  · rw [ha0] at hUrec
    rw [hb1] at hTrec
    rw [hc1] at hRrec
    rcases hfut with ⟨hq5, _hcover⟩ | ⟨_hq14, hcover⟩
    · exact False.elim ((by decide : (14 : Nat) ≠ 5) (hq10.symm.trans hq5))
    · rw [hu]
      exact scalar_ports18 (U 11) (carry U (L - 12))
        (carry (T U L) (L - 12)) (carry (R U L) (L - 12))
        (T U L 11) (R U L 11) (Q U L 11)
        (hU.2.2.1 11 hi11) (hT.2.2.1 11 hi11) (hR.2.2.1 11 hi11)
        ha hb hc hUrec.symm hT11 hTrec.symm hR11 hRrec.symm hQ11 hcover

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem actual_growing_data
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    :
    Admissible (L + 1) (nextColumns (Q (columnSum d L) L) L) ∧
    (∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
        (L + 1)) (L + 1) j ≤ 9) := by
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hcU
  have hcanR : Canonical (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (orbit 196 t))
      (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hBcan : Canonical (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) := by
    have h := canonical_next_overflow (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ
      (by rw [← hQrow]; exact hg)
    simpa only [← hQrow] using h
  have hBrow : nextColumns (Q (columnSum d L) L) L =
      columnSum (extended (Q (columnSum d L) L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hB : Admissible (L + 1) (nextColumns (Q (columnSum d L) L) L) := by
    have h := NormalizationBridge.canonical_admissible
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    simpa only [← hBrow] using h
  have hsmall := canonical_three_nongrowth_small
    (step (step (step (step (orbit 196 t)))))
    (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal7
  exact ⟨hB, by simpa only [← hBrow] using hsmall⟩

theorem actual196_0001000_ten_eight_seventeen_q_four_twelfth_support
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    OuterElevenTenEightSeventeenNineteenSupport.NineteenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 4 →
      OuterElevenTenEightSeventeenTwentySupport.NinePlateau
        (nextColumns (Q (columnSum d L) L) L) (L + 1) ∧
      QFourTwelfthSupport (columnSum d L 10) (columnSum d L 11)
        (Q (columnSum d L) L 11)
        (carry (columnSum d L) (L - 12))
        (carry (T (columnSum d L) L) (L - 12))
        (carry (R (columnSum d L) L) (L - 12))) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hNineteen :=
    OuterElevenTenEightSeventeenNineteenSupport.actual196_0001000_ten_eight_seventeen_nineteen_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hNineteen.1, ?_⟩
  intro hq9
  have hplateau := hNineteen.2 hq9
  refine ⟨hplateau, ?_⟩
  have hcase := q_four_cases (columnSum d L 10) (Q (columnSum d L) L 9)
    (Q (columnSum d L) L 10) (carry (Q (columnSum d L) L) (L - 10))
    hNineteen.1 hq9
  have hq10 : Q (columnSum d L) L 10 = 5 ∨ Q (columnSum d L) L 10 = 14 := by
    rcases hcase with h | h
    · exact Or.inl h.2.1
    · exact Or.inr h.2.1
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hT : Admissible L (T (columnSum d L) L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hU
  have hR : Admissible L (R (columnSum d L) L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hT
  have hQA : Admissible L (Q (columnSum d L) L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R (columnSum d L) L) L hR
  have hSeventeen :=
    OuterElevenTenEightFourNineSeventeen.actual196_0001000_ten_eight_four_nine_seventeen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨_hU10, hcut, _hQ6, _hQ9lo, _hQ9hi⟩ := hSeventeen
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive, hUsix, _hAzero, _hBzero, _hCone, _hDone,
        _hQthree, _hQfour, _hQfive, _hQlarge, hLten, _hNextCases,
        _a, _p, _V, _W, _ha, _hp, _hVeight, _hWV, _hLW, _hGrowA, _hGrowP,
        _hAP, _hPU, _hGrand, _hPred, _hPcut⟩ := hEight
      have hLtwelve := width_twelve (Q (columnSum d L) L) L hQA hLten hQ hq9 hq10
      have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 12) hLtwelve
      have hactual := actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
      have hsmall11 := hactual.2 11 (Nat.lt_trans hi11 (Nat.lt_succ_self L))
      exact physical_twelfth (columnSum d L) L hU hT hR hQA hLtwelve
        hcU hcT hcR hg hactual.1 h0 h1 hUsix hUseven hUeight hUnine
        hcut hq9 hcase hplateau hsmall11
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

#print axioms actual196_0001000_ten_eight_seventeen_q_four_twelfth_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
