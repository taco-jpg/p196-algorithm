import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthCarryBoundary

/-!
SOURCE_ONLY_UNCOMPILED. A SAME-row continuation of the accepted Ten-ninth
carry boundary. The incoming history is the existing TenFifthSamePredecessors
history; the new restriction joins its two actual growth edges to the same
later-palindrome carry boundary. No reachability or contradiction is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

open DecimalDigits FoldedDecimal Lychrel196
open OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option stderrAsMessages false

/-- Correlated next coefficient and SAME Q sixth-index coefficient. -/
def EightNextCases (x k : Nat) : Prop :=
  (x = 4 ∧ (k = 9 ∨ k = 10)) ∨
  (x = 6 ∧ k = 9) ∨
  (x = 7 ∧ (k = 9 ∨ k = 10)) ∨
  (x = 8 ∧ k = 10) ∨
  (x = 9 ∧ (k = 10 ∨ k = 14)) ∨
  ((x = 10 ∨ x = 11) ∧ k = 11)

private theorem incoming_eight_forces_nine
    (z v u a : Nat) (hz : z ≤ 18) (hv : v ≤ 1) (hl : 7 ≤ z)
    (hu : u = (z + 1) / 10) (ha : a = (z + v) / 10)
    (he : 8 + 10 * (u + 1) = z + 18 + a) :
    z = 9 ∧ u = 1 ∧ a = 1 ∧ v = 1 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_eight_forces_nine:start"
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_eight_forces_nine:before_low_bit"
  have hu_cases : u = 0 ∨ u = 1 := by omega
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_eight_forces_nine:after_low_bit"
  have ha_cases : a = 0 ∨ a = 1 := by omega
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_eight_forces_nine:before_four_cases"
  rcases hu_cases with rfl | rfl <;>
    rcases ha_cases with rfl | rfl <;> omega
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_eight_forces_nine:end"

private theorem incoming_nine_from_seven
    (z v u a : Nat) (hz : z ≤ 18) (hv : v ≤ 1)
    (hu : u = z / 10) (ha : a = (z + v) / 10)
    (he : 9 + 10 * u = z + 7 + a) :
    z = 2 ∨ z = 11 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_nine_from_seven:start"
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_nine_from_seven:before_low_bit"
  have hu_cases : u = 0 ∨ u = 1 := by omega
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_nine_from_seven:after_low_bit"
  have ha_cases : a = 0 ∨ a = 1 := by omega
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_nine_from_seven:before_four_cases"
  rcases hu_cases with rfl | rfl <;>
    rcases ha_cases with rfl | rfl <;> omega
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_nine_from_seven:end"

private theorem delayed_two_or_eleven (z v : Nat)
    (hz : z = 2 ∨ z = 11) (hv : v ≤ 1) :
    (z + v) % 10 ≤ 3 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: delayed_two_or_eleven:start"
  rcases hz with rfl | rfl <;> omega
  dbg_trace "P196_TEN_EIGHT_STAGE: delayed_two_or_eleven:end"

private theorem small_delayed_sum (z w v : Nat) (hv : v ≤ 3) :
    (z + w) % 10 + v ≤ 12 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: small_delayed_sum:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: small_delayed_sum:end"

private theorem high_one_lower (z v : Nat)
    (hv : v ≤ 1) (h : 1 = (z + v) / 10) : 9 ≤ z := by
  dbg_trace "P196_TEN_EIGHT_STAGE: high_one_lower:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: high_one_lower:end"

private theorem six_or_seven (L : Nat) (h : 6 ≤ L) : L = 6 ∨ 7 ≤ L := by
  dbg_trace "P196_TEN_EIGHT_STAGE: six_or_seven:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: six_or_seven:end"

private theorem second_predecessor_index (t : Nat) (ht : 5 ≤ t) :
    t - 2 + 1 = t - 1 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: second_predecessor_index:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: second_predecessor_index:end"

private theorem actual_width_six_age
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 6 ≤ L) : 5 ≤ t := by
  dbg_trace "P196_TEN_EIGHT_STAGE: actual_width_six_age:start"
  obtain ⟨f, N, hf, _hlower, hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hwidth, _hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) f d N L hf hcan
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: actual_width_six_age:end"

private theorem grand_width_seven
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 6 ≤ V)
    (hAone : A 1 = 16) (hAfour : A 4 = 7) : 7 ≤ V := by
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_width_seven:start"
  rcases six_or_seven V hV with hV6 | hV7
  · have hs := hA.2.2.2.1 1 (Nat.lt_of_lt_of_le (by decide : 1 < 6) hV)
    have h14 : A 1 = A 4 := by simpa only [hV6] using hs
    exact False.elim ((by decide : (16 : Nat) ≠ 7)
      (hAone.symm.trans (h14.trans hAfour)))
  · exact hV7
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_width_seven:end"

private theorem seven_delayed_lower (z a : Nat) (ha : a ≤ 1) :
    7 ≤ (z + 0) % 10 + (7 + a) % 10 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: seven_delayed_lower:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: seven_delayed_lower:end"

private theorem grand_incoming_fifth_lower
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 7 ≤ V)
    (hg : carry A V = 1) (hAfour : A 4 = 7)
    (hAlow5 : carry A 5 = 0) :
    7 ≤ nextColumns A V 5 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_incoming_fifth_lower:start"
  have hi4 : 4 < V := Nat.lt_of_lt_of_le (by decide : 4 < 7) hV
  have hi5 : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hV
  have hindex4 : V - 1 - 4 = V - 5 := Nat.sub_sub V 1 4
  have hDelay := folded_delay_update A V 4 hi4 hA.2.2.2.1
  have hDelay' : extended A V (V - 5) =
      (7 + carry A (V - 5)) % 10 := by
    simpa only [hindex4, hAfour] using hDelay
  have hEmit := folded_emission_overflow A V 5 hi5 hg
  rw [hAlow5, hDelay'] at hEmit
  rw [hEmit]
  exact seven_delayed_lower (A 5) (carry A (V - 5))
    (carry_bounded A V hA.2.2.1 (V - 5) (Nat.sub_le V 5))
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_incoming_fifth_lower:end"

private theorem incoming_eight_seventh_data
    (P : Nat → Nat) (W : Nat) (hP : Admissible W P) (hW : 7 ≤ W)
    (hg : carry P W = 1) (hPfour : P 4 = 17)
    (hPlow5 : carry P 5 = 1) (hPhigh4 : carry P (W - 4) = 1)
    (hCurrentFive : nextColumns P W 5 = 8) (hPfiveLower : 7 ≤ P 5) :
    P 5 = 9 ∧ carry P 6 = 1 ∧ carry P (W - 6) = 1 ∧
      nextColumns P W 6 = (P 6 + 1) % 10 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_eight_seventh_data:start"
  have hi5 : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 7) hW
  have hi6 : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) hW
  have hindex4 : W - 5 + 1 = W - 4 := by omega
  have hindex5 : W - 1 - 5 = W - 6 := Nat.sub_sub W 1 5
  have hEq := next_column_overflow_interior P W 5
    (by decide) hi5 hP.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, hindex4,
    hCurrentFive, hPfour, hPlow5, hPhigh4] at hEq
  have hEq' :
      8 + 10 * (carry P 6 + 1) =
        P 5 + 18 + carry P (W - 5) := by
    simpa only [Nat.add_assoc (P 5) 17 1] using hEq
  have hLow6 : carry P 6 = (P 5 + 1) / 10 := by
    change (P 5 + carry P 5) / 10 = (P 5 + 1) / 10
    rw [hPlow5]
  have hHigh5 := (folded_carry_transition P W 5 hi5 hP.2.2.2.1).2
  rw [hindex5] at hHigh5
  have hBound5 := hP.2.2.1 5 hi5
  have hHigh6Bound :=
    carry_bounded P W hP.2.2.1 (W - 6) (Nat.sub_le W 6)
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_eight_seventh_data:before_scalar_join"
  obtain ⟨hPfive, hPlow6, _hPhigh5, hPhigh6⟩ :=
    incoming_eight_forces_nine (P 5) (carry P (W - 6))
      (carry P 6) (carry P (W - 5))
      hBound5 hHigh6Bound hPfiveLower hLow6 hHigh5 hEq'
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_eight_seventh_data:after_scalar_join"
  have hDelay := folded_delay_update P W 5 hi5 hP.2.2.2.1
  rw [hindex5, hPfive, hPhigh6] at hDelay
  have hDelayZero : extended P W (W - 6) = 0 := hDelay
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_eight_seventh_data:before_overflow_emission"
  have hEmit := folded_emission_overflow P W 6 hi6 hg
  rw [hPlow6, hDelayZero] at hEmit
  have hSix : nextColumns P W 6 = (P 6 + 1) % 10 := by
    simpa only [Nat.add_zero] using hEmit
  exact ⟨hPfive, hPlow6, hPhigh6, hSix⟩
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_eight_seventh_data:end"

private theorem grand_incoming_nine_seventh_bound
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 7 ≤ V)
    (hg : carry A V = 1) (hAfour : A 4 = 7)
    (hAlow5 : carry A 5 = 0) (hAhigh4 : carry A (V - 4) = 0)
    (hCurrentFive : nextColumns A V 5 = 9) :
    nextColumns A V 6 ≤ 12 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_incoming_nine_seventh_bound:start"
  have hi5 : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hV
  have hi6 : 6 < V := Nat.lt_of_lt_of_le (by decide : 6 < 7) hV
  have hindex4 : V - 5 + 1 = V - 4 := by omega
  have hindex5 : V - 1 - 5 = V - 6 := Nat.sub_sub V 1 5
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_incoming_nine_seventh_bound:before_overflow_equation"
  have hEq := next_column_overflow_interior A V 5
    (by decide) hi5 hA.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, hindex4,
    hCurrentFive, hAfour, hAlow5, hAhigh4] at hEq
  have hEq' : 9 + 10 * carry A 6 = A 5 + 7 + carry A (V - 5) := by
    simpa only [Nat.add_zero] using hEq
  have hLow6 : carry A 6 = A 5 / 10 := by
    change (A 5 + carry A 5) / 10 = A 5 / 10
    rw [hAlow5, Nat.add_zero]
  have hHigh5 := (folded_carry_transition A V 5 hi5 hA.2.2.2.1).2
  rw [hindex5] at hHigh5
  have hHigh6Bound :=
    carry_bounded A V hA.2.2.1 (V - 6) (Nat.sub_le V 6)
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_incoming_nine_seventh_bound:before_scalar_join"
  have hAfive := incoming_nine_from_seven (A 5) (carry A (V - 6))
    (carry A 6) (carry A (V - 5))
    (hA.2.2.1 5 hi5) hHigh6Bound hLow6 hHigh5 hEq'
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_incoming_nine_seventh_bound:after_scalar_join"
  have hDelay := folded_delay_update A V 5 hi5 hA.2.2.2.1
  have hDelay' : extended A V (V - 6) = (A 5 + carry A (V - 6)) % 10 := by
    simpa only [hindex5] using hDelay
  have hDelayBound : extended A V (V - 6) ≤ 3 := by
    rw [hDelay']
    exact delayed_two_or_eleven _ _ hAfive hHigh6Bound
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_incoming_nine_seventh_bound:before_overflow_emission"
  have hEmit := folded_emission_overflow A V 6 hi6 hg
  rw [hEmit]
  exact small_delayed_sum (A 6) (carry A 6) (extended A V (V - 6)) hDelayBound
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_incoming_nine_seventh_bound:end"

private theorem ten_ninth_low_six
    (U : Nat → Nat)
    (hUzero : U 0 = 1) (hUone : U 1 = 7) (hUtwo : U 2 = 15)
    (hUthree : U 3 = 10) (hUfour : U 4 = 9) (hUfive : U 5 = 8) :
    carry U 5 = 1 ∧ carry U 6 = 0 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: ten_ninth_low_six:start"
  have h1 : carry U 1 = 0 := by
    change (U 0 + 0) / 10 = 0
    rw [hUzero]
  have h2 : carry U 2 = 0 := by
    change (U 1 + carry U 1) / 10 = 0
    rw [hUone, h1]
  have h3 : carry U 3 = 1 := by
    change (U 2 + carry U 2) / 10 = 1
    rw [hUtwo, h2]
  have h4 : carry U 4 = 1 := by
    change (U 3 + carry U 3) / 10 = 1
    rw [hUthree, h3]
  have h5 : carry U 5 = 1 := by
    change (U 4 + carry U 4) / 10 = 1
    rw [hUfour, h4]
  have h6 : carry U 6 = 0 := by
    change (U 5 + carry U 5) / 10 = 0
    rw [hUfive, h5]
  exact ⟨h5, h6⟩
  dbg_trace "P196_TEN_EIGHT_STAGE: ten_ninth_low_six:end"

private theorem seventeen_bit_div (v : Nat) (hv : v ≤ 1) :
    (17 + v) / 10 = 1 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: seventeen_bit_div:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: seventeen_bit_div:end"

private theorem seventeen_emission_carry (v w : Nat)
    (hv : v ≤ 1) (hw : w ≤ 1) :
    ((17 + v) % 10 + (17 + 0) % 10 + w) / 10 = 1 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: seventeen_emission_carry:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: seventeen_emission_carry:end"

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: seven_index:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: seven_index:end"

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: bit_cases:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: bit_cases:end"

private theorem exact_twelve (x : Nat) (hlo : 9 ≤ x) (hhi : x ≤ 12)
    (hmod : (x + 1) % 10 = 3) : x = 12 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: exact_twelve:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: exact_twelve:end"

private theorem grand_twelve_scalar (z x v w : Nat)
    (hz : z = 2 ∨ z = 11) (hx : x ≤ 18)
    (hv : v ≤ 1) (hw : w ≤ 1)
    (hvx : v = (x + w) / 10)
    (he : (x + z / 10) % 10 + (z + v) % 10 = 12) :
    z = 2 ∧ x = 9 ∧ v = 1 ∧ w = 1 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_twelve_scalar:start"
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_twelve_scalar:before_scalar_cases"
  rcases hz with rfl | rfl <;>
    rcases bit_cases v hv with rfl | rfl <;>
    rcases bit_cases w hw with rfl | rfl <;> omega
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_twelve_scalar:end"

private theorem mod_ten_upper (x : Nat) : x % 10 ≤ 9 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: mod_ten_upper:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: mod_ten_upper:end"

private theorem incoming_next_bounds (p v g x : Nat)
    (hp : p ≤ 9) (hv : v ≤ 1)
    (hg : g = (p + v) / 10)
    (hx : x = (p + 1) % 10 + (12 + g) % 10) :
    2 ≤ x ∧ x ≤ 11 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_next_bounds:start"
  by_cases hp9 : p = 9
  · subst p
    rcases bit_cases v hv with rfl | rfl <;> simp_all
  · have hp8 : p ≤ 8 := by omega
    have hg0 : g = 0 := by omega
    rw [hg0] at hx
    omega
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_next_bounds:end"

private theorem two_width_increments (V W L : Nat)
    (hV : 8 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1) :
    10 ≤ L := by
  dbg_trace "P196_TEN_EIGHT_STAGE: two_width_increments:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: two_width_increments:end"

private theorem eight_or_more (V : Nat) (hV : 7 ≤ V) :
    V = 7 ∨ 8 ≤ V := by
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_or_more:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_or_more:end"

private theorem seventh_low_small (a : Nat) (ha : a ≤ 1) :
    (6 + a + 1) / 10 = 0 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: seventh_low_small:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: seventh_low_small:end"

private theorem seventh_low_large (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (13 + 2 * a + b + 1) / 10 = 1 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: seventh_low_large:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: seventh_low_large:end"

private theorem seventh_formula (a b c y r k : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hy : y = 3 % 10 + (3 + a) % 10)
    (hr : r = (y + 1) % 10 + (y + b) % 10)
    (hk : k = (r + 1) % 10 + (r + c) % 10) :
    y = 6 + a ∧ r = 13 + 2 * a + b ∧ k = 7 + 4 * a + 2 * b + c := by
  dbg_trace "P196_TEN_EIGHT_STAGE: seventh_formula:start"
  rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    dbg_trace "P196_TEN_EIGHT_STAGE: seventh_formula:before_closed_leaf" <;>
    subst y <;> subst r <;> subst k <;> decide
  dbg_trace "P196_TEN_EIGHT_STAGE: seventh_formula:end"

private theorem seventh_upper (a b c k : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hk : k = 7 + 4 * a + 2 * b + c) : k ≤ 14 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: seventh_upper:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: seventh_upper:end"

private theorem nine_to_fourteen_cases (k : Nat) (hlo : 9 ≤ k) (hhi : k ≤ 14) :
    k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: nine_to_fourteen_cases:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: nine_to_fourteen_cases:end"

private theorem compatible_nine_mod (k : Nat) (hlo : 9 ≤ k) (hhi : k ≤ 14)
    (hcompat : Compatible 9 (k % 10)) :
    k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: compatible_nine_mod:start"
  rcases nine_to_fourteen_cases k hlo hhi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    dbg_trace "P196_TEN_EIGHT_STAGE: compatible_nine_mod:before_compatible_simp" <;>
    simp_all [Compatible, labelClass]
  dbg_trace "P196_TEN_EIGHT_STAGE: compatible_nine_mod:end"

private theorem two_to_eleven_cases (x : Nat) (hlo : 2 ≤ x) (hhi : x ≤ 11) :
    x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
      x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: two_to_eleven_cases:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: two_to_eleven_cases:end"

/-- A closed Boolean certificate covers exactly the ten-by-sixteen scalar inputs. -/
private theorem eight_next_scalar (x u v w z a b c d y r q k : Nat)
    (hxlo : 2 ≤ x) (hxhi : x ≤ 11)
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (hz : z ≤ 1)
    (ha : a = (x + u) / 10)
    (hy : y = x % 10 + (x + u) % 10)
    (hb : b = (y + v) / 10)
    (hr : r = y % 10 + (y + v) % 10)
    (hc : c = (r + w) / 10)
    (hq : q = (r + 1) % 10 + (r + w) % 10)
    (hd : d = (q + z) / 10)
    (hk : k = 7 + 4 * a + 2 * b + c)
    (hcut : 1 = (k + d) / 10)
    (hallowed : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14) :
    EightNextCases x k := by
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:start"
  let test (xx uu vv ww zz : Nat) : Bool :=
    let aa := (xx + uu) / 10
    let yy := xx % 10 + (xx + uu) % 10
    let bb := (yy + vv) / 10
    let rr := yy % 10 + (yy + vv) % 10
    let cc := (rr + ww) / 10
    let qq := (rr + 1) % 10 + (rr + ww) % 10
    let dd := (qq + zz) / 10
    let kk := 7 + 4 * aa + 2 * bb + cc
    !decide (1 = (kk + dd) / 10) ||
      (!(decide (kk = 9) || decide (kk = 10) ||
          decide (kk = 11) || decide (kk = 14)) ||
        ((decide (xx = 4) && (decide (kk = 9) || decide (kk = 10))) ||
         (decide (xx = 6) && decide (kk = 9)) ||
         (decide (xx = 7) && (decide (kk = 9) || decide (kk = 10))) ||
         (decide (xx = 8) && decide (kk = 10)) ||
         (decide (xx = 9) && (decide (kk = 10) || decide (kk = 14))) ||
         ((decide (xx = 10) || decide (xx = 11)) && decide (kk = 11))))
  have hTable : ∀ (xx : Fin 10) (uu vv ww zz : Fin 2),
      test (xx.val + 2) uu.val vv.val ww.val zz.val = true := by
    clear hxlo hxhi hu hv hw hz ha hy hb hr hc hq hd hk hcut hallowed
    clear x u v w z a b c d y r q k
    dsimp only [test]
    decide
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:finite_certificate"
  have hh := hTable
    ⟨x - 2, Nat.lt_succ_of_le (Nat.sub_le_sub_right hxhi 2)⟩
    ⟨u, Nat.lt_succ_of_le hu⟩ ⟨v, Nat.lt_succ_of_le hv⟩
    ⟨w, Nat.lt_succ_of_le hw⟩ ⟨z, Nat.lt_succ_of_le hz⟩
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:applied_certificate"
  have hx : x - 2 + 2 = x := Nat.sub_add_cancel hxlo
  change test (x - 2 + 2) u v w z = true at hh
  rw [hx] at hh
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:before_scalar_rewrite"
  simp only [test, ← ha, ← hy, ← hb, ← hr, ← hc, ← hq, ← hd, ← hk] at hh
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:after_scalar_rewrite"
  have hct : decide (1 = (k + d) / 10) = true := decide_eq_true hcut
  have hat : (decide (k = 9) || decide (k = 10) ||
      decide (k = 11) || decide (k = 14)) = true := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using hallowed
  simp only [hct, hat, Bool.not_true, Bool.false_or] at hh
  simpa only [EightNextCases, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, or_assoc, and_assoc] using hh
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_scalar:end"

private theorem q_low_six (q : Nat → Nat)
    (h0 : q 0 = 11) (h1 : q 1 = 2) (h2 : q 2 = 7)
    (h3 : q 3 = 9) (h4 : q 4 = 9) (h5 : q 5 = 9) :
    carry q 5 = 0 ∧ carry q 6 = 0 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: q_low_six:start"
  have hc1 : carry q 1 = 1 := by
    change (q 0 + carry q 0) / 10 = 1
    rw [h0]
    rfl
  have hc2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [h1, hc1]
    rfl
  have hc3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [h2, hc2]
    rfl
  have hc4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [h3, hc3]
    rfl
  have hc5 : carry q 5 = 0 := by
    change (q 4 + carry q 4) / 10 = 0
    rw [h4, hc4]
    rfl
  have hc6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [h5, hc5]
    rfl
  exact ⟨hc5, hc6⟩
  dbg_trace "P196_TEN_EIGHT_STAGE: q_low_six:end"

private theorem eight_next_lower (x k : Nat) (h : EightNextCases x k) : 4 ≤ x := by
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_lower:start"
  rcases h with h4 | h6 | h7 | h8 | h9 | h1011 <;> omega
  dbg_trace "P196_TEN_EIGHT_STAGE: eight_next_lower:end"

private theorem incoming_exact_coordinate (a p v g x : Nat)
    (haLo : 9 ≤ a) (haHi : a ≤ 18) (hv : v ≤ 1) (hxLo : 4 ≤ x)
    (hp : p = a % 10) (hg : g = (p + v) / 10)
    (hx : x = (p + 1) % 10 + (12 + g) % 10) :
    a = x + 7 ∧ p = x - 3 ∧ g = 0 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_exact_coordinate:start"
  by_cases ha9 : a = 9
  · subst a
    rcases bit_cases v hv with rfl | rfl <;>
      subst p <;> subst g <;> simp_all
  · have ha10 : 10 ≤ a := by omega
    have hp8 : p ≤ 8 := by omega
    have hg0 : g = 0 := by omega
    rw [hg0] at hx
    omega
  dbg_trace "P196_TEN_EIGHT_STAGE: incoming_exact_coordinate:end"

private theorem first_five_coordinates (q : Nat → Nat) (a b c d e : Nat)
    (h : [q 0, q 1, q 2, q 3, q 4] = [a, b, c, d, e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  dbg_trace "P196_TEN_EIGHT_STAGE: first_five_coordinates:start"
  have h0 := List.cons.inj h
  have h1 := List.cons.inj h0.2
  have h2 := List.cons.inj h1.2
  have h3 := List.cons.inj h2.2
  have h4 := List.cons.inj h3.2
  exact ⟨h0.1, h1.1, h2.1, h3.1, h4.1⟩
  dbg_trace "P196_TEN_EIGHT_STAGE: first_five_coordinates:end"

/-- The established incoming-nine equation plus the actual next value twelve. -/
private theorem grand_twelve_data
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 7 ≤ V)
    (hg : carry A V = 1) (hAfour : A 4 = 7)
    (hAlow5 : carry A 5 = 0) (hAhigh4 : carry A (V - 4) = 0)
    (hCurrentFive : nextColumns A V 5 = 9)
    (hCurrentSix : nextColumns A V 6 = 12) :
    A 5 = 2 ∧ A 6 = 9 ∧ carry A (V - 6) = 1 ∧ carry A (V - 7) = 1 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_twelve_data:start"
  have hi5 : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hV
  have hi6 : 6 < V := Nat.lt_of_lt_of_le (by decide : 6 < 7) hV
  have hindex4 : V - 5 + 1 = V - 4 := by omega
  have hindex5 : V - 1 - 5 = V - 6 := Nat.sub_sub V 1 5
  have hindex6 : V - 1 - 6 = V - 7 := Nat.sub_sub V 1 6
  have hEq := next_column_overflow_interior A V 5
    (by decide) hi5 hA.2.2.2.1 hg
  rw [show 5 - 1 = 4 from rfl, hindex4,
    hCurrentFive, hAfour, hAlow5, hAhigh4] at hEq
  have hEq' : 9 + 10 * carry A 6 = A 5 + 7 + carry A (V - 5) := by
    simpa only [Nat.add_zero] using hEq
  have hLow6 : carry A 6 = A 5 / 10 := by
    change (A 5 + carry A 5) / 10 = A 5 / 10
    rw [hAlow5, Nat.add_zero]
  have hHigh5 := (folded_carry_transition A V 5 hi5 hA.2.2.2.1).2
  rw [hindex5] at hHigh5
  have hHigh6Bound :=
    carry_bounded A V hA.2.2.1 (V - 6) (Nat.sub_le V 6)
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_twelve_data:before_fifth_scalar"
  have hAfive := incoming_nine_from_seven (A 5) (carry A (V - 6))
    (carry A 6) (carry A (V - 5))
    (hA.2.2.1 5 hi5) hHigh6Bound hLow6 hHigh5 hEq'
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_twelve_data:after_fifth_scalar"
  have hDelay := folded_delay_update A V 5 hi5 hA.2.2.2.1
  have hDelay' : extended A V (V - 6) = (A 5 + carry A (V - 6)) % 10 := by
    simpa only [hindex5] using hDelay
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_twelve_data:before_emission"
  have hEmit := folded_emission_overflow A V 6 hi6 hg
  rw [hLow6, hDelay'] at hEmit
  have hHigh6 := (folded_carry_transition A V 6 hi6 hA.2.2.2.1).2
  rw [hindex6] at hHigh6
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_twelve_data:before_final_scalar"
  exact grand_twelve_scalar (A 5) (A 6) (carry A (V - 6)) (carry A (V - 7))
    hAfive (hA.2.2.1 6 hi6) hHigh6Bound
    (carry_bounded A V hA.2.2.1 (V - 7) (Nat.sub_le V 7))
    hHigh6 (hEmit.symm.trans hCurrentSix)
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_twelve_data:end"

private theorem grand_width_eight
    (A : Nat → Nat) (V : Nat) (hA : Admissible V A) (hV : 7 ≤ V)
    (hAone : A 1 = 16) (hAfive : A 5 = 2) : 8 ≤ V := by
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_width_eight:start"
  rcases eight_or_more V hV with hV7 | hV8
  · have hs := hA.2.2.2.1 1 (Nat.lt_of_lt_of_le (by decide : 1 < 7) hV)
    have h15 : A 1 = A 5 := by simpa only [hV7] using hs
    exact False.elim ((by decide : (16 : Nat) ≠ 2)
      (hAone.symm.trans (h15.trans hAfive)))
  · exact hV8
  dbg_trace "P196_TEN_EIGHT_STAGE: grand_width_eight:end"

private theorem increment_width (V W : Nat) (hV : 8 ≤ V) (hWV : W = V + 1) :
    9 ≤ W := by
  dbg_trace "P196_TEN_EIGHT_STAGE: increment_width:start"
  omega
  dbg_trace "P196_TEN_EIGHT_STAGE: increment_width:end"

/-- Both incoming edges use the same supplied A,P,U columns. -/
private theorem same_two_growing_continuation
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 6 ≤ V) (hW : 7 ≤ W) (hWV : W = V + 1) (hLW : L = W + 1)
    (hAone : A 1 = 16) (hAfour : A 4 = 7) (hPfour : P 4 = 17)
    (hgA : carry A V = 1) (hgP : carry P W = 1)
    (hAlow5 : carry A 5 = 0) (hAhigh4 : carry A (V - 4) = 0)
    (hPlow5 : carry P 5 = 1) (hPhigh4 : carry P (W - 4) = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hUfive : U 5 = 8) (hUsix : U 6 = 3) :
    8 ≤ V ∧ 10 ≤ L ∧ A 5 = 2 ∧ A 6 = 9 ∧ P 5 = 9 ∧ P 6 = 12 ∧
      9 ≤ A 7 ∧ P 7 = A 7 % 10 ∧ 2 ≤ U 7 ∧ U 7 ≤ 11 ∧
      U 7 = (P 7 + 1) % 10 + (12 + carry P (W - 7)) % 10 ∧
      carry P (W - 7) = (P 7 + carry P (W - 8)) / 10 := by
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:start"
  have hVseven := grand_width_seven A V hA hV hAone hAfour
  have hi5A : 5 < V := Nat.lt_of_lt_of_le (by decide : 5 < 7) hVseven
  have hi6A : 6 < V := Nat.lt_of_lt_of_le (by decide : 6 < 7) hVseven
  have hi5P : 5 < W := Nat.lt_of_lt_of_le (by decide : 5 < 7) hW
  have hi6P : 6 < W := Nat.lt_of_lt_of_le (by decide : 6 < 7) hW
  have hAPfive := hAP 5 (Nat.lt_trans hi5A (Nat.lt_succ_self V))
  have hAPsix := hAP 6 (Nat.lt_trans hi6A (Nat.lt_succ_self V))
  have hPUfive := hPU 5 (Nat.lt_trans hi5P (Nat.lt_succ_self W))
  have hPUsix := hPU 6 (Nat.lt_trans hi6P (Nat.lt_succ_self W))
  have hPfiveLower : 7 ≤ P 5 := by
    rw [← hAPfive]
    exact grand_incoming_fifth_lower A V hA hVseven hgA hAfour hAlow5
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:before_first_incoming_join"
  obtain ⟨hPfive, hPlow6, hPhigh6, hPemit6⟩ :=
    incoming_eight_seventh_data P W hP hW hgP hPfour hPlow5 hPhigh4
      (hPUfive.trans hUfive) hPfiveLower
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:after_first_incoming_join"
  have hPsixUpper : P 6 ≤ 12 := by
    rw [← hAPsix]
    exact grand_incoming_nine_seventh_bound A V hA hVseven
      hgA hAfour hAlow5 hAhigh4 (hAPfive.trans hPfive)
  have hPhigh7Bound := carry_bounded P W hP.2.2.1 (W - 7) (Nat.sub_le W 7)
  have hPtrans6 := (folded_carry_transition P W 6 hi6P hP.2.2.2.1).2
  rw [show W - 1 - 6 = W - 7 from Nat.sub_sub W 1 6, hPhigh6] at hPtrans6
  have hPsixLower : 9 ≤ P 6 := high_one_lower _ _ hPhigh7Bound hPtrans6
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:before_exact_twelve"
  have hPsix : P 6 = 12 :=
    exact_twelve (P 6) hPsixLower hPsixUpper
      (hPemit6.symm.trans (hPUsix.trans hUsix))
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:before_grand_twelve"
  obtain ⟨hAfive, hAsix, _hAhigh6, hAhigh7⟩ :=
    grand_twelve_data A V hA hVseven hgA hAfour hAlow5 hAhigh4
      (hAPfive.trans hPfive) (hAPsix.trans hPsix)
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:after_grand_twelve"
  have hVeight := grand_width_eight A V hA hVseven hAone hAfive
  have hWnine := increment_width V W hVeight hWV
  have hi7A : 7 < V := Nat.lt_of_lt_of_le (by decide : 7 < 8) hVeight
  have hi7P : 7 < W := Nat.lt_of_lt_of_le (by decide : 7 < 9) hWnine
  have hAlow6 : carry A 6 = 0 := by
    change (A 5 + carry A 5) / 10 = 0
    rw [hAfive, hAlow5]
    rfl
  have hAlow7 : carry A 7 = 0 := by
    change (A 6 + carry A 6) / 10 = 0
    rw [hAsix, hAlow6]
    rfl
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:before_grand_seventh_emission"
  have hDelayA := folded_delay_update A V 6 hi6A hA.2.2.2.1
  have hDelayAZero : extended A V (V - 7) = 0 := by
    simpa only [show V - 1 - 6 = V - 7 from Nat.sub_sub V 1 6,
      hAsix, hAhigh7] using hDelayA
  have hAemit7 := folded_emission_overflow A V 7 hi7A hgA
  rw [hAlow7, hDelayAZero] at hAemit7
  have hAemit7' : nextColumns A V 7 = A 7 % 10 := by
    simpa only [Nat.add_zero] using hAemit7
  have hAPseven := hAP 7 (Nat.lt_trans hi7A (Nat.lt_succ_self V))
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:after_grand_seventh_emission"
  have hPseven : P 7 = A 7 % 10 := hAPseven.symm.trans hAemit7'
  have hPsevenBound : P 7 ≤ 9 := by
    rw [hPseven]
    exact mod_ten_upper (A 7)
  have hAtrans7 := (folded_carry_transition A V 7 hi7A hA.2.2.2.1).2
  rw [show V - 1 - 7 = V - 8 from Nat.sub_sub V 1 7, hAhigh7] at hAtrans7
  have hAsevenLower : 9 ≤ A 7 := high_one_lower _ _
    (carry_bounded A V hA.2.2.1 (V - 8) (Nat.sub_le V 8)) hAtrans7
  have hPlow7 : carry P 7 = 1 := by
    change (P 6 + carry P 6) / 10 = 1
    rw [hPsix, hPlow6]
    rfl
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:before_predecessor_seventh_emission"
  have hDelayP := folded_delay_update P W 6 hi6P hP.2.2.2.1
  have hDelayP' : extended P W (W - 7) = (12 + carry P (W - 7)) % 10 := by
    simpa only [show W - 1 - 6 = W - 7 from Nat.sub_sub W 1 6, hPsix] using hDelayP
  have hPemit7 := folded_emission_overflow P W 7 hi7P hgP
  rw [hPlow7, hDelayP'] at hPemit7
  have hPUseven := hPU 7 (Nat.lt_trans hi7P (Nat.lt_succ_self W))
  have hPtrans7 := (folded_carry_transition P W 7 hi7P hP.2.2.2.1).2
  rw [show W - 1 - 7 = W - 8 from Nat.sub_sub W 1 7] at hPtrans7
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:before_next_bounds"
  obtain ⟨hUlo, hUhi⟩ := incoming_next_bounds (P 7) (carry P (W - 8))
    (carry P (W - 7)) (U 7) hPsevenBound
    (carry_bounded P W hP.2.2.1 (W - 8) (Nat.sub_le W 8))
    hPtrans7 (hPUseven.symm.trans hPemit7)
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:before_return"
  exact ⟨hVeight, two_width_increments V W L hVeight hWV hLW,
    hAfive, hAsix, hPfive, hPsix, hAsevenLower, hPseven, hUlo, hUhi,
    hPUseven.symm.trans hPemit7, hPtrans7⟩
  dbg_trace "P196_TEN_EIGHT_STAGE: same_two_growing_continuation:end"

private theorem canonical_growth_adjacent
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hg : carry (columnSum d L) L = 1)
    (h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (step (step (step (step n)))))
    (i : Nat) (hi : i + 1 < L + 1) :
    Compatible (nextColumns (columnSum d L) L i)
      (nextColumns (columnSum d L) L (i + 1)) := by
  dbg_trace "P196_TEN_EIGHT_STAGE: canonical_growth_adjacent:start"
  have hc : Canonical (step n) (extended (columnSum d L) L) (L + 1) :=
    canonical_next_overflow n d L hcan hg
  have hpost : nextColumns (columnSum d L) L =
      columnSum (extended (columnSum d L) L) (L + 1) := by
    funext j
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  dbg_trace "P196_TEN_EIGHT_STAGE: canonical_growth_adjacent:before_accepted_adjacent"
  have h := canonical_three_nongrowth_adjacent (step n)
    (extended (columnSum d L) L) (L + 1) hc
    (by simpa only [hpost] using h0)
    (by simpa only [hpost] using h1)
    (by simpa only [hpost] using h2) hpal i hi
  dbg_trace "P196_TEN_EIGHT_STAGE: canonical_growth_adjacent:after_accepted_adjacent"
  simpa only [hpost] using h
  dbg_trace "P196_TEN_EIGHT_STAGE: canonical_growth_adjacent:end"

/-- The active seventh and eighth positions remain the same U,T,R,Q rows. -/
private theorem physical_eight_next
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 8 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hUzero : U 0 = 1) (hUone : U 1 = 7) (hUtwo : U 2 = 15)
    (hUthree : U 3 = 10) (hUfour : U 4 = 9) (hUfive : U 5 = 8)
    (hUsix : U 6 = 3) (hUsevenLo : 2 ≤ U 7) (hUsevenHi : U 7 ≤ 11)
    (hAzero : carry U (L - 6) = 0)
    (hBzero : carry (T U L) (L - 6) = 0)
    (hDone : carry (Q U L) (L - 6) = 1)
    (hQzero : Q U L 0 = 11) (hQone : Q U L 1 = 2) (hQtwo : Q U L 2 = 7)
    (hQthree : Q U L 3 = 9) (hQfour : Q U L 4 = 9) (hQfive : Q U L 5 = 9)
    (hQsixLower : 9 ≤ Q U L 6)
    (hcompat : Compatible (nextColumns (Q U L) L 5) (nextColumns (Q U L) L 6)) :
    EightNextCases (U 7) (Q U L 6) := by
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:start"
  have hi4 : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 8) hL
  have hi5 : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 8) hL
  have hi6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 8) hL
  have hi7 : 7 < L := Nat.lt_of_lt_of_le (by decide : 7 < 8) hL
  have hindex4 : L - 1 - 4 = L - 5 := Nat.sub_sub L 1 4
  have hindex5 : L - 1 - 5 = L - 6 := Nat.sub_sub L 1 5
  have hindex6 : L - 1 - 6 = L - 7 := Nat.sub_sub L 1 6
  have hindex7 : L - 1 - 7 = L - 8 := Nat.sub_sub L 1 7
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:before_admissibility"
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using NormalizationBridge.admissible_next (T U L) L hT
  have hQad : Admissible L (Q U L) := by
    simpa only [Q, nextWidth, hcR, if_true] using NormalizationBridge.admissible_next (R U L) L hR
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:after_admissibility"
  obtain ⟨hUlow5, hUlow6⟩ := ten_ninth_low_six U hUzero hUone hUtwo hUthree hUfour hUfive
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:before_fifth_emissions"
  have hTemit5 := folded_emission_no_overflow U L 5 hi5 hU.2.2.2.1 hcU
  change T U L 5 = _ at hTemit5
  rw [hindex5, hUfive, hUlow5, hAzero] at hTemit5
  have hTfive : T U L 5 = 17 := hTemit5
  have hTlow5Bound := carry_bounded (T U L) L hT.2.2.1 5 (Nat.le_of_lt hi5)
  have hTlow6 : carry (T U L) 6 = 1 := by
    change (T U L 5 + carry (T U L) 5) / 10 = 1
    rw [hTfive]
    exact seventeen_bit_div _ hTlow5Bound
  have hRemit5 := folded_emission_no_overflow (T U L) L 5 hi5 hT.2.2.2.1 hcT
  change R U L 5 = _ at hRemit5
  rw [hindex5, hTfive, hBzero] at hRemit5
  have hRlow5Bound := carry_bounded (R U L) L hR.2.2.1 5 (Nat.le_of_lt hi5)
  have hRlow6 : carry (R U L) 6 = 1 := by
    change (R U L 5 + carry (R U L) 5) / 10 = 1
    rw [hRemit5]
    exact seventeen_emission_carry _ _ hTlow5Bound hRlow5Bound
  have ha := carry_bounded U L hU.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hb := carry_bounded (T U L) L hT.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hc := carry_bounded (R U L) L hR.2.2.1 (L - 7) (Nat.sub_le L 7)
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:before_sixth_emissions"
  have hTemit6 := folded_emission_no_overflow U L 6 hi6 hU.2.2.2.1 hcU
  change T U L 6 = _ at hTemit6
  rw [hindex6, hUsix, hUlow6] at hTemit6
  have hRemit6 := folded_emission_no_overflow (T U L) L 6 hi6 hT.2.2.2.1 hcT
  change R U L 6 = _ at hRemit6
  rw [hindex6, hTlow6] at hRemit6
  have hQemit6 := folded_emission_no_overflow (R U L) L 6 hi6 hR.2.2.2.1 hcR
  change Q U L 6 = _ at hQemit6
  rw [hindex6, hRlow6] at hQemit6
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:before_seventh_formula"
  obtain ⟨hTsix, hRsix, hQsix⟩ := seventh_formula
    (carry U (L - 7)) (carry (T U L) (L - 7)) (carry (R U L) (L - 7))
    (T U L 6) (R U L 6) (Q U L 6) ha hb hc hTemit6 hRemit6 hQemit6
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:after_seventh_formula"
  have hQsixUpper := seventh_upper _ _ _ _ ha hb hc hQsix
  obtain ⟨hQlow5, hQlow6⟩ := q_low_six (Q U L) hQzero hQone hQtwo hQthree hQfour hQfive
  have hQtrans5 := (folded_carry_transition (Q U L) L 5 hi5 hQad.2.2.2.1).2
  rw [hindex5, hQfive, hDone] at hQtrans5
  have hQhigh5 : carry (Q U L) (L - 5) = 1 := hQtrans5
  have hDelay4 := folded_delay_update (Q U L) L 4 hi4 hQad.2.2.2.1
  have hDelay4Zero : extended (Q U L) L (L - 5) = 0 := by
    simpa only [hindex4, hQfour, hQhigh5] using hDelay4
  have hBemit5 := folded_emission_overflow (Q U L) L 5 hi5 hg
  rw [hQfive, hQlow5, hDelay4Zero] at hBemit5
  have hBfive : nextColumns (Q U L) L 5 = 9 := hBemit5
  have hDelay5 := folded_delay_update (Q U L) L 5 hi5 hQad.2.2.2.1
  have hDelay5Zero : extended (Q U L) L (L - 6) = 0 := by
    simpa only [hindex5, hQfive, hDone] using hDelay5
  have hBemit6 := folded_emission_overflow (Q U L) L 6 hi6 hg
  rw [hQlow6, hDelay5Zero] at hBemit6
  have hBsix : nextColumns (Q U L) L 6 = Q U L 6 % 10 := by
    simpa only [Nat.add_zero] using hBemit6
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:before_compatible_transport"
  have hcompat' : Compatible 9 (Q U L 6 % 10) := by
    simpa only [hBfive, hBsix] using hcompat
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:before_compatible_cases"
  have hallowed := compatible_nine_mod (Q U L 6) hQsixLower hQsixUpper hcompat'
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:after_compatible_cases"
  have hUlow7 : carry U 7 = 0 := by
    change (U 6 + carry U 6) / 10 = 0
    rw [hUsix, hUlow6]
    rfl
  have hTlow7 : carry (T U L) 7 = 0 := by
    change (T U L 6 + carry (T U L) 6) / 10 = 0
    rw [hTsix, hTlow6]
    exact seventh_low_small _ ha
  have hRlow7 : carry (R U L) 7 = 1 := by
    change (R U L 6 + carry (R U L) 6) / 10 = 1
    rw [hRsix, hRlow6]
    exact seventh_low_large _ _ ha hb
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:before_seventh_transitions"
  have hUtrans7 := (folded_carry_transition U L 7 hi7 hU.2.2.2.1).2
  have hTtrans7 := (folded_carry_transition (T U L) L 7 hi7 hT.2.2.2.1).2
  have hRtrans7 := (folded_carry_transition (R U L) L 7 hi7 hR.2.2.2.1).2
  have hQtrans7 := (folded_carry_transition (Q U L) L 7 hi7 hQad.2.2.2.1).2
  rw [hindex7] at hUtrans7 hTtrans7 hRtrans7 hQtrans7
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:before_seventh_emissions"
  have hTemit7 := folded_emission_no_overflow U L 7 hi7 hU.2.2.2.1 hcU
  change T U L 7 = _ at hTemit7
  rw [hindex7, hUlow7, Nat.add_zero] at hTemit7
  have hRemit7 := folded_emission_no_overflow (T U L) L 7 hi7 hT.2.2.2.1 hcT
  change R U L 7 = _ at hRemit7
  rw [hindex7, hTlow7, Nat.add_zero] at hRemit7
  have hQemit7 := folded_emission_no_overflow (R U L) L 7 hi7 hR.2.2.2.1 hcR
  change Q U L 7 = _ at hQemit7
  rw [hindex7, hRlow7] at hQemit7
  have hQtrans6 := (folded_carry_transition (Q U L) L 6 hi6 hQad.2.2.2.1).2
  rw [hindex6, hDone] at hQtrans6
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:before_final_scalar"
  exact eight_next_scalar (U 7)
    (carry U (L - 8)) (carry (T U L) (L - 8))
    (carry (R U L) (L - 8)) (carry (Q U L) (L - 8))
    (carry U (L - 7)) (carry (T U L) (L - 7))
    (carry (R U L) (L - 7)) (carry (Q U L) (L - 7))
    (T U L 7) (R U L 7) (Q U L 7) (Q U L 6)
    hUsevenLo hUsevenHi
    (carry_bounded U L hU.2.2.1 (L - 8) (Nat.sub_le L 8))
    (carry_bounded (T U L) L hT.2.2.1 (L - 8) (Nat.sub_le L 8))
    (carry_bounded (R U L) L hR.2.2.1 (L - 8) (Nat.sub_le L 8))
    (carry_bounded (Q U L) L hQad.2.2.1 (L - 8) (Nat.sub_le L 8))
    hUtrans7 hTemit7 hTtrans7 hRemit7 hRtrans7 hQemit7 hQtrans7
    hQsix hQtrans6 hallowed
  dbg_trace "P196_TEN_EIGHT_STAGE: physical_eight_next:end"

/-- Same original fourteen premises, with only the eight branch strengthened. -/
theorem actual196_0001000_ten_ninth_eight_continuation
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
    columnSum d L 4 ≤ 8 ∨
      (columnSum d L 4 = 9 ∧ 8 ≤ L ∧ columnSum d L 6 ≤ 9 ∧
        ((columnSum d L 5 = 8 ∧ columnSum d L 6 = 3 ∧
          carry (columnSum d L) (L - 6) = 0 ∧
          carry (T (columnSum d L) L) (L - 6) = 0 ∧
          carry (R (columnSum d L) L) (L - 6) = 1 ∧
          carry (Q (columnSum d L) L) (L - 6) = 1 ∧
          Q (columnSum d L) L 3 = 9 ∧ Q (columnSum d L) L 4 = 9 ∧
          Q (columnSum d L) L 5 = 9 ∧ 9 ≤ Q (columnSum d L) L 6 ∧
          10 ≤ L ∧ EightNextCases (columnSum d L 7) (Q (columnSum d L) L 6) ∧
          (∃ (a p : Nat → Nat) (V W : Nat),
            Canonical (orbit 196 (t - 2)) a V ∧
            Canonical (orbit 196 (t - 1)) p W ∧
            8 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
            carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
            (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
            (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
            [columnSum a V 0, columnSum a V 1, columnSum a V 2, columnSum a V 3,
              columnSum a V 4, columnSum a V 5, columnSum a V 6, columnSum a V 7] =
              [9, 16, 11, 9, 7, 2, 9, columnSum d L 7 + 7] ∧
            [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3,
              columnSum p W 4, columnSum p W 5, columnSum p W 6, columnSum p W 7] =
              [10, 6, 9, 1, 17, 9, 12, columnSum d L 7 - 3] ∧
            carry (columnSum p W) (W - 7) = 0)) ∨
         (columnSum d L 5 = 9 ∧
          carry (columnSum d L) (L - 6) = 0 ∧
          carry (T (columnSum d L) L) (L - 6) =
            carry (R (columnSum d L) L) (L - 6) ∧
          ((Q (columnSum d L) L 3 = 7 ∧
            Q (columnSum d L) L 4 = 17 ∧ Q (columnSum d L) L 5 = 17) ∨
           (Q (columnSum d L) L 3 = 9 ∧
            Q (columnSum d L) L 4 = 9 ∧ Q (columnSum d L) L 5 = 9))))) := by
  dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:start"
  have hBoundary :=
    OuterElevenTenNinthCarryBoundary.actual196_0001000_ten_ninth_carry_boundary
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:after_accepted_boundary"
  rcases hBoundary with hsmall | ⟨hUfour, hLeight, hUsixBound, hCases⟩
  · exact Or.inl hsmall
  · refine Or.inr ⟨hUfour, hLeight, hUsixBound, ?_⟩
    rcases hCases with hEight | hNine
    · obtain ⟨hUfive, hUsix, hAzero, hBzero, hCone, hDone,
        hQthree, hQfour, hQfive, hQlarge⟩ := hEight
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:eight_branch"
      have hres := OuterElevenActual196Residual.actual196_0001000_residual
        t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal
      have hprefix : 4 ≤ L ∧ columnSum d L 0 = 1 ∧
          columnSum d L 1 = 7 ∧ columnSum d L 2 = 15 := by
        rcases hres with hzero | htwo | hnine
        · exact False.elim ((by decide : (0 : Nat) ≠ 2) (hzero.1.symm.trans hQone))
        · obtain ⟨_, hLfour, hUzero, hUone, hUtwo, _⟩ := htwo
          exact ⟨hLfour, hUzero, hUone, hUtwo⟩
        · exact False.elim ((by decide : (9 : Nat) ≠ 2) (hnine.symm.trans hQone))
      obtain ⟨_hLfour, hUzero, hUone, hUtwo⟩ := hprefix
      have hU : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
      have hLsix : 6 ≤ L := Nat.le_trans (by decide : 6 ≤ 8) hLeight
      have hpal7 :
          Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
        simpa only [seven_index t, orbit] using hpal
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_actual_predecessors"
      obtain ⟨p, W, hp⟩ := canonical_exists
        (orbit 196 (t - 1)) (orbit_positive 196 (by decide) (t - 1))
      obtain ⟨a, V, ha⟩ := canonical_exists
        (orbit 196 (t - 2)) (orbit_positive 196 (by decide) (t - 2))
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_accepted_history"
      have hhistory := P196.Direct196Nongrowth.TenFifthSamePredecessors.actual196_history
        t a p d V W L 9 ha hp hcan hLsix (by decide) (by decide)
        (by simp only [hUzero, hUone, hUtwo, hUthree, hUfour])
      obtain ⟨hVsix, hWseven, hWV, hLW, hpredPrefix, hgrandPrefix,
        hgrandGrow, hpredGrow,
        _hGrandLow1, _hGrandLow2, _hGrandLow3, _hGrandLow4, hGrandLow5,
        _hGrandHigh1, _hGrandHigh2, _hGrandHigh3, hGrandHigh4,
        _hPredLow1, _hPredLow2, _hPredLow3, _hPredLow4, hPredLow5,
        _hPredHigh1, _hPredHigh2, _hPredHigh3, hPredHigh4⟩ := hhistory
      obtain ⟨hA0, hA1, hA2, hA3, hA4⟩ :=
        first_five_coordinates (columnSum a V) 9 16 11 9 7 hgrandPrefix
      obtain ⟨hP0, hP1, hP2, hP3, hP4⟩ :=
        first_five_coordinates (columnSum p W) 10 6 9 1 17 hpredPrefix
      have hPredAd : Admissible W (columnSum p W) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
      have hGrandAd : Admissible V (columnSum a V) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_predecessor_actual_edge"
      have htime : t - 1 + 1 = t := Nat.sub_add_cancel ht
      have horbit := LychrelCertificates.orbit_add 196 (t - 1) 1
      rw [htime] at horbit
      have hstep : step (orbit 196 (t - 1)) = orbit 196 t := by
        change orbit (orbit 196 (t - 1)) 1 = orbit 196 t
        exact horbit.symm
      have htarget : Canonical (step (orbit 196 (t - 1))) d L := by
        rw [hstep]
        exact hcan
      have hnextCan :
          Canonical (step (orbit 196 (t - 1)))
            (extended (columnSum p W) W) (W + 1) :=
        canonical_next_overflow (orbit 196 (t - 1)) p W hp hpredGrow
      have hnextRow : nextColumns (columnSum p W) W =
          columnSum (extended (columnSum p W) W) (W + 1) := by
        funext i
        simp only [nextColumns, hpredGrow, Nat.one_ne_zero, if_false]
      obtain ⟨_hNextWidth, hNextColumns⟩ :=
        DecimalPrefixObstruction.canonical_columns_agree
          (step (orbit 196 (t - 1))) (extended (columnSum p W) W) d
          (W + 1) L hnextCan htarget
      have hPU : ∀ i, i < W + 1 →
          nextColumns (columnSum p W) W i = columnSum d L i := by
        intro i hi
        rw [hnextRow]
        exact hNextColumns i hi
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_grandpredecessor_actual_edge"
      have hAge : 5 ≤ t := actual_width_six_age t d L hcan hLsix
      have htimeGrand := second_predecessor_index t hAge
      have horbitGrand := LychrelCertificates.orbit_add 196 (t - 2) 1
      rw [htimeGrand] at horbitGrand
      have hstepGrand : step (orbit 196 (t - 2)) = orbit 196 (t - 1) := by
        change orbit (orbit 196 (t - 2)) 1 = orbit 196 (t - 1)
        exact horbitGrand.symm
      have htargetGrand : Canonical (step (orbit 196 (t - 2))) p W := by
        rw [hstepGrand]
        exact hp
      have hnextCanGrand :
          Canonical (step (orbit 196 (t - 2)))
            (extended (columnSum a V) V) (V + 1) :=
        canonical_next_overflow (orbit 196 (t - 2)) a V ha hgrandGrow
      have hnextRowGrand : nextColumns (columnSum a V) V =
          columnSum (extended (columnSum a V) V) (V + 1) := by
        funext i
        simp only [nextColumns, hgrandGrow, Nat.one_ne_zero, if_false]
      obtain ⟨_hNextWidthGrand, hNextColumnsGrand⟩ :=
        DecimalPrefixObstruction.canonical_columns_agree
          (step (orbit 196 (t - 2))) (extended (columnSum a V) V) p
          (V + 1) W hnextCanGrand htargetGrand
      have hAP : ∀ i, i < V + 1 →
          nextColumns (columnSum a V) V i = columnSum p W i := by
        intro i hi
        rw [hnextRowGrand]
        exact hNextColumnsGrand i hi
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_same_two_growing_join"
      obtain ⟨hVeight, hLten, hAfive, hAsix, hPfive, hPsix,
        hAsevenLower, hPseven, hUsevenLo, hUsevenHi, hUemit7, hPtrans7⟩ :=
        same_two_growing_continuation (columnSum a V) (columnSum p W)
          (columnSum d L) V W L hGrandAd hPredAd hVsix hWseven hWV hLW
          hA1 hA4 hP4 hgrandGrow hpredGrow
          hGrandLow5 hGrandHigh4 hPredLow5 hPredHigh4 hAP hPU hUfive hUsix
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:after_same_two_growing_join"
      have hpal8 : Palindrome (step (step (step (step (step (step (step (step (orbit 196 (t - 1)))))))))) := by
        simpa only [hstep] using hpal7
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_accepted_two_to_seven"
      have hQtwo : Q (columnSum d L) L 2 = 7 :=
        OuterElevenResidualComposition.canonical_successor_two_forces_third_seven
          (orbit 196 (t - 1)) p d W L hp htarget hL
          hcU hcT hcR hQ hg h0 h1 h2 hpal8 hQone
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:after_accepted_two_to_seven"
      let n := orbit 196 t
      have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
        funext i
        simp only [T, nextColumns, hcU, if_true]
      have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
        funext i
        simp only [R, nextColumns, hcT, if_true]
      have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
        funext i
        simp only [Q, nextColumns, hcR, if_true]
      have hcanT : Canonical (step n) (DecimalDigits.output (columnSum d L)) L :=
        canonical_next_no_overflow n d L hcan hcU
      have hcanR : Canonical (step (step n)) (DecimalDigits.output (T (columnSum d L) L)) L := by
        have h := canonical_next_no_overflow (step n) (DecimalDigits.output (columnSum d L)) L hcanT
          (by rw [← hTrow]; exact hcT)
        simpa only [← hTrow] using h
      have hcanQ : Canonical (step (step (step n)))
          (DecimalDigits.output (R (columnSum d L) L)) L := by
        have h := canonical_next_no_overflow (step (step n))
          (DecimalDigits.output (T (columnSum d L) L)) L hcanR
          (by rw [← hRrow]; exact hcR)
        simpa only [← hRrow] using h
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_future_compatible"
      have hCompatible :
          Compatible (nextColumns (Q (columnSum d L) L) L 5)
            (nextColumns (Q (columnSum d L) L) L 6) := by
        have h := canonical_growth_adjacent
          (step (step (step n))) (DecimalDigits.output (R (columnSum d L) L)) L
          hcanQ
          (by rw [← hQrow]; exact hg)
          (by rw [← hQrow]; exact h0)
          (by rw [← hQrow]; exact h1)
          (by rw [← hQrow]; exact h2)
          hpal7 5
          (Nat.lt_trans (Nat.lt_of_lt_of_le (by decide : 6 < 8) hLeight)
            (Nat.lt_succ_self L))
        simpa only [← hQrow] using h
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_physical_next"
      have hNextCases := physical_eight_next (columnSum d L) L hU hLeight
        hcU hcT hcR hg hUzero hUone hUtwo hUthree hUfour hUfive
        hUsix hUsevenLo hUsevenHi hAzero hBzero hDone
        hQ hQone hQtwo hQthree hQfour hQfive hQlarge hCompatible
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:after_physical_next"
      have hUsevenFour := eight_next_lower _ _ hNextCases
      have hi7A : 7 < V := Nat.lt_of_lt_of_le (by decide : 7 < 8) hVeight
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_exact_incoming_coordinate"
      obtain ⟨hAseven, hPsevenExact, hPcutSeven⟩ :=
        incoming_exact_coordinate
          (columnSum a V 7) (columnSum p W 7)
          (carry (columnSum p W) (W - 8)) (carry (columnSum p W) (W - 7))
          (columnSum d L 7) hAsevenLower (hGrandAd.2.2.1 7 hi7A)
          (carry_bounded (columnSum p W) W hPredAd.2.2.1 (W - 8) (Nat.sub_le W 8))
          hUsevenFour hPseven hPtrans7 hUemit7
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_grand_prefix_simp"
      have hGrandEight :
          [columnSum a V 0, columnSum a V 1, columnSum a V 2, columnSum a V 3,
            columnSum a V 4, columnSum a V 5, columnSum a V 6, columnSum a V 7] =
            [9, 16, 11, 9, 7, 2, 9, columnSum d L 7 + 7] := by
        simp only [hA0, hA1, hA2, hA3, hA4, hAfive, hAsix, hAseven]
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_predecessor_prefix_simp"
      have hPredEight :
          [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3,
            columnSum p W 4, columnSum p W 5, columnSum p W 6, columnSum p W 7] =
            [10, 6, 9, 1, 17, 9, 12, columnSum d L 7 - 3] := by
        simp only [hP0, hP1, hP2, hP3, hP4, hPfive, hPsix, hPsevenExact]
      dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:before_eight_return"
      exact Or.inl ⟨hUfive, hUsix, hAzero, hBzero, hCone, hDone,
        hQthree, hQfour, hQfive, hQlarge, hLten, hNextCases,
        a, p, V, W, ha, hp, hVeight, hWV, hLW, hgrandGrow, hpredGrow,
        hAP, hPU, hGrandEight, hPredEight, hPcutSeven⟩
    · exact Or.inr hNine
  dbg_trace "P196_TEN_EIGHT_STAGE: actual196_0001000_ten_ninth_eight_continuation:end"

#print axioms actual196_0001000_ten_ninth_eight_continuation

end P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
