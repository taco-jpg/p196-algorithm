import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnFourEightArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-!
A new uniform fifth/sixth obstruction for fourth trace at rows3,4,5
equal to16,14,9 and row6 fourth9. All repeated values and cuts are
the SAME variables. No initial-fifth assumption or saved-path premise.
The physical producer of these equations is a separate source.
-/

private theorem mod_ten_window (n : Nat) (hn : 10 ≤ n) (hn20 : n < 20) :
    n % 10 + 10 = n := by
  have hd : n / 10 = 1 := by omega
  have hm := Nat.mod_add_div n 10
  omega

private theorem high_pair_linear (x y c : Nat)
    (hc : c ≤ 1) (hcut : (x + c) / 10 = 1)
    (hout : y = x % 10 + (x + c) % 10) (hy : y ≠ 9) :
    y + 20 = 2 * x + c := by
  have hxrange : 9 ≤ x ∧ x < 20 := by omega
  have hxne : x ≠ 9 := by
    intro hx
    have hc1 : c = 1 := by omega
    have hy9 : y = 9 := by
      rw [hx, hc1] at hout
      exact hout
    exact hy hy9
  have hm0 := mod_ten_window x (by omega) hxrange.2
  have hm1 := Nat.mod_add_div (x + c) 10
  rw [hcut] at hm1
  omega

private theorem high_small_profile (x y c : Nat)
    (hc : c ≤ 1) (hcut : (x + c) / 10 = 1)
    (hout : y = x % 10 + (x + c) % 10)
    (hbad : y = 6 ∨ y = 7) :
    x = 13 ∧ y = 6 + c := by
  have hy : y ≠ 9 := by omega
  have hlin := high_pair_linear x y c hc hcut hout hy
  omega

private theorem high_thirteen_profile (x c : Nat)
    (hc : c ≤ 1) (hcut : (x + c) / 10 = 1)
    (hout : 13 = x % 10 + (x + c) % 10) :
    x = 16 ∧ c = 1 := by
  have hlin := high_pair_linear x 13 c hc hcut hout (by decide)
  omega

private theorem low_pair_linear (x y c : Nat)
    (hcut : (x + c) / 10 = 0)
    (hout : y = (x + 1) % 10 + (x + c) % 10)
    (hy : y ≠ 9) : y = 2 * x + 1 + c := by
  have hxhi : x ≤ 9 := by omega
  have hxne : x ≠ 9 := by
    intro hx
    have hc0 : c = 0 := by omega
    have hy9 : y = 9 := by
      rw [hx, hc0] at hout
      exact hout
    exact hy hy9
  have hm0 : (x + 1) % 10 = x + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hm1 : (x + c) % 10 = x + c :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm0, hm1] at hout
  omega

private theorem low_thirteen_profile (x c : Nat)
    (hc : c ≤ 1) (hcut : (x + c) / 10 = 0)
    (hout : 13 = (x + 1) % 10 + (x + c) % 10) :
    x = 6 ∧ c = 0 := by
  have hlin := low_pair_linear x 13 c hcut hout (by decide)
  omega

private theorem low_sixteen_profile (x c : Nat)
    (hc : c ≤ 1) (hcut : (x + c) / 10 = 0)
    (hout : 16 = (x + 1) % 10 + (x + c) % 10) :
    x = 7 ∧ c = 1 := by
  have hlin := low_pair_linear x 16 c hcut hout (by decide)
  omega

private theorem sixteen_residue (b : Nat) (hb : b ≤ 1) :
    (16 + b) % 10 = 6 + b := by
  have hm := mod_ten_window (16 + b) (by omega) (by omega)
  omega

private theorem growth_six_profile (x b c : Nat)
    (hb : b ≤ 1) (hcut : (x + c) / 10 = b)
    (hout : 6 = (x + 1) % 10 + (16 + b) % 10) :
    x = 9 ∧ c = 0 := by
  rw [sixteen_residue b hb] at hout
  have hb0 : b = 0 := by omega
  have hxhi : x ≤ 9 := by omega
  by_cases hx9 : x = 9
  · exact ⟨hx9, by omega⟩
  · have hm : (x + 1) % 10 = x + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at hout
    omega

private theorem growth_seven_profile (x b c : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hcut : (x + c) / 10 = b)
    (hout : 7 = (x + 1) % 10 + (16 + b) % 10) :
    x = 0 ∨ (x = 9 ∧ c = 1) := by
  rw [sixteen_residue b hb] at hout
  have hbits : b = 0 ∨ b = 1 := by omega
  rcases hbits with hb0 | hb1
  · have hxhi : x ≤ 9 := by omega
    have hxne : x ≠ 9 := by
      intro hx9
      rw [hx9] at hout
      omega
    have hm : (x + 1) % 10 = x + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at hout
    exact Or.inl (by omega)
  · have hxlo : 9 ≤ x := by omega
    have hm := mod_ten_window (x + 1) (by omega) (by omega)
    have hx9 : x = 9 := by omega
    exact Or.inr ⟨hx9, by omega⟩

private theorem zero_cut_bound (x e : Nat)
    (hcut : (x + e) / 10 = 0) : x ≤ 9 := by
  omega

private theorem small_sixth_predecessor (z t e : Nat)
    (he : e ≤ 1) (hcut : (z + e) / 10 = 0)
    (ht : t ≤ 9) (hout : t = (z + 1) % 10 + 9) : z = 9 := by
  have hbits : e = 0 ∨ e = 1 := by omega
  rcases hbits with he0 | he1
  · rw [he0] at hcut
    have hzhi : z ≤ 9 := by omega
    by_cases hz9 : z = 9
    · exact hz9
    · have hm : (z + 1) % 10 = z + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm] at hout
      omega
  · have hm : (z + 1) % 10 = z + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at hout
    omega

private theorem nine_zero_cut (e : Nat)
    (hcut : (9 + e) / 10 = 0) : e = 0 := by
  omega

private theorem eighteen_cut (c e : Nat) (he : e ≤ 1)
    (hcut : (18 + e) / 10 = c) : c = 1 := by
  have hq : (18 + e) / 10 = 1 := by omega
  exact hcut.symm.trans hq

private theorem eighteen_next (z e : Nat) (he : e ≤ 1)
    (hout : z = 9 + (18 + e) % 10) : z = 17 + e := by
  have hm := mod_ten_window (18 + e) (by omega) (by omega)
  omega

private theorem lower_seventeen (z e : Nat)
    (hz : z = 17 + e) : 10 ≤ z := by
  omega

private theorem positive_cut_bit (x e c : Nat)
    (hx : 10 ≤ x) (hc : c ≤ 1)
    (hcut : (x + e) / 10 = c) : c = 1 := by
  omega

private theorem seventeenth_next_lower (z e : Nat) (he : e ≤ 1)
    (hout : z = (17 + e) % 10 + 8) : 10 ≤ z := by
  have hm := mod_ten_window (17 + e) (by omega) (by omega)
  omega

private theorem terminal_fifteen (y c : Nat) (hc : c ≤ 1)
    (hout : y = 15 % 10 + (15 + c) % 10)
    (hy : y ≤ 9) : False := by
  have hm := mod_ten_window (15 + c) (by omega) (by omega)
  omega

private theorem growth_seven_sixth_upper (z t y c : Nat)
    (hc : c ≤ 1) (hy : y = 0 ∨ (y = 9 ∧ c = 1))
    (hout : t = (z + (y + 1) / 10) % 10 + (y + c) % 10) :
    t ≤ 10 := by
  rcases hy with hy0 | ⟨hy9, hc1⟩
  · have hm : c % 10 = c := Nat.mod_eq_of_lt (by omega)
    have h : t = z % 10 + c := by
      simpa only [hy0, Nat.zero_add, Nat.add_zero, hm] using hout
    have hzmod := Nat.mod_lt z (by decide : 0 < 10)
    omega
  · have h : t = (z + 1) % 10 := by
      simpa only [hy9, hc1, Nat.add_zero] using hout
    have hzmod := Nat.mod_lt (z + 1) (by decide : 0 < 10)
    omega

private theorem middle_high_profile (x y e f : Nat)
    (hx : x ≤ 10) (he : e ≤ 1) (hf : f ≤ 1)
    (hcutx : (x + e) / 10 = 1)
    (hout : y = x % 10 + (x + e) % 10)
    (hcuty : (y + f) / 10 = 1) :
    x = 9 ∧ e = 1 ∧ y = 9 ∧ f = 1 := by
  have hxlo : 9 ≤ x := by omega
  have hcases : x = 9 ∨ x = 10 := by omega
  rcases hcases with hx9 | hx10
  · have he1 : e = 1 := by omega
    have hy9 : y = 9 := by
      rw [hx9, he1] at hout
      exact hout
    have hf1 : f = 1 := by omega
    exact ⟨hx9, he1, hy9, hf1⟩
  · have hm := mod_ten_window (10 + e) (by omega) (by omega)
    have hy : y = (10 + e) % 10 := by
      simpa only [hx10, Nat.mod_self, Nat.zero_add] using hout
    omega

private theorem small_bit_cut (e c : Nat) (he : e ≤ 1)
    (hcut : e / 10 = c) : c = 0 := by
  have hq : e / 10 = 0 := Nat.div_eq_of_lt (by omega)
  exact hcut.symm.trans hq

private theorem four_low_cut (e c : Nat) (he : e ≤ 1)
    (hcut : (4 + e) / 10 = c) : c = 0 := by
  have hq : (4 + e) / 10 = 0 := Nat.div_eq_of_lt (by omega)
  exact hcut.symm.trans hq

private theorem terminal_eight (y c : Nat) (hc : c ≤ 1)
    (hout : y = 8 % 10 + (8 + c) % 10)
    (hy : y ≤ 9) : False := by
  have hm : (8 + c) % 10 = 8 + c := Nat.mod_eq_of_lt (by omega)
  rw [hm] at hout
  omega

/-- The SAME fifth/sixth equations exclude three row-six fifth values. -/
theorem four_eight_nine_fifth_not_six_seven_thirteen
    (y3 y4 y5 y6 y7 y8 y9 b3 c3 c4 c5 c6 c7 c8 : Nat)
    (z3 z4 z5 z6 z7 e3 e4 e5 e6 e7 : Nat)
    (hy3bound : y3 ≤ 18)
    (hb3 : b3 ≤ 1)
    (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hc6 : c6 ≤ 1) (hc7 : c7 ≤ 1) (hc8 : c8 ≤ 1)
    (he3 : e3 ≤ 1) (he4 : e4 ≤ 1) (he5 : e5 ≤ 1)
    (he6 : e6 ≤ 1) (he7 : e7 ≤ 1)
    (hcut3 : (y3 + c3) / 10 = b3)
    (h4 : y4 = (y3 + 1) % 10 + (16 + b3) % 10)
    (hcut4 : (y4 + c4) / 10 = 0)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 1)
    (h6 : y6 = y5 % 10 + (y5 + c5) % 10)
    (hzc3 : (z3 + e3) / 10 = c3)
    (hz4 : z4 = (z3 + (y3 + 1) / 10) % 10 + (y3 + c3) % 10)
    (hzc4 : (z4 + e4) / 10 = c4)
    (hz5 : z5 = (z4 + (y4 + 1) / 10) % 10 + (z4 + e4) % 10)
    (hzc5 : (z5 + e5) / 10 = c5)
    (hz6 : z6 = (z5 + y5 / 10) % 10 + (z5 + e5) % 10)
    (hzc6 : (z6 + e6) / 10 = c6)
    (hz7 : z7 = (z6 + (y6 + 1) / 10) % 10 + (y6 + c6) % 10)
    (hzc7 : (z7 + e7) / 10 = c7)
    (h7 : y7 = (y6 + 1) % 10 + (9 + (y6 + c6) / 10) % 10)
    (h8 : y8 = y7 % 10 + (y7 + c7) % 10)
    (h9 : y9 = y8 % 10 + (y8 + c8) % 10)
    (hterminal : y9 ≤ 9) :
    y6 ≠ 6 ∧ y6 ≠ 7 ∧ y6 ≠ 13 := by
  have hsmall : y6 = 6 ∨ y6 = 7 → False := by
    intro hbad
    obtain ⟨hy5, hy6⟩ :=
      high_small_profile y5 y6 c5 hc5 hcut5 h6 hbad
    obtain ⟨hy4, hc4zero⟩ :=
      low_thirteen_profile y4 c4 hc4 hcut4 (hy5.symm.trans h5)
    obtain ⟨hy3, hc3zero⟩ :=
      growth_six_profile y3 b3 c3 hb3 hcut3 (hy4.symm.trans h4)
    have hz4form : z4 = (z3 + 1) % 10 + 9 := by
      simpa only [hy3, hc3zero] using hz4
    have hzc3zero : (z3 + e3) / 10 = 0 := by
      rw [hc3zero] at hzc3
      exact hzc3
    have hzc4zero : (z4 + e4) / 10 = 0 := by
      rw [hc4zero] at hzc4
      exact hzc4
    have hz3eq : z3 = 9 :=
      small_sixth_predecessor z3 z4 e3 he3 hzc3zero
        (zero_cut_bound z4 e4 hzc4zero) hz4form
    have hz4eq : z4 = 9 := by
      rw [hz3eq] at hz4form
      exact hz4form
    have he4zero : e4 = 0 :=
      nine_zero_cut e4 (by simpa only [hz4eq] using hzc4zero)
    have hz5eq : z5 = 18 := by
      simpa only [hz4eq, hy4, he4zero] using hz5
    have hc5one : c5 = 1 :=
      eighteen_cut c5 e5 he5 (by simpa only [hz5eq] using hzc5)
    have hy6eq : y6 = 7 := by
      rw [hc5one] at hy6
      exact hy6
    have hz6form : z6 = 9 + (18 + e5) % 10 := by
      simpa only [hz5eq, hy5] using hz6
    have hz6eq : z6 = 17 + e5 :=
      eighteen_next z6 e5 he5 hz6form
    have hc6one : c6 = 1 :=
      positive_cut_bit z6 e6 c6 (lower_seventeen z6 e5 hz6eq) hc6 hzc6
    have hy7 : y7 = 17 := by
      simpa only [hy6eq, hc6one] using h7
    have hz7form : z7 = (17 + e5) % 10 + 8 := by
      simpa only [hy6eq, hc6one, hz6eq, Nat.add_zero] using hz7
    have hc7one : c7 = 1 :=
      positive_cut_bit z7 e7 c7
        (seventeenth_next_lower z7 e5 he5 hz7form) hc7 hzc7
    have hy8 : y8 = 15 := by
      simpa only [hy7, hc7one] using h8
    exact terminal_fifteen y9 c8 hc8
      (by simpa only [hy8] using h9) hterminal
  have hthirteen : y6 = 13 → False := by
    intro hy6
    obtain ⟨hy5, hc5one⟩ :=
      high_thirteen_profile y5 c5 hc5 hcut5 (hy6.symm.trans h6)
    obtain ⟨hy4, hc4one⟩ :=
      low_sixteen_profile y4 c4 hc4 hcut4 (hy5.symm.trans h5)
    have hy3 :=
      growth_seven_profile y3 b3 c3 hy3bound hb3 hc3 hcut3 (hy4.symm.trans h4)
    have hz4hi : z4 ≤ 10 :=
      growth_seven_sixth_upper z3 z4 y3 c3 hc3 hy3 hz4
    have hzc4one : (z4 + e4) / 10 = 1 := by
      rw [hc4one] at hzc4
      exact hzc4
    have hzc5one : (z5 + e5) / 10 = 1 := by
      rw [hc5one] at hzc5
      exact hzc5
    have hz5form : z5 = z4 % 10 + (z4 + e4) % 10 := by
      simpa only [hy4, Nat.add_zero] using hz5
    obtain ⟨_, _, hz5eq, he5one⟩ :=
      middle_high_profile z4 z5 e4 e5 hz4hi he4 he5 hzc4one hz5form hzc5one
    have hz6eq : z6 = 0 := by
      simpa only [hz5eq, hy5, he5one] using hz6
    have hc6zero : c6 = 0 :=
      small_bit_cut e6 c6 he6 (by simpa only [hz6eq, Nat.zero_add] using hzc6)
    have hz7eq : z7 = 4 := by
      simpa only [hz6eq, hy6, hc6zero] using hz7
    have hc7zero : c7 = 0 :=
      four_low_cut e7 c7 he7 (by simpa only [hz7eq] using hzc7)
    have hy7 : y7 = 4 := by
      simpa only [hy6, hc6zero] using h7
    have hy8 : y8 = 8 := by
      simpa only [hy7, hc7zero] using h8
    exact terminal_eight y9 c8 hc8
      (by simpa only [hy8] using h9) hterminal
  exact ⟨fun h => hsmall (Or.inl h), fun h => hsmall (Or.inr h), hthirteen⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnFourEightArithmetic.four_eight_nine_fifth_not_six_seven_thirteen

end P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnFourEightArithmetic
