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

private theorem profile_six_or_seven
    (y3 y4 y5 y6 b3 c3 c4 c5 : Nat)
    (hb3 : b3 ≤ 1) (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hcut3 : (y3 + c3) / 10 = b3)
    (h4 : y4 = (y3 + 1) % 10 + (16 + b3) % 10)
    (hcut4 : (y4 + c4) / 10 = 0)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 1)
    (h6 : y6 = y5 % 10 + (y5 + c5) % 10)
    (hbad : y6 = 6 ∨ y6 = 7) :
    y3 = 9 ∧ c3 = 0 ∧ y4 = 6 ∧ c4 = 0 ∧
      y5 = 13 ∧ y6 = 6 + c5 := by
  have hy5range : 9 ≤ y5 ∧ y5 < 20 := by omega
  have hy5ne : y5 ≠ 9 := by
    intro he
    have hc : c5 = 1 := by omega
    have hy6 : y6 = 9 := by simpa only [he, hc] using h6
    omega
  have hm50 := mod_ten_window y5 (by omega) (by omega)
  have hm51 := mod_ten_window (y5 + c5) (by omega) (by omega)
  have hy5 : y5 = 13 := by omega
  have hy6 : y6 = 6 + c5 := by omega
  have hy4hi : y4 ≤ 9 := by omega
  have hy4ne : y4 ≠ 9 := by
    intro he
    have hc : c4 = 0 := by omega
    have hh : y5 = 9 := by simpa only [he, hc] using h5
    omega
  have hm40 : (y4 + c4) % 10 = y4 + c4 :=
    Nat.mod_eq_of_lt (by omega)
  have hm41 : (y4 + 1) % 10 = y4 + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hy4 : y4 = 6 := by omega
  have hc4zero : c4 = 0 := by omega
  have hm16 := mod_ten_window (16 + b3) (by omega) (by omega)
  have hb3zero : b3 = 0 := by omega
  have hy3hi : y3 ≤ 9 := by omega
  have hy3 : y3 = 9 := by
    by_cases he : y3 < 9
    · have hm : (y3 + 1) % 10 = y3 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · omega
  have hc3zero : c3 = 0 := by omega
  exact ⟨hy3, hc3zero, hy4, hc4zero, hy5, hy6⟩

private theorem profile_thirteen
    (y3 y4 y5 b3 c3 c4 c5 : Nat)
    (hy3bound : y3 ≤ 18)
    (hb3 : b3 ≤ 1) (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hcut3 : (y3 + c3) / 10 = b3)
    (h4 : y4 = (y3 + 1) % 10 + (16 + b3) % 10)
    (hcut4 : (y4 + c4) / 10 = 0)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 1)
    (h6 : 13 = y5 % 10 + (y5 + c5) % 10) :
    (y3 = 0 ∨ (y3 = 9 ∧ c3 = 1)) ∧
      y4 = 7 ∧ c4 = 1 ∧ y5 = 16 ∧ c5 = 1 := by
  have hy5range : 9 ≤ y5 ∧ y5 < 20 := by omega
  have hy5ne : y5 ≠ 9 := by
    intro he
    have hc : c5 = 1 := by omega
    have hh : 13 = 9 := by simpa only [he, hc] using h6
    omega
  have hm50 := mod_ten_window y5 (by omega) (by omega)
  have hm51 := mod_ten_window (y5 + c5) (by omega) (by omega)
  have hy5 : y5 = 16 := by omega
  have hc5one : c5 = 1 := by omega
  have hy4hi : y4 ≤ 9 := by omega
  have hy4ne : y4 ≠ 9 := by
    intro he
    have hc : c4 = 0 := by omega
    have hh : y5 = 9 := by simpa only [he, hc] using h5
    omega
  have hm40 : (y4 + c4) % 10 = y4 + c4 :=
    Nat.mod_eq_of_lt (by omega)
  have hm41 : (y4 + 1) % 10 = y4 + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hy4 : y4 = 7 := by omega
  have hc4one : c4 = 1 := by omega
  have hm16 := mod_ten_window (16 + b3) (by omega) (by omega)
  have hy3 : y3 = 0 ∨ (y3 = 9 ∧ c3 = 1) := by
    have hb : b3 = 0 ∨ b3 = 1 := by omega
    rcases hb with he | he
    · have hy3hi : y3 ≤ 9 := by omega
      have hy3ne : y3 ≠ 9 := by
        intro hn
        have hh := h4
        rw [hn] at hh
        omega
      have hm : (y3 + 1) % 10 = y3 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      exact Or.inl (by omega)
    · have hm := mod_ten_window (y3 + 1) (by omega) (by omega)
      have hy3eq : y3 = 9 := by omega
      exact Or.inr ⟨hy3eq, by omega⟩
  exact ⟨hy3, hy4, hc4one, hy5, hc5one⟩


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
    obtain ⟨hy3, hc3zero, hy4, hc4zero, hy5, hy6⟩ :=
      profile_six_or_seven y3 y4 y5 y6 b3 c3 c4 c5
        hb3 hc3 hc4 hc5 hcut3 h4 hcut4 h5 hcut5 h6 hbad
    have hz4form : z4 = (z3 + 1) % 10 + 9 := by
      simpa only [hy3, hc3zero] using hz4
    have hz4eq : z4 = 9 := by omega
    have he4zero : e4 = 0 := by omega
    have hz5eq : z5 = 18 := by
      simpa only [hz4eq, hy4, he4zero] using hz5
    have hc5one : c5 = 1 := by omega
    have hy6eq : y6 = 7 := by omega
    have hm18 := mod_ten_window (18 + e5) (by omega) (by omega)
    have hz6form : z6 = 9 + (18 + e5) % 10 := by
      simpa only [hz5eq, hy5] using hz6
    have hz6eq : z6 = 17 + e5 := by omega
    have hc6one : c6 = 1 := by omega
    have hy7 : y7 = 17 := by
      simpa only [hy6eq, hc6one] using h7
    have hm6 := mod_ten_window z6 (by omega) (by omega)
    have hz7form : z7 = z6 % 10 + 8 := by
      simpa only [hy6eq, hc6one] using hz7
    have hz7range : 15 ≤ z7 ∧ z7 ≤ 16 := by omega
    have hc7one : c7 = 1 := by omega
    have hy8 : y8 = 15 := by
      simpa only [hy7, hc7one] using h8
    have hm15 := mod_ten_window (15 + c8) (by omega) (by omega)
    have hy9 : y9 = 5 + (15 + c8) % 10 := by
      simpa only [hy8] using h9
    omega
  have hthirteen : y6 = 13 → False := by
    intro hy6
    have h6' : 13 = y5 % 10 + (y5 + c5) % 10 := by
      simpa only [hy6] using h6
    obtain ⟨hy3, hy4, hc4one, hy5, hc5one⟩ :=
      profile_thirteen y3 y4 y5 b3 c3 c4 c5
        hy3bound hb3 hc3 hc4 hc5 hcut3 h4 hcut4 h5 hcut5 h6'
    have hz4hi : z4 ≤ 10 := by
      rcases hy3 with hzero | ⟨hnine, hc3one⟩
      · have hmc : c3 % 10 = c3 := Nat.mod_eq_of_lt (by omega)
        have hh : z4 = z3 % 10 + c3 := by
          simpa only [hzero, Nat.zero_add, Nat.add_zero, hmc] using hz4
        have hm := Nat.mod_lt z3 (by decide : 0 < 10)
        omega
      · have hh : z4 = (z3 + 1) % 10 := by
          simpa only [hnine, hc3one, Nat.add_zero] using hz4
        have hm := Nat.mod_lt (z3 + 1) (by decide : 0 < 10)
        omega
    have hz4lo : 9 ≤ z4 := by omega
    have hz4ne : z4 ≠ 10 := by
      intro heq
      have hm := mod_ten_window (10 + e4) (by omega) (by omega)
      have hh : z5 = (10 + e4) % 10 := by
        simpa only [heq, hy4, Nat.zero_add] using hz5
      omega
    have hz4eq : z4 = 9 := by omega
    have he4one : e4 = 1 := by omega
    have hz5eq : z5 = 9 := by
      simpa only [hz4eq, hy4, he4one] using hz5
    have he5one : e5 = 1 := by omega
    have hz6eq : z6 = 0 := by
      simpa only [hz5eq, hy5, he5one] using hz6
    have hc6zero : c6 = 0 := by omega
    have hz7eq : z7 = 4 := by
      simpa only [hz6eq, hy6, hc6zero] using hz7
    have hc7zero : c7 = 0 := by omega
    have hy7 : y7 = 4 := by
      simpa only [hy6, hc6zero] using h7
    have hy8 : y8 = 8 := by
      simpa only [hy7, hc7zero] using h8
    have hm : (8 + c8) % 10 = 8 + c8 :=
      Nat.mod_eq_of_lt (by omega)
    have hy9 : y9 = 8 + (8 + c8) % 10 := by
      simpa only [hy8] using h9
    omega
  exact ⟨fun h => hsmall (Or.inl h), fun h => hsmall (Or.inr h), hthirteen⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnFourEightArithmetic.four_eight_nine_fifth_not_six_seven_thirteen

end P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnFourEightArithmetic
