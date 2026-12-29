import P196.NeutralNineCap.EightBulkLateTerminalBoundary

namespace NeutralNineCap.EightBulkEighteenEighthRefinement

open NeutralNineCap.EightBulkLateTerminalBoundary

private theorem small_carry_zero (a x : Nat)
    (ha : a ≤ 8) (hx : x ≤ 1) : (a + x) / 10 = 0 := by
  omega

private theorem middle_carry_one (a x : Nat)
    (ha : 10 ≤ a) (ha' : a ≤ 18) (hx : x ≤ 1) :
    (a + x) / 10 = 1 := by
  omega

private theorem odd_five_to_seven (a x : Nat)
    (ha : 5 ≤ a) (ha' : a ≤ 7) (hx : x ≤ 1) :
    11 ≤ (a + x) % 10 + (a + 1) % 10 ∧
    (a + x) % 10 + (a + 1) % 10 ≤ 16 := by
  omega

private theorem even_eleven_to_sixteen (a : Nat)
    (ha : 11 ≤ a) (ha' : a ≤ 16) :
    3 ≤ (10 + 1) % 10 + (a + 1) % 10 ∧
    (10 + 1) % 10 + (a + 1) % 10 ≤ 8 := by
  omega

private theorem odd_thirteen_bit (x : Nat) (hx : x ≤ 1) :
    6 ≤ (13 + x) % 10 + (13 + 0) % 10 ∧
    (13 + x) % 10 + (13 + 0) % 10 ≤ 7 := by
  omega

private theorem even_six_to_seven (a : Nat)
    (ha : 6 ≤ a) (ha' : a ≤ 7) :
    10 ≤ (13 + 0) % 10 + (a + 1) % 10 ∧
    (13 + 0) % 10 + (a + 1) % 10 ≤ 11 := by
  omega

private theorem trace_phase_thirteen_corner_to_last_twenty_one
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (h130lo : 5 ≤ A 13 0) (h130hi : A 13 0 ≤ 7)
    (h131 : A 13 1 = 15) (h132 : A 13 2 = 3)
    (h133 : A 13 3 = 7) (h134 : A 13 4 = 7)
    (h135 : A 13 5 = 5) :
    A 21 5 = 6 := by
  have hh136 : H 13 6 = 0 := by
    have hh := tr.high_end 13
    change H 13 6 = 0 at hh
    exact hh
  have hh135 : H 13 5 = 0 := by
    simpa [h135, hh136] using tr.high 13 5 (by decide)
  have hh134 : H 13 4 = 0 := by
    simpa [h134, hh135] using tr.high 13 4 (by decide)
  have hh133 : H 13 3 = 0 := by
    simpa [h133, hh134] using tr.high 13 3 (by decide)
  have hh132 : H 13 2 = 0 := by
    simpa [h132, hh133] using tr.high 13 2 (by decide)
  have hh131 : H 13 1 = 1 := by
    simpa [h131, hh132] using tr.high 13 1 (by decide)
  have hl131 : L 13 1 = 0 :=
    (tr.low 13 0 (by decide)).trans
      (small_carry_zero (A 13 0) (L 13 0) (Nat.le_trans h130hi (by decide)) (tr.low_bound 13 0))
  have hl132 : L 13 2 = 1 := by
    simpa [h131, hl131] using tr.low 13 1 (by decide)
  have hl133 : L 13 3 = 0 := by
    simpa [h132, hl132] using tr.low 13 2 (by decide)
  have hl134 : L 13 4 = 0 := by
    simpa [h133, hl133] using tr.low 13 3 (by decide)
  have hl135 : L 13 5 = 0 := by
    simpa [h134, hl134] using tr.low 13 4 (by decide)
  have h140 : 11 ≤ A 14 0 ∧ A 14 0 ≤ 16 := by
    rw [tr.odd 13 (by decide) 0 (by decide), hh131]
    exact odd_five_to_seven (A 13 0) (L 13 0) h130lo h130hi (tr.low_bound 13 0)
  have h141 : A 14 1 = 10 := by
    simpa [h131, hl131, hh132] using tr.odd 13 (by decide) 1 (by decide)
  have h142 : A 14 2 = 7 := by
    simpa [h132, hl132, hh133] using tr.odd 13 (by decide) 2 (by decide)
  have h143 : A 14 3 = 14 := by
    simpa [h133, hl133, hh134] using tr.odd 13 (by decide) 3 (by decide)
  have h144 : A 14 4 = 14 := by
    simpa [h134, hl134, hh135] using tr.odd 13 (by decide) 4 (by decide)
  have h145 : A 14 5 = 10 := by
    simpa [h135, hl135, hh136] using tr.odd 13 (by decide) 5 (by decide)
  have hh146 : H 14 6 = 0 := by
    have hh := tr.high_end 14
    change H 14 6 = 0 at hh
    exact hh
  have hh145 : H 14 5 = 1 := by
    simpa [h145, hh146] using tr.high 14 5 (by decide)
  have hh144 : H 14 4 = 1 := by
    simpa [h144, hh145] using tr.high 14 4 (by decide)
  have hh143 : H 14 3 = 1 := by
    simpa [h143, hh144] using tr.high 14 3 (by decide)
  have hh142 : H 14 2 = 0 := by
    simpa [h142, hh143] using tr.high 14 2 (by decide)
  have hh141 : H 14 1 = 1 := by
    simpa [h141, hh142] using tr.high 14 1 (by decide)
  have hl141 : L 14 1 = 1 :=
    (tr.low 14 0 (by decide)).trans
      (middle_carry_one (A 14 0) (L 14 0) (Nat.le_trans (by decide) h140.1) (Nat.le_trans h140.2 (by decide))
        (tr.low_bound 14 0))
  have hl142 : L 14 2 = 1 := by
    simpa [h141, hl141] using tr.low 14 1 (by decide)
  have hl143 : L 14 3 = 0 := by
    simpa [h142, hl142] using tr.low 14 2 (by decide)
  have hl144 : L 14 4 = 1 := by
    simpa [h143, hl143] using tr.low 14 3 (by decide)
  have hl145 : L 14 5 = 1 := by
    simpa [h144, hl144] using tr.low 14 4 (by decide)
  have h151 : 3 ≤ A 15 1 ∧ A 15 1 ≤ 8 := by
    rw [tr.even 14 (by decide) 1 (by decide) (by decide)]
    simp only [h141, hl141, hh141]
    exact even_eleven_to_sixteen (A 14 0) h140.1 h140.2
  have h152 : A 15 2 = 8 := by
    simpa [h142, hl142, h141, hh142] using tr.even 14 (by decide) 2 (by decide) (by decide)
  have h153 : A 15 3 = 12 := by
    simpa [h143, hl143, h142, hh143] using tr.even 14 (by decide) 3 (by decide) (by decide)
  have h154 : A 15 4 = 10 := by
    simpa [h144, hl144, h143, hh144] using tr.even 14 (by decide) 4 (by decide) (by decide)
  have h155 : A 15 5 = 6 := by
    simpa [h145, hl145, h144, hh145] using tr.even 14 (by decide) 5 (by decide) (by decide)
  have hh156 : H 15 6 = 0 := by
    have hh := tr.high_end 15
    change H 15 6 = 0 at hh
    exact hh
  have hh155 : H 15 5 = 0 := by
    simpa [h155, hh156] using tr.high 15 5 (by decide)
  have hh154 : H 15 4 = 1 := by
    simpa [h154, hh155] using tr.high 15 4 (by decide)
  have hh153 : H 15 3 = 1 := by
    simpa [h153, hh154] using tr.high 15 3 (by decide)
  have hl152 : L 15 2 = 0 :=
    (tr.low 15 1 (by decide)).trans
      (small_carry_zero (A 15 1) (L 15 1) (h151.2) (tr.low_bound 15 1))
  have hl153 : L 15 3 = 0 := by
    simpa [h152, hl152] using tr.low 15 2 (by decide)
  have hl154 : L 15 4 = 1 := by
    simpa [h153, hl153] using tr.low 15 3 (by decide)
  have hl155 : L 15 5 = 1 := by
    simpa [h154, hl154] using tr.low 15 4 (by decide)
  have hl156 : L 15 6 = 0 := by
    simpa [h155, hl155] using tr.low 15 5 (by decide)
  have h161 : A 16 1 = 17 := by
    simpa [h152, hl152, hh153] using tr.crop15 1 (by decide)
  have h162 : A 16 2 = 5 := by
    simpa [h153, hl153, hh154] using tr.crop15 2 (by decide)
  have h163 : A 16 3 = 1 := by
    simpa [h154, hl154, hh155] using tr.crop15 3 (by decide)
  have h164 : A 16 4 = 13 := by
    simpa [h155, hl155, hh156] using tr.crop15 4 (by decide)
  have h165 : A 16 5 = 10 := by
    simpa [hl156] using tr.pad15
  have hh166 : H 16 6 = 1 := by
    have hh := tr.high_end 16
    change H 16 6 = 1 at hh
    exact hh
  have hh165 : H 16 5 = 1 := by
    simpa [h165, hh166] using tr.high 16 5 (by decide)
  have hh164 : H 16 4 = 1 := by
    simpa [h164, hh165] using tr.high 16 4 (by decide)
  have hh163 : H 16 3 = 0 := by
    simpa [h163, hh164] using tr.high 16 3 (by decide)
  have hh162 : H 16 2 = 0 := by
    simpa [h162, hh163] using tr.high 16 2 (by decide)
  have hl162 : L 16 2 = 1 :=
    (tr.low 16 1 (by decide)).trans
      (middle_carry_one (A 16 1) (L 16 1) (by rw [h161]; decide) (by rw [h161]; decide)
        (tr.low_bound 16 1))
  have hl163 : L 16 3 = 0 := by
    simpa [h162, hl162] using tr.low 16 2 (by decide)
  have hl164 : L 16 4 = 0 := by
    simpa [h163, hl163] using tr.low 16 3 (by decide)
  have hl165 : L 16 5 = 1 := by
    simpa [h164, hl164] using tr.low 16 4 (by decide)
  have h172 : A 17 2 = 13 := by
    simpa [h162, hl162, h161, hh162] using tr.even 16 (by decide) 2 (by decide) (by decide)
  have h173 : A 17 3 = 6 := by
    simpa [h163, hl163, h162, hh163] using tr.even 16 (by decide) 3 (by decide) (by decide)
  have h174 : A 17 4 = 5 := by
    simpa [h164, hl164, h163, hh164] using tr.even 16 (by decide) 4 (by decide) (by decide)
  have h175 : A 17 5 = 5 := by
    simpa [h165, hl165, h164, hh165] using tr.even 16 (by decide) 5 (by decide) (by decide)
  have hh176 : H 17 6 = 0 := by
    have hh := tr.high_end 17
    change H 17 6 = 0 at hh
    exact hh
  have hh175 : H 17 5 = 0 := by
    simpa [h175, hh176] using tr.high 17 5 (by decide)
  have hh174 : H 17 4 = 0 := by
    simpa [h174, hh175] using tr.high 17 4 (by decide)
  have hh173 : H 17 3 = 0 := by
    simpa [h173, hh174] using tr.high 17 3 (by decide)
  have hl173 : L 17 3 = 1 :=
    (tr.low 17 2 (by decide)).trans
      (middle_carry_one (A 17 2) (L 17 2) (by rw [h172]; decide) (by rw [h172]; decide)
        (tr.low_bound 17 2))
  have hl174 : L 17 4 = 0 := by
    simpa [h173, hl173] using tr.low 17 3 (by decide)
  have hl175 : L 17 5 = 0 := by
    simpa [h174, hl174] using tr.low 17 4 (by decide)
  have h182 : 6 ≤ A 18 2 ∧ A 18 2 ≤ 7 := by
    rw [tr.odd 17 (by decide) 2 (by decide), h172, hh173]
    exact odd_thirteen_bit (L 17 2) (tr.low_bound 17 2)
  have h183 : A 18 3 = 13 := by
    simpa [h173, hl173, hh174] using tr.odd 17 (by decide) 3 (by decide)
  have h184 : A 18 4 = 10 := by
    simpa [h174, hl174, hh175] using tr.odd 17 (by decide) 4 (by decide)
  have h185 : A 18 5 = 10 := by
    simpa [h175, hl175, hh176] using tr.odd 17 (by decide) 5 (by decide)
  have hh186 : H 18 6 = 0 := by
    have hh := tr.high_end 18
    change H 18 6 = 0 at hh
    exact hh
  have hh185 : H 18 5 = 1 := by
    simpa [h185, hh186] using tr.high 18 5 (by decide)
  have hh184 : H 18 4 = 1 := by
    simpa [h184, hh185] using tr.high 18 4 (by decide)
  have hh183 : H 18 3 = 1 := by
    simpa [h183, hh184] using tr.high 18 3 (by decide)
  have hl183 : L 18 3 = 0 :=
    (tr.low 18 2 (by decide)).trans
      (small_carry_zero (A 18 2) (L 18 2) (Nat.le_trans h182.2 (by decide)) (tr.low_bound 18 2))
  have hl184 : L 18 4 = 1 := by
    simpa [h183, hl183] using tr.low 18 3 (by decide)
  have hl185 : L 18 5 = 1 := by
    simpa [h184, hl184] using tr.low 18 4 (by decide)
  have h193 : 10 ≤ A 19 3 ∧ A 19 3 ≤ 11 := by
    rw [tr.even 18 (by decide) 3 (by decide) (by decide)]
    simp only [h183, hl183, hh183]
    exact even_six_to_seven (A 18 2) h182.1 h182.2
  have h194 : A 19 4 = 5 := by
    simpa [h184, hl184, h183, hh184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have h195 : A 19 5 = 2 := by
    simpa [h185, hl185, h184, hh185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have hh196 : H 19 6 = 0 := by
    have hh := tr.high_end 19
    change H 19 6 = 0 at hh
    exact hh
  have hh195 : H 19 5 = 0 := by
    simpa [h195, hh196] using tr.high 19 5 (by decide)
  have hl194 : L 19 4 = 1 :=
    (tr.low 19 3 (by decide)).trans
      (middle_carry_one (A 19 3) (L 19 3) (h193.1) (Nat.le_trans h193.2 (by decide))
        (tr.low_bound 19 3))
  have hl195 : L 19 5 = 0 := by
    simpa [h194, hl194] using tr.low 19 4 (by decide)
  have h204 : A 20 4 = 11 := by
    simpa [h194, hl194, hh195] using tr.odd 19 (by decide) 4 (by decide)
  have h205 : A 20 5 = 4 := by
    simpa [h195, hl195, hh196] using tr.odd 19 (by decide) 5 (by decide)
  have hh206 : H 20 6 = 1 := by
    have hh := tr.high_end 20
    change H 20 6 = 1 at hh
    exact hh
  have hh205 : H 20 5 = 0 := by
    simpa [h205, hh206] using tr.high 20 5 (by decide)
  have hl205 : L 20 5 = 1 :=
    (tr.low 20 4 (by decide)).trans
      (middle_carry_one (A 20 4) (L 20 4) (by rw [h204]; decide) (by rw [h204]; decide)
        (tr.low_bound 20 4))
  simpa [h205, hl205, h204, hh205] using
    tr.even 20 (by decide) 5 (by decide) (by decide)

theorem returning_phase_thirteen_twelve_corner_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0 < k)
    (h : EightBulkMass.ReturningRightCaps (304 * k) R)
    (hw : 6 ≤ (R 0).length)
    (h6lo : 5 ≤ capCell k R 13 6) (h6hi : capCell k R 13 6 ≤ 7)
    (h5 : capCell k R 13 5 = 15) (h4 : capCell k R 13 4 = 3)
    (h3 : capCell k R 13 3 = 7) (h2 : capCell k R 13 2 = 7)
    (h1 : capCell k R 13 1 = 5) :
    False := by
  have tr := actual_tail_trace k R hk h hw
  have cell_eq (u i : Nat) (hi : i ≤ 5) :
      tailCell k R u i = capCell k R u (6 - i) :=
    actual_tail_cap k R hw u i hi
  have last := trace_phase_thirteen_corner_to_last_twenty_one
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    (by simpa only [cell_eq 13 0 (by decide)] using h6lo)
    (by simpa only [cell_eq 13 0 (by decide)] using h6hi)
    (by simpa only [cell_eq 13 1 (by decide)] using h5)
    (by simpa only [cell_eq 13 2 (by decide)] using h4)
    (by simpa only [cell_eq 13 3 (by decide)] using h3)
    (by simpa only [cell_eq 13 4 (by decide)] using h2)
    (by simpa only [cell_eq 13 5 (by decide)] using h1)
  have last6 : capCell k R 21 1 = 6 := by
    simpa only [cell_eq 21 5 (by decide)] using last
  have terminal := returning_phase_twenty_one_terminal_classification k R hk h hw
  rcases terminal with h0 | h2 | h5 | h7
  · have hh := h0.1
    omega
  · have hh := h2.1
    omega
  · have hh := h5.1
    omega
  · have hh := h7.1
    omega

#print axioms returning_phase_thirteen_twelve_corner_impossible

end NeutralNineCap.EightBulkEighteenEighthRefinement
