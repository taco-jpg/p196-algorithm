import P196.NeutralNineCap.EightBulkLateTerminalBoundary

namespace NeutralNineCap.EightBulkEighteenTenCornerExclusion

open NeutralNineCap.EightBulkLateTerminalBoundary

/-- These arithmetic helpers contain only their displayed scalar variables.
No complete return or scan history is passed to omega. -/
private theorem small_carry_zero (a x : Nat)
    (ha : a ≤ 8) (hx : x ≤ 1) : (a + x) / 10 = 0 := by
  omega

private theorem middle_carry_one (a x : Nat)
    (ha : 10 ≤ a) (ha' : a ≤ 18) (hx : x ≤ 1) :
    (a + x) / 10 = 1 := by
  omega

private theorem odd_four_range (x : Nat) (hx : x ≤ 1) :
    9 ≤ (4 + x) % 10 + (4 + 1) % 10 ∧
    (4 + x) % 10 + (4 + 1) % 10 ≤ 10 := by
  omega

private theorem nine_ten_even_split (a x : Nat)
    (ha : 9 ≤ a) (ha' : a ≤ 10) (hx : x ≤ 1) :
    (2 + (a + x) / 10) % 10 + a % 10 = 3 ∨
    (2 + (a + x) / 10) % 10 + a % 10 = 11 ∨
    (2 + (a + x) / 10) % 10 + a % 10 = 12 := by
  omega

private theorem odd_three_range (x : Nat) (hx : x ≤ 1) :
    7 ≤ (3 + x) % 10 + (3 + 1) % 10 ∧
    (3 + x) % 10 + (3 + 1) % 10 ≤ 8 := by
  omega

private theorem odd_eleven_twelve_range (a x : Nat)
    (ha : 11 ≤ a) (ha' : a ≤ 12) (hx : x ≤ 1) :
    3 ≤ (a + x) % 10 + (a + 1) % 10 ∧
    (a + x) % 10 + (a + 1) % 10 ≤ 6 := by
  omega

private theorem even_seven_eight_range (a : Nat)
    (ha : 7 ≤ a) (ha' : a ≤ 8) :
    16 ≤ (9 + 0) % 10 + (a + 0) % 10 ∧
    (9 + 0) % 10 + (a + 0) % 10 ≤ 17 := by
  omega

private theorem odd_sixteen_seventeen_range (a x : Nat)
    (ha : 16 ≤ a) (ha' : a ≤ 17) (hx : x ≤ 1) :
    13 ≤ (a + x) % 10 + (a + 1) % 10 ∧
    (a + x) % 10 + (a + 1) % 10 ≤ 16 := by
  omega

private theorem even_thirteen_sixteen_range (a : Nat)
    (ha : 13 ≤ a) (ha' : a ≤ 16) :
    4 ≤ (9 + 1) % 10 + (a + 1) % 10 ∧
    (9 + 1) % 10 + (a + 1) % 10 ≤ 7 := by
  omega

private theorem even_zero_small (a : Nat) (ha : a ≤ 8) :
    (0 + 0) % 10 + (a + 0) % 10 = a := by
  omega

private theorem odd_eight_range (x : Nat) (hx : x ≤ 1) :
    16 ≤ (8 + x) % 10 + (8 + 0) % 10 ∧
    (8 + x) % 10 + (8 + 0) % 10 ≤ 17 := by
  omega

private theorem even_sixteen_seventeen_range (a : Nat)
    (ha : 16 ≤ a) (ha' : a ≤ 17) :
    10 ≤ (12 + 1) % 10 + (a + 1) % 10 ∧
    (12 + 1) % 10 + (a + 1) % 10 ≤ 11 := by
  omega

private theorem phase_thirteen_to_fifteen
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (h130 : A 13 0 = 4) (h131 : A 13 1 = 11)
    (h132 : A 13 2 = 3) (h133 : A 13 3 = 7)
    (h134 : A 13 4 = 7) (h135 : A 13 5 = 5) :
    (A 15 1 = 3 ∨ A 15 1 = 11 ∨ A 15 1 = 12) ∧
    A 15 2 = 9 ∧ A 15 3 = 12 ∧ A 15 4 = 10 ∧ A 15 5 = 6 := by
  have hh136 : H 13 6 = 0 := by
    have hb := tr.high_end 13
    change H 13 6 = 0 at hb
    exact hb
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
      (small_carry_zero (A 13 0) (L 13 0) (by rw [h130]; decide) (tr.low_bound 13 0))
  have hl132 : L 13 2 = 1 := by
    simpa [h131, hl131] using tr.low 13 1 (by decide)
  have hl133 : L 13 3 = 0 := by
    simpa [h132, hl132] using tr.low 13 2 (by decide)
  have hl134 : L 13 4 = 0 := by
    simpa [h133, hl133] using tr.low 13 3 (by decide)
  have hl135 : L 13 5 = 0 := by
    simpa [h134, hl134] using tr.low 13 4 (by decide)
  have h140 : 9 ≤ A 14 0 ∧ A 14 0 ≤ 10 := by
    rw [tr.odd 13 (by decide) 0 (by decide), h130, hh131]
    exact odd_four_range (L 13 0) (tr.low_bound 13 0)
  have h141 : A 14 1 = 2 := by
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
    have hb := tr.high_end 14
    change H 14 6 = 0 at hb
    exact hb
  have hh145 : H 14 5 = 1 := by
    simpa [h145, hh146] using tr.high 14 5 (by decide)
  have hh144 : H 14 4 = 1 := by
    simpa [h144, hh145] using tr.high 14 4 (by decide)
  have hh143 : H 14 3 = 1 := by
    simpa [h143, hh144] using tr.high 14 3 (by decide)
  have hh142 : H 14 2 = 0 := by
    simpa [h142, hh143] using tr.high 14 2 (by decide)
  have hh141 : H 14 1 = 0 := by
    simpa [h141, hh142] using tr.high 14 1 (by decide)
  have hl142 : L 14 2 = 0 :=
    (tr.low 14 1 (by decide)).trans
      (small_carry_zero (A 14 1) (L 14 1) (by rw [h141]; decide) (tr.low_bound 14 1))
  have hl143 : L 14 3 = 0 := by
    simpa [h142, hl142] using tr.low 14 2 (by decide)
  have hl144 : L 14 4 = 1 := by
    simpa [h143, hl143] using tr.low 14 3 (by decide)
  have hl145 : L 14 5 = 1 := by
    simpa [h144, hl144] using tr.low 14 4 (by decide)
  have h151 : A 15 1 = 3 ∨ A 15 1 = 11 ∨ A 15 1 = 12 := by
    rw [tr.even 14 (by decide) 1 (by decide) (by decide)]
    simp only [h141, hh141]
    rw [tr.low 14 0 (by decide)]
    exact nine_ten_even_split (A 14 0) (L 14 0) h140.1 h140.2 (tr.low_bound 14 0)
  have h152 : A 15 2 = 9 := by
    simpa [h142, hl142, h141, hh142] using tr.even 14 (by decide) 2 (by decide) (by decide)
  have h153 : A 15 3 = 12 := by
    simpa [h143, hl143, h142, hh143] using tr.even 14 (by decide) 3 (by decide) (by decide)
  have h154 : A 15 4 = 10 := by
    simpa [h144, hl144, h143, hh144] using tr.even 14 (by decide) 4 (by decide) (by decide)
  have h155 : A 15 5 = 6 := by
    simpa [h145, hl145, h144, hh145] using tr.even 14 (by decide) 5 (by decide) (by decide)
  exact ⟨h151, h152, h153, h154, h155⟩

private theorem phase_fifteen_three_impossible
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (h151 : A 15 1 = 3) (h152 : A 15 2 = 9)
    (h153 : A 15 3 = 12) (h154 : A 15 4 = 10)
    (h155 : A 15 5 = 6) : False := by
  have hh156 : H 15 6 = 0 := by
    have hb := tr.high_end 15
    change H 15 6 = 0 at hb
    exact hb
  have hh155 : H 15 5 = 0 := by
    simpa [h155, hh156] using tr.high 15 5 (by decide)
  have hh154 : H 15 4 = 1 := by
    simpa [h154, hh155] using tr.high 15 4 (by decide)
  have hh153 : H 15 3 = 1 := by
    simpa [h153, hh154] using tr.high 15 3 (by decide)
  have hh152 : H 15 2 = 1 := by
    simpa [h152, hh153] using tr.high 15 2 (by decide)
  have hl152 : L 15 2 = 0 :=
    (tr.low 15 1 (by decide)).trans
      (small_carry_zero (A 15 1) (L 15 1) (by rw [h151]; decide) (tr.low_bound 15 1))
  have hl153 : L 15 3 = 0 := by
    simpa [h152, hl152] using tr.low 15 2 (by decide)
  have hl154 : L 15 4 = 1 := by
    simpa [h153, hl153] using tr.low 15 3 (by decide)
  have hl155 : L 15 5 = 1 := by
    simpa [h154, hl154] using tr.low 15 4 (by decide)
  have hl156 : L 15 6 = 0 := by
    simpa [h155, hl155] using tr.low 15 5 (by decide)
  have h160 : 7 ≤ A 16 0 ∧ A 16 0 ≤ 8 := by
    rw [tr.crop15 0 (by decide), h151, hh152]
    exact odd_three_range (L 15 1) (tr.low_bound 15 1)
  have h161 : A 16 1 = 9 := by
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
    have hb := tr.high_end 16
    change H 16 6 = 1 at hb
    exact hb
  have hh165 : H 16 5 = 1 := by
    simpa [h165, hh166] using tr.high 16 5 (by decide)
  have hh164 : H 16 4 = 1 := by
    simpa [h164, hh165] using tr.high 16 4 (by decide)
  have hh163 : H 16 3 = 0 := by
    simpa [h163, hh164] using tr.high 16 3 (by decide)
  have hh162 : H 16 2 = 0 := by
    simpa [h162, hh163] using tr.high 16 2 (by decide)
  have hh161 : H 16 1 = 0 := by
    simpa [h161, hh162] using tr.high 16 1 (by decide)
  have hl161 : L 16 1 = 0 :=
    (tr.low 16 0 (by decide)).trans
      (small_carry_zero (A 16 0) (L 16 0) h160.2 (tr.low_bound 16 0))
  have hl162 : L 16 2 = 0 := by
    simpa [h161, hl161] using tr.low 16 1 (by decide)
  have hl163 : L 16 3 = 0 := by
    simpa [h162, hl162] using tr.low 16 2 (by decide)
  have hl164 : L 16 4 = 0 := by
    simpa [h163, hl163] using tr.low 16 3 (by decide)
  have hl165 : L 16 5 = 1 := by
    simpa [h164, hl164] using tr.low 16 4 (by decide)
  have h171 : 16 ≤ A 17 1 ∧ A 17 1 ≤ 17 := by
    rw [tr.even 16 (by decide) 1 (by decide) (by decide)]
    simp only [h161, hl161, hh161]
    exact even_seven_eight_range (A 16 0) h160.1 h160.2
  have h172 : A 17 2 = 14 := by
    simpa [h162, hl162, h161, hh162] using tr.even 16 (by decide) 2 (by decide) (by decide)
  have h173 : A 17 3 = 6 := by
    simpa [h163, hl163, h162, hh163] using tr.even 16 (by decide) 3 (by decide) (by decide)
  have h174 : A 17 4 = 5 := by
    simpa [h164, hl164, h163, hh164] using tr.even 16 (by decide) 4 (by decide) (by decide)
  have h175 : A 17 5 = 5 := by
    simpa [h165, hl165, h164, hh165] using tr.even 16 (by decide) 5 (by decide) (by decide)
  have hh176 : H 17 6 = 0 := by
    have hb := tr.high_end 17
    change H 17 6 = 0 at hb
    exact hb
  have hh175 : H 17 5 = 0 := by
    simpa [h175, hh176] using tr.high 17 5 (by decide)
  have hh174 : H 17 4 = 0 := by
    simpa [h174, hh175] using tr.high 17 4 (by decide)
  have hh173 : H 17 3 = 0 := by
    simpa [h173, hh174] using tr.high 17 3 (by decide)
  have hh172 : H 17 2 = 1 := by
    simpa [h172, hh173] using tr.high 17 2 (by decide)
  have hl172 : L 17 2 = 1 :=
    (tr.low 17 1 (by decide)).trans
      (middle_carry_one (A 17 1) (L 17 1) (Nat.le_trans (by decide) h171.1) (Nat.le_trans h171.2 (by decide)) (tr.low_bound 17 1))
  have hl173 : L 17 3 = 1 := by
    simpa [h172, hl172] using tr.low 17 2 (by decide)
  have hl174 : L 17 4 = 0 := by
    simpa [h173, hl173] using tr.low 17 3 (by decide)
  have hl175 : L 17 5 = 0 := by
    simpa [h174, hl174] using tr.low 17 4 (by decide)
  have h181 : 13 ≤ A 18 1 ∧ A 18 1 ≤ 16 := by
    rw [tr.odd 17 (by decide) 1 (by decide), hh172]
    exact odd_sixteen_seventeen_range (A 17 1) (L 17 1) h171.1 h171.2 (tr.low_bound 17 1)
  have h182 : A 18 2 = 9 := by
    simpa [h172, hl172, hh173] using tr.odd 17 (by decide) 2 (by decide)
  have h183 : A 18 3 = 13 := by
    simpa [h173, hl173, hh174] using tr.odd 17 (by decide) 3 (by decide)
  have h184 : A 18 4 = 10 := by
    simpa [h174, hl174, hh175] using tr.odd 17 (by decide) 4 (by decide)
  have h185 : A 18 5 = 10 := by
    simpa [h175, hl175, hh176] using tr.odd 17 (by decide) 5 (by decide)
  have hh186 : H 18 6 = 0 := by
    have hb := tr.high_end 18
    change H 18 6 = 0 at hb
    exact hb
  have hh185 : H 18 5 = 1 := by
    simpa [h185, hh186] using tr.high 18 5 (by decide)
  have hh184 : H 18 4 = 1 := by
    simpa [h184, hh185] using tr.high 18 4 (by decide)
  have hh183 : H 18 3 = 1 := by
    simpa [h183, hh184] using tr.high 18 3 (by decide)
  have hh182 : H 18 2 = 1 := by
    simpa [h182, hh183] using tr.high 18 2 (by decide)
  have hl182 : L 18 2 = 1 :=
    (tr.low 18 1 (by decide)).trans
      (middle_carry_one (A 18 1) (L 18 1) (Nat.le_trans (by decide) h181.1) (Nat.le_trans h181.2 (by decide)) (tr.low_bound 18 1))
  have hl183 : L 18 3 = 1 := by
    simpa [h182, hl182] using tr.low 18 2 (by decide)
  have hl184 : L 18 4 = 1 := by
    simpa [h183, hl183] using tr.low 18 3 (by decide)
  have hl185 : L 18 5 = 1 := by
    simpa [h184, hl184] using tr.low 18 4 (by decide)
  have h192 : 4 ≤ A 19 2 ∧ A 19 2 ≤ 7 := by
    rw [tr.even 18 (by decide) 2 (by decide) (by decide)]
    simp only [h182, hl182, hh182]
    exact even_thirteen_sixteen_range (A 18 1) h181.1 h181.2
  have h193 : A 19 3 = 4 := by
    simpa [h183, hl183, h182, hh183] using tr.even 18 (by decide) 3 (by decide) (by decide)
  have h194 : A 19 4 = 5 := by
    simpa [h184, hl184, h183, hh184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have h195 : A 19 5 = 2 := by
    simpa [h185, hl185, h184, hh185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have hh196 : H 19 6 = 0 := by
    have hb := tr.high_end 19
    change H 19 6 = 0 at hb
    exact hb
  have hh195 : H 19 5 = 0 := by
    simpa [h195, hh196] using tr.high 19 5 (by decide)
  have hh194 : H 19 4 = 0 := by
    simpa [h194, hh195] using tr.high 19 4 (by decide)
  have hl193 : L 19 3 = 0 :=
    (tr.low 19 2 (by decide)).trans
      (small_carry_zero (A 19 2) (L 19 2) (Nat.le_trans h192.2 (by decide)) (tr.low_bound 19 2))
  have hl194 : L 19 4 = 0 := by
    simpa [h193, hl193] using tr.low 19 3 (by decide)
  have hl195 : L 19 5 = 0 := by
    simpa [h194, hl194] using tr.low 19 4 (by decide)
  have h203 : A 20 3 = 8 := by
    simpa [h193, hl193, hh194] using tr.odd 19 (by decide) 3 (by decide)
  have h204 : A 20 4 = 10 := by
    simpa [h194, hl194, hh195] using tr.odd 19 (by decide) 4 (by decide)
  have h205 : A 20 5 = 4 := by
    simpa [h195, hl195, hh196] using tr.odd 19 (by decide) 5 (by decide)
  have hh206 : H 20 6 = 1 := by
    have hb := tr.high_end 20
    change H 20 6 = 1 at hb
    exact hb
  have hh205 : H 20 5 = 0 := by
    simpa [h205, hh206] using tr.high 20 5 (by decide)
  have hh204 : H 20 4 = 1 := by
    simpa [h204, hh205] using tr.high 20 4 (by decide)
  have hl204 : L 20 4 = 0 :=
    (tr.low 20 3 (by decide)).trans
      (small_carry_zero (A 20 3) (L 20 3) (by rw [h203]; decide) (tr.low_bound 20 3))
  have hl205 : L 20 5 = 1 := by
    simpa [h204, hl204] using tr.low 20 4 (by decide)
  have h214 : A 21 4 = 9 := by
    simpa [h204, hl204, h203, hh204] using tr.even 20 (by decide) 4 (by decide) (by decide)
  have h215 : A 21 5 = 5 := by
    simpa [h205, hl205, h204, hh205] using tr.even 20 (by decide) 5 (by decide) (by decide)
  have bound := tail_last_five_penult_le_eight A L H tr h215
  have bad : (9 : Nat) ≤ 8 := by simpa only [h214] using bound
  exact (by decide : ¬ ((9 : Nat) ≤ 8)) bad

private theorem phase_fifteen_eleven_twelve_impossible
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (h151lo : 11 ≤ A 15 1) (h151hi : A 15 1 ≤ 12)
    (h152 : A 15 2 = 9) (h153 : A 15 3 = 12)
    (h154 : A 15 4 = 10) (h155 : A 15 5 = 6) : False := by
  have hh156 : H 15 6 = 0 := by
    have hb := tr.high_end 15
    change H 15 6 = 0 at hb
    exact hb
  have hh155 : H 15 5 = 0 := by
    simpa [h155, hh156] using tr.high 15 5 (by decide)
  have hh154 : H 15 4 = 1 := by
    simpa [h154, hh155] using tr.high 15 4 (by decide)
  have hh153 : H 15 3 = 1 := by
    simpa [h153, hh154] using tr.high 15 3 (by decide)
  have hh152 : H 15 2 = 1 := by
    simpa [h152, hh153] using tr.high 15 2 (by decide)
  have hl152 : L 15 2 = 1 :=
    (tr.low 15 1 (by decide)).trans
      (middle_carry_one (A 15 1) (L 15 1) (Nat.le_trans (by decide) h151lo) (Nat.le_trans h151hi (by decide)) (tr.low_bound 15 1))
  have hl153 : L 15 3 = 1 := by
    simpa [h152, hl152] using tr.low 15 2 (by decide)
  have hl154 : L 15 4 = 1 := by
    simpa [h153, hl153] using tr.low 15 3 (by decide)
  have hl155 : L 15 5 = 1 := by
    simpa [h154, hl154] using tr.low 15 4 (by decide)
  have hl156 : L 15 6 = 0 := by
    simpa [h155, hl155] using tr.low 15 5 (by decide)
  have h160 : 3 ≤ A 16 0 ∧ A 16 0 ≤ 6 := by
    rw [tr.crop15 0 (by decide), hh152]
    exact odd_eleven_twelve_range (A 15 1) (L 15 1) h151lo h151hi (tr.low_bound 15 1)
  have h161 : A 16 1 = 0 := by
    simpa [h152, hl152, hh153] using tr.crop15 1 (by decide)
  have h162 : A 16 2 = 6 := by
    simpa [h153, hl153, hh154] using tr.crop15 2 (by decide)
  have h163 : A 16 3 = 1 := by
    simpa [h154, hl154, hh155] using tr.crop15 3 (by decide)
  have h164 : A 16 4 = 13 := by
    simpa [h155, hl155, hh156] using tr.crop15 4 (by decide)
  have h165 : A 16 5 = 10 := by
    simpa [hl156] using tr.pad15
  have hh166 : H 16 6 = 1 := by
    have hb := tr.high_end 16
    change H 16 6 = 1 at hb
    exact hb
  have hh165 : H 16 5 = 1 := by
    simpa [h165, hh166] using tr.high 16 5 (by decide)
  have hh164 : H 16 4 = 1 := by
    simpa [h164, hh165] using tr.high 16 4 (by decide)
  have hh163 : H 16 3 = 0 := by
    simpa [h163, hh164] using tr.high 16 3 (by decide)
  have hh162 : H 16 2 = 0 := by
    simpa [h162, hh163] using tr.high 16 2 (by decide)
  have hh161 : H 16 1 = 0 := by
    simpa [h161, hh162] using tr.high 16 1 (by decide)
  have hl161 : L 16 1 = 0 :=
    (tr.low 16 0 (by decide)).trans
      (small_carry_zero (A 16 0) (L 16 0) (Nat.le_trans h160.2 (by decide)) (tr.low_bound 16 0))
  have hl162 : L 16 2 = 0 := by
    simpa [h161, hl161] using tr.low 16 1 (by decide)
  have hl163 : L 16 3 = 0 := by
    simpa [h162, hl162] using tr.low 16 2 (by decide)
  have hl164 : L 16 4 = 0 := by
    simpa [h163, hl163] using tr.low 16 3 (by decide)
  have hl165 : L 16 5 = 1 := by
    simpa [h164, hl164] using tr.low 16 4 (by decide)
  have h171eq : A 17 1 = A 16 0 := by
    rw [tr.even 16 (by decide) 1 (by decide) (by decide), h161, hl161, hh161]
    exact even_zero_small (A 16 0) (Nat.le_trans h160.2 (by decide))
  have h171 : 3 ≤ A 17 1 ∧ A 17 1 ≤ 6 := by
    simpa only [h171eq] using h160
  have h172 : A 17 2 = 6 := by
    simpa [h162, hl162, h161, hh162] using tr.even 16 (by decide) 2 (by decide) (by decide)
  have h173 : A 17 3 = 7 := by
    simpa [h163, hl163, h162, hh163] using tr.even 16 (by decide) 3 (by decide) (by decide)
  have h174 : A 17 4 = 5 := by
    simpa [h164, hl164, h163, hh164] using tr.even 16 (by decide) 4 (by decide) (by decide)
  have h175 : A 17 5 = 5 := by
    simpa [h165, hl165, h164, hh165] using tr.even 16 (by decide) 5 (by decide) (by decide)
  have hh176 : H 17 6 = 0 := by
    have hb := tr.high_end 17
    change H 17 6 = 0 at hb
    exact hb
  have hh175 : H 17 5 = 0 := by
    simpa [h175, hh176] using tr.high 17 5 (by decide)
  have hh174 : H 17 4 = 0 := by
    simpa [h174, hh175] using tr.high 17 4 (by decide)
  have hh173 : H 17 3 = 0 := by
    simpa [h173, hh174] using tr.high 17 3 (by decide)
  have hl172 : L 17 2 = 0 :=
    (tr.low 17 1 (by decide)).trans
      (small_carry_zero (A 17 1) (L 17 1) (Nat.le_trans h171.2 (by decide)) (tr.low_bound 17 1))
  have hl173 : L 17 3 = 0 := by
    simpa [h172, hl172] using tr.low 17 2 (by decide)
  have hl174 : L 17 4 = 0 := by
    simpa [h173, hl173] using tr.low 17 3 (by decide)
  have hl175 : L 17 5 = 0 := by
    simpa [h174, hl174] using tr.low 17 4 (by decide)
  have h182 : A 18 2 = 12 := by
    simpa [h172, hl172, hh173] using tr.odd 17 (by decide) 2 (by decide)
  have h183 : A 18 3 = 14 := by
    simpa [h173, hl173, hh174] using tr.odd 17 (by decide) 3 (by decide)
  have h184 : A 18 4 = 10 := by
    simpa [h174, hl174, hh175] using tr.odd 17 (by decide) 4 (by decide)
  have h185 : A 18 5 = 10 := by
    simpa [h175, hl175, hh176] using tr.odd 17 (by decide) 5 (by decide)
  have hh186 : H 18 6 = 0 := by
    have hb := tr.high_end 18
    change H 18 6 = 0 at hb
    exact hb
  have hh185 : H 18 5 = 1 := by
    simpa [h185, hh186] using tr.high 18 5 (by decide)
  have hh184 : H 18 4 = 1 := by
    simpa [h184, hh185] using tr.high 18 4 (by decide)
  have hh183 : H 18 3 = 1 := by
    simpa [h183, hh184] using tr.high 18 3 (by decide)
  have hl183 : L 18 3 = 1 :=
    (tr.low 18 2 (by decide)).trans
      (middle_carry_one (A 18 2) (L 18 2) (by rw [h182]; decide) (by rw [h182]; decide) (tr.low_bound 18 2))
  have hl184 : L 18 4 = 1 := by
    simpa [h183, hl183] using tr.low 18 3 (by decide)
  have hl185 : L 18 5 = 1 := by
    simpa [h184, hl184] using tr.low 18 4 (by decide)
  have h193 : A 19 3 = 8 := by
    simpa [h183, hl183, h182, hh183] using tr.even 18 (by decide) 3 (by decide) (by decide)
  have h194 : A 19 4 = 6 := by
    simpa [h184, hl184, h183, hh184] using tr.even 18 (by decide) 4 (by decide) (by decide)
  have h195 : A 19 5 = 2 := by
    simpa [h185, hl185, h184, hh185] using tr.even 18 (by decide) 5 (by decide) (by decide)
  have hh196 : H 19 6 = 0 := by
    have hb := tr.high_end 19
    change H 19 6 = 0 at hb
    exact hb
  have hh195 : H 19 5 = 0 := by
    simpa [h195, hh196] using tr.high 19 5 (by decide)
  have hh194 : H 19 4 = 0 := by
    simpa [h194, hh195] using tr.high 19 4 (by decide)
  have hl194 : L 19 4 = 0 :=
    (tr.low 19 3 (by decide)).trans
      (small_carry_zero (A 19 3) (L 19 3) (by rw [h193]; decide) (tr.low_bound 19 3))
  have hl195 : L 19 5 = 0 := by
    simpa [h194, hl194] using tr.low 19 4 (by decide)
  have h203 : 16 ≤ A 20 3 ∧ A 20 3 ≤ 17 := by
    rw [tr.odd 19 (by decide) 3 (by decide), h193, hh194]
    exact odd_eight_range (L 19 3) (tr.low_bound 19 3)
  have h204 : A 20 4 = 12 := by
    simpa [h194, hl194, hh195] using tr.odd 19 (by decide) 4 (by decide)
  have h205 : A 20 5 = 4 := by
    simpa [h195, hl195, hh196] using tr.odd 19 (by decide) 5 (by decide)
  have hh206 : H 20 6 = 1 := by
    have hb := tr.high_end 20
    change H 20 6 = 1 at hb
    exact hb
  have hh205 : H 20 5 = 0 := by
    simpa [h205, hh206] using tr.high 20 5 (by decide)
  have hh204 : H 20 4 = 1 := by
    simpa [h204, hh205] using tr.high 20 4 (by decide)
  have hl204 : L 20 4 = 1 :=
    (tr.low 20 3 (by decide)).trans
      (middle_carry_one (A 20 3) (L 20 3) (Nat.le_trans (by decide) h203.1) (Nat.le_trans h203.2 (by decide)) (tr.low_bound 20 3))
  have hl205 : L 20 5 = 1 := by
    simpa [h204, hl204] using tr.low 20 4 (by decide)
  have h214 : 10 ≤ A 21 4 ∧ A 21 4 ≤ 11 := by
    rw [tr.even 20 (by decide) 4 (by decide) (by decide)]
    simp only [h204, hl204, hh204]
    exact even_sixteen_seventeen_range (A 20 3) h203.1 h203.2
  have h215 : A 21 5 = 7 := by
    simpa [h205, hl205, h204, hh205] using tr.even 20 (by decide) 5 (by decide) (by decide)
  have bound := tail_last_seven_penult_le_nine A L H tr h215
  have bad : (10 : Nat) ≤ 9 := Nat.le_trans h214.1 bound
  exact (by decide : ¬ ((10 : Nat) ≤ 9)) bad

private theorem trace_phase_thirteen_ten_corner_impossible
    (A L H : Nat → Nat → Nat) (tr : TailTrace A L H)
    (h130 : A 13 0 = 4) (h131 : A 13 1 = 11)
    (h132 : A 13 2 = 3) (h133 : A 13 3 = 7)
    (h134 : A 13 4 = 7) (h135 : A 13 5 = 5) : False := by
  rcases phase_thirteen_to_fifteen A L H tr h130 h131 h132 h133 h134 h135 with
    ⟨h151, h152, h153, h154, h155⟩
  rcases h151 with h3 | h11 | h12
  · exact phase_fifteen_three_impossible A L H tr h3 h152 h153 h154 h155
  · exact phase_fifteen_eleven_twelve_impossible A L H tr
      (by rw [h11]; decide) (by rw [h11]; decide) h152 h153 h154 h155
  · exact phase_fifteen_eleven_twelve_impossible A L H tr
      (by rw [h12]; decide) (by rw [h12]; decide) h152 h153 h154 h155

/-- A genuine six-cell phase13 corner of the SAME return is impossible.
No relation is imposed on any unlisted entering low carry. -/
theorem returning_phase_thirteen_ten_corner_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0 < k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 6 ≤ (R 0).length)
    (h6 : capCell k R 13 6 = 4) (h5 : capCell k R 13 5 = 11)
    (h4 : capCell k R 13 4 = 3) (h3 : capCell k R 13 3 = 7)
    (h2 : capCell k R 13 2 = 7) (h1 : capCell k R 13 1 = 5) :
    False := by
  have tr := actual_tail_trace k R hk h hw
  have cell_eq (u i : Nat) (hi : i ≤ 5) :
      tailCell k R u i = capCell k R u (6-i) :=
    actual_tail_cap k R hw u i hi
  exact trace_phase_thirteen_ten_corner_impossible
    (tailCell k R) (tailLow k R) (tailHigh k R) tr
    (by simpa only [cell_eq 13 0 (by decide)] using h6)
    (by simpa only [cell_eq 13 1 (by decide)] using h5)
    (by simpa only [cell_eq 13 2 (by decide)] using h4)
    (by simpa only [cell_eq 13 3 (by decide)] using h3)
    (by simpa only [cell_eq 13 4 (by decide)] using h2)
    (by simpa only [cell_eq 13 5 (by decide)] using h1)

#print axioms returning_phase_thirteen_ten_corner_impossible

end NeutralNineCap.EightBulkEighteenTenCornerExclusion
