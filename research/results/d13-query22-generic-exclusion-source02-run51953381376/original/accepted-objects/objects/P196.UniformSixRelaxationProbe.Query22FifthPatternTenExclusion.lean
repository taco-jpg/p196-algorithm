import P196.UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules

namespace UniformSixRelaxationProbe
namespace Query22FifthPatternTenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-! Small scalar proof stages. Every arithmetic tactic sees only the
listed natural-number hypotheses; no complete array context is passed to
these private lemmas. The public statement and native limits are unchanged. -/

private theorem small_high (a p out : Nat)
    (ha : a ≤ 8) (hp : p ≤ 1)
    (hh : out = (a + p) / 10) : out = 0 := by
  omega

private theorem ten_high (p out : Nat)
    (hp : p ≤ 1) (hh : out = (10 + p) / 10) : out = 1 := by
  omega

private theorem initial_even_six (ell a m : Nat)
    (hell : ell ≤ 1) (ha : a ≤ 18) (hm : m ≤ 1)
    (he : 7 = (9 + ell) % 10 + a % 10)
    (hl : ell = (a + m) / 10) :
    ell = 1 ∧ a = 17 := by
  have hell1 : ell = 1 := by omega
  rw [hell1] at he hl
  exact ⟨hell1, by omega⟩

private theorem odd_seven_low (ell : Nat)
    (hell : ell ≤ 1)
    (he : 15 = (7 + ell) % 10 + 8) : ell = 0 := by
  omega

private theorem zero_low_sum (a ell : Nat)
    (hl : 0 = (a + ell) / 10) : a + ell ≤ 9 := by
  omega

private theorem even_seventeen_lower (ell n out : Nat)
    (hell : ell ≤ 1)
    (he : out = (17 + ell) % 10 + (n + 1) % 10) :
    7 ≤ out := by
  omega

private theorem odd_no_wrap (a ell out : Nat)
    (hsmall : a + ell ≤ 9)
    (he : out = (a + ell) % 10 + a % 10) :
    out = 2 * a + ell := by
  omega

private theorem forced_six_pair (a e b ell m : Nat)
    (ha7 : 7 ≤ a) (hb18 : b ≤ 18) (hm : m ≤ 1)
    (hlinear : b = 2 * a + e)
    (hl : ell = (b + m) / 10)
    (he : 11 = (15 + ell) % 10 + (b + 1) % 10) :
    b = 14 ∧ a = 7 ∧ e = 0 := by
  have hb14 : 14 ≤ b := by omega
  have hell1 : ell = 1 := by omega
  rw [hell1] at he
  have hb : b = 14 := by omega
  exact ⟨hb, by omega, by omega⟩

private theorem even_seventeen_exact (ell n : Nat)
    (hell : ell ≤ 1) (hn : n ≤ 18)
    (he : 7 = (17 + ell) % 10 + (n + 1) % 10) :
    ell = 0 ∧ n = 9 := by
  omega

private theorem zero_low_at_nine (ell : Nat)
    (hl : 0 = (9 + ell) / 10) : ell = 0 := by
  omega

private theorem nine_tail_lower (n p out : Nat)
    (he : out = 9 + (n + p) % 10) : 9 ≤ out := by
  omega

private theorem nine_sum_rigid (a ell : Nat)
    (ha : 9 ≤ a) (hsum : a + ell ≤ 9) :
    a = 9 ∧ ell = 0 := by
  omega

private theorem low_eighteen (ell tail : Nat)
    (htail : tail ≤ 1)
    (hl : ell = (18 + tail) / 10) : ell = 1 := by
  omega

private theorem odd_eleven_low (ell : Nat)
    (hell : ell ≤ 1)
    (he : 2 = (11 + ell) % 10 + 1) : ell = 0 := by
  omega

private theorem fourteen_low_impossible (ell : Nat)
    (hl : 0 = (14 + ell) / 10) : False := by
  omega

/-- This fourth/fifth-depth pattern contradicts the old 24-row rules.
The shift is even and all required source rows remain in range. -/
theorem fifth_pattern_10_forbidden_at
    (A L H : Nat → Nat → Nat)
    (r : Query22TwoLapTwentyFourRules.Rules A L H)
    (s : Nat) (heven : s % 2 = 0) (horizon : s + 4 ≤ 22)
    (h04 : A s 4 = 0)
    (h14 : A (s + 1) 4 = 10)
    (h24 : A (s + 2) 4 = 0)
    (h34 : A (s + 3) 4 = 6)
    (h05 : A s 5 = 9)
    (h15 : A (s + 1) 5 = 7)
    (h25 : A (s + 2) 5 = 15)
    (h35 : A (s + 3) 5 = 11)
    (h45 : A (s + 4) 5 = 2) : False := by
  have hs0 : s ≤ 22 := by omega
  have hs1 : s + 1 ≤ 22 := by omega
  have hs2 : s + 2 ≤ 22 := by omega
  have hs3 : s + 3 ≤ 22 := by omega
  have ho1bound : s + 1 ≤ 21 := by omega
  have ho3bound : s + 3 ≤ 21 := by omega
  have ho1 : (s + 1) % 2 = 1 := by omega
  have he2 : (s + 2) % 2 = 0 := by omega
  have ho3 : (s + 3) % 2 = 1 := by omega

  have hH04 : H s 4 = 0 :=
    small_high 0 (H s 3) (H s 4) (by decide)
      (r.bounds s hs0 3).2.2
      (by simpa only [h04] using r.high s hs0 4 (by decide) (by decide))
  have hH05 : H s 5 = 0 := by
    simpa only [h05,hH04] using r.high s hs0 5 (by decide) (by decide)
  have hH14 : H (s + 1) 4 = 1 :=
    ten_high (H (s + 1) 3) (H (s + 1) 4)
      (r.bounds (s + 1) hs1 3).2.2
      (by simpa only [h14] using
        r.high (s + 1) hs1 4 (by decide) (by decide))
  have hH15 : H (s + 1) 5 = 0 := by
    simpa only [h15,hH14] using
      r.high (s + 1) hs1 5 (by decide) (by decide)
  have hH24 : H (s + 2) 4 = 0 :=
    small_high 0 (H (s + 2) 3) (H (s + 2) 4) (by decide)
      (r.bounds (s + 2) hs2 3).2.2
      (by simpa only [h24] using
        r.high (s + 2) hs2 4 (by decide) (by decide))
  have hH25 : H (s + 2) 5 = 1 := by
    simpa only [h25,hH24] using
      r.high (s + 2) hs2 5 (by decide) (by decide)
  have hH34 : H (s + 3) 4 = 0 :=
    small_high 6 (H (s + 3) 3) (H (s + 3) 4) (by decide)
      (r.bounds (s + 3) hs3 3).2.2
      (by simpa only [h34] using
        r.high (s + 3) hs3 4 (by decide) (by decide))

  have he05 :
      A (s + 1) 5 = (A s 5 + L s 5) % 10 +
        (A s 6 + H s 5) % 10 :=
    r.even s hs0 heven 5 (by decide) (by decide)
  have hl05 : L s 5 = (A s 6 + L s 6) / 10 :=
    r.low s hs0 5 (by decide) (by decide)
  have hA06 : A s 6 = 17 :=
    (initial_even_six (L s 5) (A s 6) (L s 6)
      (r.bounds s hs0 5).2.1 (r.bounds s hs0 6).1
      (r.bounds s hs0 6).2.1
      (by simpa only [h05,h15,hH05,Nat.add_zero] using he05) hl05).2
  have hH06 : H s 6 = 1 := by
    simpa only [hA06,hH05] using r.high s hs0 6 (by decide) (by decide)

  have hodd15 :
      A (s + 2) 5 = (A (s + 1) 5 + L (s + 1) 5) % 10 +
        (A (s + 1) 5 + H (s + 1) 4) % 10 := by
    simpa only [Nat.add_assoc] using
      r.odd (s + 1) ho1bound ho1 5 (by decide) (by decide)
  have hL15 : L (s + 1) 5 = 0 :=
    odd_seven_low (L (s + 1) 5) (r.bounds (s + 1) hs1 5).2.1
      (by simpa only [h15,h25,hH14] using hodd15)
  have hl15 : L (s + 1) 5 =
      (A (s + 1) 6 + L (s + 1) 6) / 10 :=
    r.low (s + 1) hs1 5 (by decide) (by decide)
  have hsum16 : A (s + 1) 6 + L (s + 1) 6 ≤ 9 :=
    zero_low_sum (A (s + 1) 6) (L (s + 1) 6)
      (by simpa only [hL15] using hl15)

  have he06 :
      A (s + 1) 6 = (A s 6 + L s 6) % 10 +
        (A s 7 + H s 6) % 10 :=
    r.even s hs0 heven 6 (by decide) (by decide)
  have hA16lower : 7 ≤ A (s + 1) 6 :=
    even_seventeen_lower (L s 6) (A s 7) (A (s + 1) 6)
      (r.bounds s hs0 6).2.1
      (by simpa only [hA06,hH06] using he06)
  have hodd16 :
      A (s + 2) 6 = (A (s + 1) 6 + L (s + 1) 6) % 10 +
        (A (s + 1) 6 + H (s + 1) 5) % 10 := by
    simpa only [Nat.add_assoc] using
      r.odd (s + 1) ho1bound ho1 6 (by decide) (by decide)
  have hA26linear :
      A (s + 2) 6 = 2 * A (s + 1) 6 + L (s + 1) 6 :=
    odd_no_wrap (A (s + 1) 6) (L (s + 1) 6) (A (s + 2) 6) hsum16
      (by simpa only [hH15,Nat.add_zero] using hodd16)
  have hl25 : L (s + 2) 5 =
      (A (s + 2) 6 + L (s + 2) 6) / 10 :=
    r.low (s + 2) hs2 5 (by decide) (by decide)
  have he25 :
      A (s + 3) 5 = (A (s + 2) 5 + L (s + 2) 5) % 10 +
        (A (s + 2) 6 + H (s + 2) 5) % 10 := by
    simpa only [Nat.add_assoc] using
      r.even (s + 2) hs2 he2 5 (by decide) (by decide)
  obtain ⟨hA26,hA16,hL16⟩ :=
    forced_six_pair (A (s + 1) 6) (L (s + 1) 6) (A (s + 2) 6)
      (L (s + 2) 5) (L (s + 2) 6)
      hA16lower (r.bounds (s + 2) hs2 6).1
      (r.bounds (s + 2) hs2 6).2.1 hA26linear hl25
      (by simpa only [h25,h35,hH25] using he25)

  obtain ⟨hL06,hA07⟩ :=
    even_seventeen_exact (L s 6) (A s 7)
      (r.bounds s hs0 6).2.1 (r.bounds s hs0 7).1
      (by simpa only [hA16,hA06,hH06] using he06)
  have hl06 : L s 6 = (A s 7 + L s 7) / 10 :=
    r.low s hs0 6 (by decide) (by decide)
  have hL07 : L s 7 = 0 :=
    zero_low_at_nine (L s 7) (by simpa only [hL06,hA07] using hl06)
  have he07 :
      A (s + 1) 7 = (A s 7 + L s 7) % 10 +
        (A s 8 + H s 7) % 10 :=
    r.even s hs0 heven 7 (by decide) (by decide)
  have hA17lower : 9 ≤ A (s + 1) 7 :=
    nine_tail_lower (A s 8) (H s 7) (A (s + 1) 7)
      (by simpa only [hA07,hL07] using he07)
  have hl16 : L (s + 1) 6 =
      (A (s + 1) 7 + L (s + 1) 7) / 10 :=
    r.low (s + 1) hs1 6 (by decide) (by decide)
  have hsum17 : A (s + 1) 7 + L (s + 1) 7 ≤ 9 :=
    zero_low_sum (A (s + 1) 7) (L (s + 1) 7)
      (by simpa only [hL16] using hl16)
  obtain ⟨hA17,hL17⟩ :=
    nine_sum_rigid (A (s + 1) 7) (L (s + 1) 7) hA17lower hsum17
  have hH16 : H (s + 1) 6 = 0 := by
    simpa only [hA16,hH15] using
      r.high (s + 1) hs1 6 (by decide) (by decide)
  have hodd17 :
      A (s + 2) 7 = (A (s + 1) 7 + L (s + 1) 7) % 10 +
        (A (s + 1) 7 + H (s + 1) 6) % 10 := by
    simpa only [Nat.add_assoc] using
      r.odd (s + 1) ho1bound ho1 7 (by decide) (by decide)
  have hA27 : A (s + 2) 7 = 18 := by
    simpa only [hA17,hL17,hH16] using hodd17
  have hl26 : L (s + 2) 6 =
      (A (s + 2) 7 + L (s + 2) 7) / 10 :=
    r.low (s + 2) hs2 6 (by decide) (by decide)
  have hL26 : L (s + 2) 6 = 1 :=
    low_eighteen (L (s + 2) 6) (L (s + 2) 7)
      (r.bounds (s + 2) hs2 7).2.1
      (by simpa only [hA27] using hl26)
  have hH26 : H (s + 2) 6 = 1 := by
    simpa only [hA26,hH25] using
      r.high (s + 2) hs2 6 (by decide) (by decide)
  have he26 :
      A (s + 3) 6 = (A (s + 2) 6 + L (s + 2) 6) % 10 +
        (A (s + 2) 7 + H (s + 2) 6) % 10 := by
    simpa only [Nat.add_assoc] using
      r.even (s + 2) hs2 he2 6 (by decide) (by decide)
  have hA36 : A (s + 3) 6 = 14 := by
    simpa only [hA26,hL26,hA27,hH26] using he26

  have hodd35 :
      A (s + 4) 5 = (A (s + 3) 5 + L (s + 3) 5) % 10 +
        (A (s + 3) 5 + H (s + 3) 4) % 10 := by
    simpa only [Nat.add_assoc] using
      r.odd (s + 3) ho3bound ho3 5 (by decide) (by decide)
  have hL35 : L (s + 3) 5 = 0 :=
    odd_eleven_low (L (s + 3) 5) (r.bounds (s + 3) hs3 5).2.1
      (by simpa only [h35,h45,hH34,Nat.add_zero] using hodd35)
  have hl35 : L (s + 3) 5 =
      (A (s + 3) 6 + L (s + 3) 6) / 10 :=
    r.low (s + 3) hs3 5 (by decide) (by decide)
  exact fourteen_low_impossible (L (s + 3) 6)
    (by simpa only [hL35,hA36] using hl35)

end Query22FifthPatternTenExclusion
end UniformSixRelaxationProbe

#print axioms UniformSixRelaxationProbe.Query22FifthPatternTenExclusion.fifth_pattern_10_forbidden_at
