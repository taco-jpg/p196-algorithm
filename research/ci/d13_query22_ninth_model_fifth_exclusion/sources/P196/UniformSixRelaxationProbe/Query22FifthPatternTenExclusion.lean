import P196.UniformSixRelaxationProbe.Query22TwoLapTwentyFourRules

namespace UniformSixRelaxationProbe
namespace Query22FifthPatternTenExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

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

  have hH04 : H s 4 = 0 := by
    have hh : H s 4 = (A s 4 + H s 3) / 10 :=
      r.high s hs0 4 (by decide) (by decide)
    have hb : H s 3 ≤ 1 := (r.bounds s hs0 3).2.2
    omega
  have hH05 : H s 5 = 0 := by
    have hh : H s 5 = (A s 5 + H s 4) / 10 :=
      r.high s hs0 5 (by decide) (by decide)
    omega
  have hH14 : H (s + 1) 4 = 1 := by
    have hh : H (s + 1) 4 =
        (A (s + 1) 4 + H (s + 1) 3) / 10 :=
      r.high (s + 1) hs1 4 (by decide) (by decide)
    have hb : H (s + 1) 3 ≤ 1 := (r.bounds (s + 1) hs1 3).2.2
    omega
  have hH15 : H (s + 1) 5 = 0 := by
    have hh : H (s + 1) 5 =
        (A (s + 1) 5 + H (s + 1) 4) / 10 :=
      r.high (s + 1) hs1 5 (by decide) (by decide)
    omega
  have hH24 : H (s + 2) 4 = 0 := by
    have hh : H (s + 2) 4 =
        (A (s + 2) 4 + H (s + 2) 3) / 10 :=
      r.high (s + 2) hs2 4 (by decide) (by decide)
    have hb : H (s + 2) 3 ≤ 1 := (r.bounds (s + 2) hs2 3).2.2
    omega
  have hH25 : H (s + 2) 5 = 1 := by
    have hh : H (s + 2) 5 =
        (A (s + 2) 5 + H (s + 2) 4) / 10 :=
      r.high (s + 2) hs2 5 (by decide) (by decide)
    omega
  have hH34 : H (s + 3) 4 = 0 := by
    have hh : H (s + 3) 4 =
        (A (s + 3) 4 + H (s + 3) 3) / 10 :=
      r.high (s + 3) hs3 4 (by decide) (by decide)
    have hb : H (s + 3) 3 ≤ 1 := (r.bounds (s + 3) hs3 3).2.2
    omega

  have he05 :
      A (s + 1) 5 = (A s 5 + L s 5) % 10 +
        (A s 6 + H s 5) % 10 :=
    r.even s hs0 heven 5 (by decide) (by decide)
  have hL05 : L s 5 = 1 := by
    have hb : L s 5 ≤ 1 := (r.bounds s hs0 5).2.1
    omega
  have hA06 : A s 6 = 17 := by
    have hl : L s 5 = (A s 6 + L s 6) / 10 :=
      r.low s hs0 5 (by decide) (by decide)
    have hbA : A s 6 ≤ 18 := (r.bounds s hs0 6).1
    have hbL : L s 6 ≤ 1 := (r.bounds s hs0 6).2.1
    omega
  have hH06 : H s 6 = 1 := by
    have hh : H s 6 = (A s 6 + H s 5) / 10 :=
      r.high s hs0 6 (by decide) (by decide)
    omega

  have hodd15 :
      A (s + 2) 5 = (A (s + 1) 5 + L (s + 1) 5) % 10 +
        (A (s + 1) 5 + H (s + 1) 4) % 10 := by
    simpa only [Nat.add_assoc] using
      r.odd (s + 1) ho1bound ho1 5 (by decide) (by decide)
  have hL15 : L (s + 1) 5 = 0 := by
    have hb : L (s + 1) 5 ≤ 1 := (r.bounds (s + 1) hs1 5).2.1
    omega
  have hsum16 : A (s + 1) 6 + L (s + 1) 6 ≤ 9 := by
    have hl : L (s + 1) 5 =
        (A (s + 1) 6 + L (s + 1) 6) / 10 :=
      r.low (s + 1) hs1 5 (by decide) (by decide)
    omega

  have he06 :
      A (s + 1) 6 = (A s 6 + L s 6) % 10 +
        (A s 7 + H s 6) % 10 :=
    r.even s hs0 heven 6 (by decide) (by decide)
  have hA16lower : 7 ≤ A (s + 1) 6 := by
    have hb : L s 6 ≤ 1 := (r.bounds s hs0 6).2.1
    omega
  have hodd16 :
      A (s + 2) 6 = (A (s + 1) 6 + L (s + 1) 6) % 10 +
        (A (s + 1) 6 + H (s + 1) 5) % 10 := by
    simpa only [Nat.add_assoc] using
      r.odd (s + 1) ho1bound ho1 6 (by decide) (by decide)
  have hA26linear :
      A (s + 2) 6 = 2 * A (s + 1) 6 + L (s + 1) 6 := by
    omega
  have hA26lower : 14 ≤ A (s + 2) 6 := by omega
  have hL25 : L (s + 2) 5 = 1 := by
    have hl : L (s + 2) 5 =
        (A (s + 2) 6 + L (s + 2) 6) / 10 :=
      r.low (s + 2) hs2 5 (by decide) (by decide)
    have hbA : A (s + 2) 6 ≤ 18 := (r.bounds (s + 2) hs2 6).1
    have hbL : L (s + 2) 6 ≤ 1 := (r.bounds (s + 2) hs2 6).2.1
    omega
  have he25 :
      A (s + 3) 5 = (A (s + 2) 5 + L (s + 2) 5) % 10 +
        (A (s + 2) 6 + H (s + 2) 5) % 10 := by
    simpa only [Nat.add_assoc] using
      r.even (s + 2) hs2 he2 5 (by decide) (by decide)
  have hA26 : A (s + 2) 6 = 14 := by
    have hb : A (s + 2) 6 ≤ 18 := (r.bounds (s + 2) hs2 6).1
    omega
  have hA16 : A (s + 1) 6 = 7 := by omega
  have hL16 : L (s + 1) 6 = 0 := by omega

  have hL06 : L s 6 = 0 := by
    have hb : L s 6 ≤ 1 := (r.bounds s hs0 6).2.1
    omega
  have hA07 : A s 7 = 9 := by
    have hb : A s 7 ≤ 18 := (r.bounds s hs0 7).1
    omega
  have hL07 : L s 7 = 0 := by
    have hl : L s 6 = (A s 7 + L s 7) / 10 :=
      r.low s hs0 6 (by decide) (by decide)
    have hb : L s 7 ≤ 1 := (r.bounds s hs0 7).2.1
    omega
  have he07 :
      A (s + 1) 7 = (A s 7 + L s 7) % 10 +
        (A s 8 + H s 7) % 10 :=
    r.even s hs0 heven 7 (by decide) (by decide)
  have hA17lower : 9 ≤ A (s + 1) 7 := by omega
  have hsum17 : A (s + 1) 7 + L (s + 1) 7 ≤ 9 := by
    have hl : L (s + 1) 6 =
        (A (s + 1) 7 + L (s + 1) 7) / 10 :=
      r.low (s + 1) hs1 6 (by decide) (by decide)
    omega
  have hA17 : A (s + 1) 7 = 9 := by omega
  have hL17 : L (s + 1) 7 = 0 := by omega
  have hH16 : H (s + 1) 6 = 0 := by
    have hh : H (s + 1) 6 =
        (A (s + 1) 6 + H (s + 1) 5) / 10 :=
      r.high (s + 1) hs1 6 (by decide) (by decide)
    omega
  have hodd17 :
      A (s + 2) 7 = (A (s + 1) 7 + L (s + 1) 7) % 10 +
        (A (s + 1) 7 + H (s + 1) 6) % 10 := by
    simpa only [Nat.add_assoc] using
      r.odd (s + 1) ho1bound ho1 7 (by decide) (by decide)
  have hA27 : A (s + 2) 7 = 18 := by omega
  have hL26 : L (s + 2) 6 = 1 := by
    have hl : L (s + 2) 6 =
        (A (s + 2) 7 + L (s + 2) 7) / 10 :=
      r.low (s + 2) hs2 6 (by decide) (by decide)
    have hb : L (s + 2) 7 ≤ 1 := (r.bounds (s + 2) hs2 7).2.1
    omega
  have hH26 : H (s + 2) 6 = 1 := by
    have hh : H (s + 2) 6 =
        (A (s + 2) 6 + H (s + 2) 5) / 10 :=
      r.high (s + 2) hs2 6 (by decide) (by decide)
    omega
  have he26 :
      A (s + 3) 6 = (A (s + 2) 6 + L (s + 2) 6) % 10 +
        (A (s + 2) 7 + H (s + 2) 6) % 10 := by
    simpa only [Nat.add_assoc] using
      r.even (s + 2) hs2 he2 6 (by decide) (by decide)
  have hA36 : A (s + 3) 6 = 14 := by omega

  have hodd35 :
      A (s + 4) 5 = (A (s + 3) 5 + L (s + 3) 5) % 10 +
        (A (s + 3) 5 + H (s + 3) 4) % 10 := by
    simpa only [Nat.add_assoc] using
      r.odd (s + 3) ho3bound ho3 5 (by decide) (by decide)
  have hL35 : L (s + 3) 5 = 0 := by
    have hb : L (s + 3) 5 ≤ 1 := (r.bounds (s + 3) hs3 5).2.1
    omega
  have hl35 : L (s + 3) 5 =
      (A (s + 3) 6 + L (s + 3) 6) / 10 :=
    r.low (s + 3) hs3 5 (by decide) (by decide)
  omega

end Query22FifthPatternTenExclusion
end UniformSixRelaxationProbe

#print axioms UniformSixRelaxationProbe.Query22FifthPatternTenExclusion.fifth_pattern_10_forbidden_at
