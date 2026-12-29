import P196.Direct196Nongrowth.KFourUnitFourIncomingCore

/-! Correlated restrictions from the same three incoming edges.
The Z->Y growing alternative is considered and excluded from Y's sum7/4.
No caller width or room assumption is added. SOURCE_ONLY_UNCOMPILED. -/
namespace Direct196Nongrowth.KFourUnitFourThreeIncomingCore
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge
set_option autoImplicit false
set_option Elab.async false

private theorem ng_seven_first (q a h : Nat)
    (hl : 7 + 10 * a = q) (hh : 7 = q + h) :
    q = 7 ∧ a = 0 ∧ h = 0 := by
  refine ⟨by omega, by omega, by omega⟩

private theorem ng_nine_second (q c h a b : Nat)
    (_hc : c ≤ 1) (hh : h ≤ 1) (hb : b ≤ 9)
    (hl : a + 10 * c = q) (hr : b = q + h) (hs : a + b = 9) :
    q = 4 ∧ c = 0 ∧ h = 1 ∧ a = 4 ∧ b = 5 := by
  have hq : q ≤ 9 := by omega
  have hc0 : c = 0 := by omega
  refine ⟨by omega, hc0, by omega, by omega, by omega⟩

private theorem ng_nine_third (q c h a b : Nat)
    (hc : c ≤ 1) (hh : h ≤ 1)
    (hl : a + 10 * c = q) (hr : b + 10 = q + h) (hs : a + b = 9) :
    h = 1 ∧ ((q = 9 ∧ c = 0 ∧ a = 9 ∧ b = 0) ∨
      (q = 14 ∧ c = 1 ∧ a = 4 ∧ b = 5)) := by
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with hc0 | hc1
  · exact ⟨by omega, Or.inl ⟨by omega, hc0, by omega, by omega⟩⟩
  · exact ⟨by omega, Or.inr ⟨by omega, hc1, by omega, by omega⟩⟩

private theorem growth_seven_second_impossible (q c h a b : Nat)
    (_hc : c ≤ 1) (hh : h ≤ 1)
    (hl : 6 + 10 * c = q) (hr : a + 10 = q + h) (hs : b + a = 4) :
    False := by
  omega

private theorem ng_three_first (q a h : Nat)
    (hl : 3 + 10 * a = q) (hh : 4 = q + h) :
    q = 3 ∧ a = 0 ∧ h = 1 := by
  refine ⟨by omega, by omega, by omega⟩

private theorem ng_four_second (q c h a b : Nat)
    (_hc : c ≤ 1) (hh : h ≤ 1)
    (hl : a + 10 * c = q) (hr : b + 10 = q + h) (hs : a + b = 4) :
    q = 12 ∧ c = 1 ∧ h = 0 ∧ a = 2 ∧ b = 2 := by
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with hc0 | hc1
  · omega
  · refine ⟨by omega, hc1, by omega, by omega, by omega⟩

private theorem ng_nine_fourteen_third (q c h a b t : Nat)
    (hc : c ≤ 1) (hh : h ≤ 1) (hb : b ≤ 9)
    (hl : a + 10 * c = q + 1) (hr : b = q + h)
    (hs : a + b = t) (ht : t = 9 ∨ t = 14) :
    (t = 9 ∧ q = 4 ∧ c = 0 ∧ h = 0 ∧ a = 5 ∧ b = 4) ∨
    (t = 9 ∧ q = 9 ∧ c = 1 ∧ h = 0 ∧ a = 0 ∧ b = 9) ∨
    (t = 14 ∧ q = 6 ∧ c = 0 ∧ h = 1 ∧ a = 7 ∧ b = 7) := by
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with hc0 | hc1
  · rcases ht with ht9 | ht14
    · exact Or.inl ⟨ht9, by omega, hc0, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨ht14, by omega, hc0, by omega, by omega, by omega⟩)
  · rcases ht with ht9 | ht14
    · exact Or.inr (Or.inl ⟨ht9, by omega, hc1, by omega, by omega, by omega⟩)
    · omega

theorem two_incoming_prefix
    (Y X B M L W : Nat) (y x b : Nat → Nat)
    (hY : Canonical Y y M) (hX : Canonical X x L) (hB : Canonical B b W)
    (hYX : step Y = X) (hXB : step X = B)
    (h0 : columnSum b W 0 = 5) (h1 : columnSum b W 1 = 4)
    (h2 : columnSum b W 2 = 9) (hUnit : b 0 = 4) :
    (W = L + 1 ∧ 3 ≤ L ∧
    carry (columnSum x L) L = 1 ∧
    columnSum x L 0 = 14 ∧ columnSum x L 1 = 9 ∧ columnSum x L 2 = 9 ∧
    carry (columnSum x L) 1 = 1 ∧ carry (columnSum x L) 2 = 1 ∧
    carry (columnSum x L) 3 = 1 ∧
    carry (columnSum x L) (L - 1) = 0 ∧
    carry (columnSum x L) (L - 2) = 0 ∧
    carry (columnSum x L) (L - 3) = 0 ∧
    b (W - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (W - 2) = 4 ∧ b (W - 3) = 9 ∧ b (W - 4) = 9) ∧
    (M = L ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (L - 1) = 7 ∧ x 1 = 4 ∧ x (L - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (L - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (L - 3) = 5))) := by
  have hBase := KFourUnitFourIncomingCore.unit_four_incoming_prefix
    X B L W x b hX hB hXB h0 h1 h2 hUnit
  have hL3 : 3 ≤ L := hBase.2.1
  have hq0 : columnSum x L 0 = 14 := hBase.2.2.2.1
  have hq1 : columnSum x L 1 = 9 := hBase.2.2.2.2.1
  have hq2 : columnSum x L 2 = 9 := hBase.2.2.2.2.2.1
  have hx0Bound := hX.2.1 0 (by omega)
  have hxOuter : x 0 + x (L - 1) = 14 := by
    simpa only [columnSum, reflected, Nat.sub_zero] using hq0
  have hxLead : 1 < x (L - 1) := by omega
  let p := columnSum y M
  have hYng : carry p M = 0 :=
    no_overflow_of_target_leading_gt_one hY hX hYX hxLead
  have hxPair : x 0 = 7 ∧ x (L - 1) = 7 := by
    rcases KFourOuterStepImage.nongrowing_outer_digits
      Y X M L y x hY hX hYX hYng with h | h
    · exact ⟨by omega, by omega⟩
    · omega
  have hNext : Canonical X (output p) M := by
    rw [← hYX]
    exact canonical_next_no_overflow Y y M hY hYng
  obtain ⟨hML, hDigits⟩ := canonical_unique hNext hX
  have hM3 : 3 ≤ M := by omega
  have hpBound : ∀ i, i < M → p i ≤ 18 := columnSum_bounded y M hY.2.1
  have hcBound : ∀ i, i ≤ M → carry p i ≤ 1 := carry_bounded p M hpBound
  have hOut (i : Nat) (hi : i < M) : output p i = x i := hDigits i hi
  have hSym0 : p (M - 1) = p 0 := by
    simpa only [Nat.sub_zero] using (columnSum_symmetric y M 0 (by omega)).symm
  have hSym1 : p (M - 2) = p 1 := by
    simpa only [show M - 1 - 1 = M - 2 by omega] using (columnSum_symmetric y M 1 (by omega)).symm
  have hSym2 : p (M - 3) = p 2 := by
    simpa only [show M - 1 - 2 = M - 3 by omega] using (columnSum_symmetric y M 2 (by omega)).symm
  have hZero : carry p 0 = 0 := rfl
  have hHigh0 : output p (M - 1) = 7 := by
    have he := hOut (M - 1) (by omega)
    simpa only [hML, hxPair.2] using he
  have e0 := column_equation p 0
  simp only [Nat.reduceAdd, hZero, Nat.add_zero] at e0
  rw [hOut 0 (by omega), hxPair.1] at e0
  have eh0 := column_equation p (M - 1)
  rw [show M - 1 + 1 = M by omega, hYng, hSym0, hHigh0] at eh0
  simp only [Nat.mul_zero, Nat.add_zero] at eh0
  obtain ⟨hp0, hc1, hh0⟩ := ng_seven_first (p 0) (carry p 1) (carry p (M - 1)) e0 eh0
  have e1 := column_equation p 1
  simp only [Nat.reduceAdd, hc1, Nat.add_zero] at e1
  have eh1 := column_equation p (M - 2)
  rw [show M - 2 + 1 = M - 1 by omega, hh0, hSym1] at eh1
  simp only [Nat.mul_zero, Nat.add_zero] at eh1
  have hs1 : output p 1 + output p (M - 2) = 9 := by
    have he := hq1
    simp only [columnSum, reflected] at he
    rw [show L - 1 - 1 = M - 2 by omega,
      ← hOut 1 (by omega), ← hOut (M - 2) (by omega)] at he
    exact he
  obtain ⟨hp1, hc2, hh1, ho1, hb1⟩ := ng_nine_second
    (p 1) (carry p 2) (carry p (M - 2)) (output p 1) (output p (M - 2))
    (hcBound 2 (by omega)) (hcBound (M - 2) (by omega)) (output_bounded p (M - 2)) e1 eh1 hs1
  have e2 := column_equation p 2
  simp only [Nat.reduceAdd, hc2, Nat.add_zero] at e2
  have eh2 := column_equation p (M - 3)
  rw [show M - 3 + 1 = M - 2 by omega, hh1, hSym2] at eh2
  simp only [Nat.mul_one] at eh2
  have hs2 : output p 2 + output p (M - 3) = 9 := by
    have he := hq2
    simp only [columnSum, reflected] at he
    rw [show L - 1 - 2 = M - 3 by omega,
      ← hOut 2 (by omega), ← hOut (M - 3) (by omega)] at he
    exact he
  obtain ⟨hh2, hCases⟩ := ng_nine_third
    (p 2) (carry p 3) (carry p (M - 3)) (output p 2) (output p (M - 3))
    (hcBound 3 (by omega)) (hcBound (M - 3) (by omega)) e2 eh2 hs2
  have hx1 : x 1 = 4 := by rw [← hOut 1 (by omega)]; exact ho1
  have hxHigh1 : x (L - 2) = 5 := by
    have he := hOut (M - 2) (by omega)
    rw [hb1] at he
    simpa only [hML] using he.symm
  have hCasesX : (p 2 = 9 ∧ carry p 3 = 0 ∧ x 2 = 9 ∧ x (L - 3) = 0) ∨
      (p 2 = 14 ∧ carry p 3 = 1 ∧ x 2 = 4 ∧ x (L - 3) = 5) := by
    have hConverted := hCases
    simp only [hOut 2 (by omega), hOut (M - 3) (by omega)] at hConverted
    simpa only [hML] using hConverted
  exact ⟨hBase, hML, hYng, hxPair.1, hxPair.2, hx1, hxHigh1,
    hp0, hp1, hc1, hc2, hh0, hh1, hh2, hCasesX⟩

theorem three_incoming_prefix
    (Z Y X B R M L W : Nat) (z y x b : Nat → Nat)
    (hZ : Canonical Z z R) (hY : Canonical Y y M)
    (hX : Canonical X x L) (hB : Canonical B b W)
    (hZY : step Z = Y) (hYX : step Y = X) (hXB : step X = B)
    (h0 : columnSum b W 0 = 5) (h1 : columnSum b W 1 = 4)
    (h2 : columnSum b W 2 = 9) (hUnit : b 0 = 4) :
    ((W = L + 1 ∧ 3 ≤ L ∧
    carry (columnSum x L) L = 1 ∧
    columnSum x L 0 = 14 ∧ columnSum x L 1 = 9 ∧ columnSum x L 2 = 9 ∧
    carry (columnSum x L) 1 = 1 ∧ carry (columnSum x L) 2 = 1 ∧
    carry (columnSum x L) 3 = 1 ∧
    carry (columnSum x L) (L - 1) = 0 ∧
    carry (columnSum x L) (L - 2) = 0 ∧
    carry (columnSum x L) (L - 3) = 0 ∧
    b (W - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (W - 2) = 4 ∧ b (W - 3) = 9 ∧ b (W - 4) = 9) ∧
    (M = L ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (L - 1) = 7 ∧ x 1 = 4 ∧ x (L - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (L - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (L - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7))) := by
  have hTwo := two_incoming_prefix Y X B M L W y x b hY hX hB hYX hXB h0 h1 h2 hUnit
  have hL3 : 3 ≤ L := hTwo.1.2.1
  have hTail := hTwo.2
  rcases hTail with ⟨hML, _hYng, _hx0, _hxLast, _hx1, _hxHigh1,
    hp0, hp1, _hyc1, _hyc2, _hyLast, _hyBack2, _hyBack3, hCases⟩
  have hM3 : 3 ≤ M := by omega
  have hp2 : columnSum y M 2 = 9 ∨ columnSum y M 2 = 14 := by
    rcases hCases with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  let r := columnSum z R
  have hrBound : ∀ i, i < R → r i ≤ 18 := columnSum_bounded z R hZ.2.1
  have hcBound : ∀ i, i ≤ R → carry r i ≤ 1 := carry_bounded r R hrBound
  have hSym0 : r (R - 1) = r 0 := by
    simpa only [Nat.sub_zero] using (columnSum_symmetric z R 0 hZ.1).symm
  have hZero : carry r 0 = 0 := rfl
  have hZng : carry r R = 0 := by
    rcases actual_overflow_cases z R hZ.2.1 with hng | hgr
    · exact hng
    · exfalso
      have hNext : Canonical Y (extended r R) (R + 1) := by
        rw [← hZY]
        exact canonical_next_overflow Z z R hZ hgr
      obtain ⟨hWidth, hDigits⟩ := canonical_unique hNext hY
      have hR2 : 2 ≤ R := by omega
      have hLead : y (M - 1) = 1 := by
        have he := hDigits R (by omega)
        simp only [extended, Nat.lt_irrefl, if_false] at he
        simpa only [show M - 1 = R by omega] using (he.symm.trans hgr)
      have hy0 : y 0 = 6 := by
        have he := hp0
        simp only [columnSum, reflected, Nat.sub_zero, hLead] at he
        omega
      have hOut (i : Nat) (hi : i < R) : output r i = y i := by
        have he := hDigits i (by omega)
        simpa only [extended, if_pos hi] using he
      have e0 := column_equation r 0
      simp only [Nat.reduceAdd, hZero, Nat.add_zero] at e0
      rw [hOut 0 (by omega), hy0] at e0
      have eh0 := column_equation r (R - 1)
      rw [show R - 1 + 1 = R by omega, hgr, hSym0] at eh0
      simp only [Nat.mul_one] at eh0
      have hs : y 1 + output r (R - 1) = 4 := by
        have he := hp1
        simp only [columnSum, reflected] at he
        rw [show M - 1 - 1 = R - 1 by omega, ← hOut (R - 1) (by omega)] at he
        exact he
      exact growth_seven_second_impossible (r 0) (carry r 1) (carry r (R - 1))
        (output r (R - 1)) (y 1) (hcBound 1 (by omega))
        (hcBound (R - 1) (by omega)) e0 eh0 hs
  have hyOuter : y 0 + y (M - 1) = 7 := by
    simpa only [columnSum, reflected, Nat.sub_zero] using hp0
  have hyPair : y 0 = 3 ∧ y (M - 1) = 4 := by
    rcases KFourOuterStepImage.nongrowing_outer_digits
      Z Y R M z y hZ hY hZY hZng with h | h
    · omega
    · exact ⟨by omega, by omega⟩
  have hNext : Canonical Y (output r) R := by
    rw [← hZY]
    exact canonical_next_no_overflow Z z R hZ hZng
  obtain ⟨hRM, hDigits⟩ := canonical_unique hNext hY
  have hR3 : 3 ≤ R := by omega
  have hOut (i : Nat) (hi : i < R) : output r i = y i := hDigits i hi
  have hSym1 : r (R - 2) = r 1 := by
    simpa only [show R - 1 - 1 = R - 2 by omega] using (columnSum_symmetric z R 1 (by omega)).symm
  have hSym2 : r (R - 3) = r 2 := by
    simpa only [show R - 1 - 2 = R - 3 by omega] using (columnSum_symmetric z R 2 (by omega)).symm
  have hHigh0 : output r (R - 1) = 4 := by
    have he := hOut (R - 1) (by omega)
    simpa only [hRM, hyPair.2] using he
  have e0 := column_equation r 0
  simp only [Nat.reduceAdd, hZero, Nat.add_zero] at e0
  rw [hOut 0 (by omega), hyPair.1] at e0
  have eh0 := column_equation r (R - 1)
  rw [show R - 1 + 1 = R by omega, hZng, hSym0, hHigh0] at eh0
  simp only [Nat.mul_zero, Nat.add_zero] at eh0
  obtain ⟨hr0, hc1, hh0⟩ := ng_three_first (r 0) (carry r 1) (carry r (R - 1)) e0 eh0
  have e1 := column_equation r 1
  simp only [Nat.reduceAdd, hc1, Nat.add_zero] at e1
  have eh1 := column_equation r (R - 2)
  rw [show R - 2 + 1 = R - 1 by omega, hh0, hSym1] at eh1
  simp only [Nat.mul_one] at eh1
  have hs1 : output r 1 + output r (R - 2) = 4 := by
    have he := hp1
    simp only [columnSum, reflected] at he
    rw [show M - 1 - 1 = R - 2 by omega,
      ← hOut 1 (by omega), ← hOut (R - 2) (by omega)] at he
    exact he
  obtain ⟨hr1, hc2, hh1, ho1, hb1⟩ := ng_four_second
    (r 1) (carry r 2) (carry r (R - 2)) (output r 1) (output r (R - 2))
    (hcBound 2 (by omega)) (hcBound (R - 2) (by omega)) e1 eh1 hs1
  have e2 := column_equation r 2
  simp only [Nat.reduceAdd, hc2] at e2
  have eh2 := column_equation r (R - 3)
  rw [show R - 3 + 1 = R - 2 by omega, hh1, hSym2] at eh2
  simp only [Nat.mul_zero, Nat.add_zero] at eh2
  have hs2 : output r 2 + output r (R - 3) = columnSum y M 2 := by
    have he : y 2 + y (M - 1 - 2) = columnSum y M 2 := rfl
    simpa only [show M - 1 - 2 = R - 3 by omega,
      ← hOut 2 (by omega), ← hOut (R - 3) (by omega)] using he
  have hRaw := ng_nine_fourteen_third
    (r 2) (carry r 3) (carry r (R - 3)) (output r 2) (output r (R - 3))
    (columnSum y M 2) (hcBound 3 (by omega)) (hcBound (R - 3) (by omega))
    (output_bounded r (R - 3)) e2 eh2 hs2 hp2
  have hy1 : y 1 = 2 := by rw [← hOut 1 (by omega)]; exact ho1
  have hyHigh1 : y (M - 2) = 2 := by
    have he := hOut (R - 2) (by omega)
    rw [hb1] at he
    simpa only [hRM] using he.symm
  have hCasesY :
      (columnSum y M 2 = 9 ∧ r 2 = 4 ∧ carry r 3 = 0 ∧ carry r (R - 3) = 0 ∧
        y 2 = 5 ∧ y (M - 3) = 4) ∨
      (columnSum y M 2 = 9 ∧ r 2 = 9 ∧ carry r 3 = 1 ∧ carry r (R - 3) = 0 ∧
        y 2 = 0 ∧ y (M - 3) = 9) ∨
      (columnSum y M 2 = 14 ∧ r 2 = 6 ∧ carry r 3 = 0 ∧ carry r (R - 3) = 1 ∧
        y 2 = 7 ∧ y (M - 3) = 7) := by
    have hConverted := hRaw
    simp only [hOut 2 (by omega), hOut (R - 3) (by omega)] at hConverted
    simpa only [hRM] using hConverted
  have hNotSix : ¬ (y 0 = 6 ∧ y (M - 1) = 1) := by
    intro h
    have hThree := hyPair.1
    have hSix := h.1
    omega
  exact ⟨hTwo, hRM, hZng, hyPair.1, hyPair.2, hy1, hyHigh1,
    hr0, hr1, hc1, hc2, hh0, hh1, hNotSix, hCasesY⟩

#print axioms two_incoming_prefix
#print axioms three_incoming_prefix
end Direct196Nongrowth.KFourUnitFourThreeIncomingCore
