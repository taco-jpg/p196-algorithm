import P196.Direct196Nongrowth.Earlier000TenElevenFifth
import P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth

/-! SOURCE_ONLY_UNCOMPILED.
The original G3=10,G4=4 branch forces a SAME sixth-column9 seed.
The B/S bound is supplied from the complete existing growing-ancestor result.
No terminal low-column, palindrome, or actual196 exclusion is asserted here. -/
namespace P196.Direct196Nongrowth.Earlier000TenFourthFourSeed

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem four_ports_core
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 4 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 9 ∧ b = 0 ∧ c = 1 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  by_cases hC8 : c ≤ 8
  · have hQuot : (c + 1) / 10 = 0 := by omega
    rw [hQuot] at hCG
    simp only [Nat.mul_zero, Nat.add_zero] at hCG
    omega
  · have hC9 : c = 9 := by omega
    rw [hC9] at hCG
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hCG
    omega

theorem ten_four_fifth_ports
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 4 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 9 ∧ b = 0 ∧ c = 1 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  exact four_ports_core a b c x y z hc hx hy hz hAB hBC hCG

private theorem triple_nine_core
    (a b c g x y z : Nat) (ha : a ≤ 15)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 1 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) :
    a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 0 ∧ y = 1 ∧ z = 1 ∧ g = 9 := by
  have hA9 : 9 ≤ a := by omega
  have hAQ : (a + 1) / 10 = 1 := by omega
  have hABBalance : b + 20 = 2 * a + 1 + x := by
    have hM1 := Nat.mod_add_div (a + 1) 10
    have hM2 := Nat.mod_add_div (a + x) 10
    omega
  have hB9 : 9 ≤ b := by omega
  have hB12 : b ≤ 12 := by omega
  have hC9 : 9 ≤ c := by omega
  have hBExact : b = 9 := by
    by_cases hHigh : 10 ≤ b
    · have hBQ : b / 10 = 1 := by omega
      have hBCBalance : c + 20 = 2 * b + y := by
        have hM1 := Nat.mod_add_div b 10
        have hM2 := Nat.mod_add_div (b + y) 10
        omega
      omega
    · omega
  have hY : y = 1 := by omega
  have hCExact : c = 9 := by
    simpa only [hBExact, hY, Nat.reduceAdd, Nat.reduceMod] using hBC
  have hZ : z = 1 := by omega
  have hAExact : a = 14 := by omega
  have hX : x = 0 := by omega
  refine ⟨hAExact, hBExact, hCExact, hX, hY, hZ, ?_⟩
  simpa only [hCExact, hZ, Nat.reduceAdd, Nat.reduceMod] using hCG

theorem three_reverse_one_sixth_nine
    (a b c g x y z : Nat) (ha : a ≤ 15)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 1 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) :
    a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 0 ∧ y = 1 ∧ z = 1 ∧ g = 9 := by
  exact triple_nine_core a b c g x y z ha hx hy hz hA hB hC hAB hBC hCG

def TenFourFifthPorts (u : Nat → Nat) (L : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 9 ∧ v 4 = 0 ∧ r 4 = 1 ∧
  carry u (L - 5) = 1 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧ carry r 5 = 0

def TenFourSixthNinePorts (u : Nat → Nat) (L : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  u 5 = 14 ∧ v 5 = 9 ∧ r 5 = 9 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 1 ∧
  nextColumns r L 5 = 9

theorem physical_ten_four_fifth_ports
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hP : TenElevenFifthResult u L 10 4) :
    TenElevenFifthResult u L 10 4 ∧ TenFourFifthPorts u L := by
  have hSaved := hP
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, hRL4, hUL5, hVL5, _hRange, _hVBound, _hRBound,
    _hA, _hB, _hC, hAB, hBC, hCG, hTen, _hEleven⟩ := hP
  have hRL5 : carry r 5 = (r 4 + 1) / 10 := by
    change (r 4 + carry r 4) / 10 = (r 4 + 1) / 10
    rw [hRL4]
  have hCGFour : 4 + 10 * ((r 4 + 1) / 10) =
      2 * r 4 + 1 + carry r (L - 5) := by
    have hCGNamed : 4 + 10 * carry r 5 =
        2 * r 4 + 1 + carry r (L - 5) := by
      simpa only [Nat.sub_self, Nat.add_zero] using hCG
    simpa only [hRL5] using hCGNamed
  obtain ⟨hU4, hV4, hR4, hUB5, hVB5, hRB5⟩ :=
    ten_four_fifth_ports (u 4) (v 4) (r 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
      (hTen rfl).2
      (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
      hAB hBC hCGFour
  have hRL5Zero : carry r 5 = 0 := by
    simpa only [hR4, Nat.reduceAdd, Nat.reduceDiv] using hRL5
  exact ⟨hSaved, hU4, hV4, hR4, hUB5, hVB5, hRB5, hUL5, hVL5, hRL5Zero⟩

private theorem nine_ancestor_cases (q s x y z low : Nat)
    (h : TenElevenAncestorCases 9 q s x y z low) :
    (q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
    (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1) := by
  rcases h with ⟨_, hNine⟩ | ⟨hTen, _⟩ | ⟨hEleven, _⟩ |
    ⟨hTwelve, _⟩ | ⟨hThirteen, _⟩
  · exact hNine
  · cases hTen
  · cases hEleven
  · cases hTwelve
  · cases hThirteen

private theorem six_branch_upper
    (s q u x y z : Nat) (hs : s ≤ 13)
    (hx : x ≤ 1) (_hy : y ≤ 1) (hz : z ≤ 1)
    (hS : 1 = (s + x) / 10)
    (hSQ : q = (s + 1) % 10 + (s + x) % 10)
    (hQ : y = (q + z) / 10)
    (hQU : u = q % 10 + (6 + y) % 10) :
    u ≤ 15 := by
  have hS9 : 9 ≤ s := by omega
  have hSLow : (s + 1) / 10 = 1 := by omega
  have hBalance : q + 20 = 2 * s + 1 + x := by
    have hM1 := Nat.mod_add_div (s + 1) 10
    have hM2 := Nat.mod_add_div (s + x) 10
    omega
  have hQ8 : q ≤ 8 := by omega
  have hY : y = 0 := by omega
  have hMod : q % 10 = q := Nat.mod_eq_of_lt (by omega)
  rw [hMod, hY] at hQU
  simp only [Nat.add_zero, Nat.reduceMod] at hQU
  omega

private theorem fifteen_branch_upper (q u y : Nat)
    (hy : y ≤ 1)
    (hQU : u = (q + 1) % 10 + (15 + y) % 10) : u ≤ 15 := by
  have hMod := Nat.mod_lt (q + 1) (by decide : 0 < 10)
  have hDelay : (15 + y) % 10 = 5 + y := by omega
  rw [hDelay] at hQU
  omega

private theorem active_sixth_widths (J K L : Nat) (hJ : 6 ≤ J)
    (hKJ : K = J) (hLK : L = K + 1) :
    5 < J ∧ 4 < K ∧ 5 < K ∧ 5 < L := by omega

theorem physical_nine_ancestor_sixth_upper
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hJ : 6 ≤ J) (hU4 : u 4 = 9)
    (hSUpper : s 5 ≤ s 4 + 1) :
    AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K ∧
      u 5 ≤ 15 := by
  have hSavedHistory := hHistory
  have hSavedAncestor := hAncestor
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hWidth, _hWhole, hQ, hS⟩ := hHistory
  obtain ⟨_hS3, _hQ3, _hSL4, _hQL4, _hSB4, hSL5,
    _hQB4, _hFlat4, _hGrow4, hCases, _hEighteen⟩ := hAncestor
  obtain ⟨h5J, h4K, h5K, h5L⟩ := active_sixth_widths J K L hJ hKJ hLK
  have hSReverse : carry s (J - 5) = (s 5 + carry s (J - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition s J 5 h5J hs.2.2.2.1).2
  have hSQ : q 5 = (s 5 + 1) % 10 + (s 5 + carry s (J - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSL5] using
      (hMapS 5 h5K).symm.trans
        (folded_emission_no_overflow s J 5 h5J hs.2.2.2.1 hS.1)
  have hQReverse : carry q (K - 5) = (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hDelay : extended q K (K - 5) = (q 4 + carry q (K - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hQU : u 5 = (q 5 + carry q 5) % 10 + (q 4 + carry q (K - 5)) % 10 := by
    simpa only [hDelay] using
      (hMapQ 5 h5L).symm.trans (folded_emission_overflow q K 5 h5K hQ.1)
  have hCases9 : TenElevenAncestorCases 9 (q 4) (s 4)
      (carry q (K - 4)) (carry q (K - 5))
      (carry s (J - 5)) (carry q 5) := by
    simpa only [hU4] using hCases
  have hUpper : u 5 ≤ 15 := by
    rcases nine_ancestor_cases (q 4) (s 4)
      (carry q (K - 4)) (carry q (K - 5))
      (carry s (J - 5)) (carry q 5) hCases9 with hSix | hFifteen
    · obtain ⟨hQ4, hS4, _hQB4, hSB5, hQL5⟩ := hSix
      have hS13 : s 5 ≤ 13 := by
        simpa only [hS4, Nat.reduceAdd] using hSUpper
      exact six_branch_upper (s 5) (q 5) (u 5)
        (carry s (J - 6)) (carry q (K - 5)) (carry q (K - 6)) hS13
        (carry_bounded s J hs.2.2.1 (J - 6) (Nat.sub_le J 6))
        (carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5))
        (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
        (by simpa only [hSB5] using hSReverse) hSQ hQReverse
        (by simpa only [hQ4, hQL5, Nat.add_zero] using hQU)
    · obtain ⟨hQ4, _hS4, _hQB4, _hSB5, hQL5⟩ := hFifteen
      exact fifteen_branch_upper (q 5) (u 5) (carry q (K - 5))
        (carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5))
        (by simpa only [hQ4, hQL5] using hQU)
  exact ⟨hSavedHistory, hSavedAncestor, hUpper⟩

private theorem active_sixth (L : Nat) (hL : 6 ≤ L) : 5 < L := by omega

theorem physical_ten_four_sixth_nine
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : TenElevenFifthResult u L 10 4) (hUpper : u 5 ≤ 15) :
    (TenElevenFifthResult u L 10 4 ∧ TenFourFifthPorts u L) ∧
      TenFourSixthNinePorts u L := by
  have hOld := physical_ten_four_fifth_ports u L hu hcU hcV hP
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hU4, _hV4, _hR4, hUB5, hVB5, hRB5, hUL5, hVL5, hRL5⟩ := hOld.2
  have hi : 5 < L := active_sixth L hL
  have hA : 1 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 hi hu.2.2.2.1).2
  have hB : 1 = (v 5 + carry v (L - 6)) / 10 := by
    have hVB5Named : carry v (L - 5) = 1 := hVB5
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB5Named] using
      (folded_carry_transition v L 5 hi hv.2.2.2.1).2
  have hC : 1 = (r 5 + carry r (L - 6)) / 10 := by
    have hRB5Named : carry r (L - 5) = 1 := hRB5
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB5Named] using
      (folded_carry_transition r L 5 hi hr.2.2.2.1).2
  have hAB : v 5 = (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL5] using
      folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
  have hBC : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    have hVL5Named : carry v 5 = 0 := hVL5
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL5Named, Nat.add_zero] using
      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0
  have hCG : nextColumns r L 5 = r 5 % 10 + (r 5 + carry r (L - 6)) % 10 := by
    have hRL5Named : carry r 5 = 0 := hRL5
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL5Named, Nat.add_zero] using
      folded_emission_no_overflow r L 5 hi hr.2.2.2.1 hcR0
  refine ⟨hOld, ?_⟩
  exact three_reverse_one_sixth_nine (u 5) (v 5) (r 5) (nextColumns r L 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6)) hUpper
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hA hB hC hAB hBC hCG

#print axioms ten_four_fifth_ports
#print axioms three_reverse_one_sixth_nine
#print axioms physical_ten_four_fifth_ports
#print axioms physical_nine_ancestor_sixth_upper
#print axioms physical_ten_four_sixth_nine
end P196.Direct196Nongrowth.Earlier000TenFourthFourSeed
