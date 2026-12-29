import P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar
import P196.Direct196Nongrowth.Earlier000TenFourthEightProfiles
import P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
import P196.Direct196Nongrowth.TerminalTenEightSixthProfiles

/-! SOURCE_ONLY_UNCOMPILED.
SAME Q/U/V/R ancestry collapses the G8 sixth-output6/7 arms.
All prior physical contracts are retained. -/
namespace P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenEightSixSevenScalar
open P196.Direct196Nongrowth.Earlier000TenFourthEightProfiles
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.TerminalTenEightSixthProfiles

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem ten_ancestor_seven_base
    (a q s x y z p : Nat)
    (h : TenElevenAncestorCases a q s x y z p) (ha : a = 10) :
    q = 7 + 9 * p := by
  rcases h with h9 | h10 | h11 | h12 | h13
  · have hA := h9.1
    omega
  · rcases h10.2 with hLow | hHigh
    · rcases hLow with ⟨hQ, _hS, _hX, _hZ, hP⟩
      simpa only [hP, Nat.mul_zero, Nat.add_zero] using hQ
    · rcases hHigh with ⟨hQ, _hS, _hX, _hZ, hP⟩
      simpa only [hP, Nat.mul_one, Nat.reduceAdd] using hQ
  · have hA := h11.1
    omega
  · have hA := h12.1
    omega
  · have hA := h13.1
    omega

theorem physical_ten_ancestor_seven_upper
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hK : 7 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hU4 : u 4 = 10) (hU5 : u 5 = 7) :
    (AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K) ∧
      u 6 ≤ 10 := by
  have hSaved := hHistory
  have hASaved := hAncestor
  obtain ⟨_hK3, _hJ3, hLK, _hKJ, hQU, _hSQ, _hWidth, _hTwo, hQ, _hS⟩ :=
    hHistory
  obtain ⟨_hS3, _hQ3, _hSL4, _hQL4, _hSB4, _hSL5, _hQB4,
    _hS4Eq, _hU4Eq, hCases, _hLast⟩ := hAncestor
  have hQ4 : q 4 = 7 + 9 * carry q 5 :=
    ten_ancestor_seven_base (u 4) (q 4) (s 4)
      (carry q (K - 4)) (carry q (K - 5))
      (carry s (J - 5)) (carry q 5) hCases hU4
  have h6K : 6 < K := Nat.lt_of_lt_of_le (by decide : 6 < 7) hK
  have h5K : 5 < K := Nat.lt_trans (by decide : 5 < 6) h6K
  have h4K : 4 < K := Nat.lt_trans (by decide : 4 < 6) h6K
  have hKL : K ≤ L := by
    rw [hLK]
    exact Nat.le_succ K
  have h5L : 5 < L := Nat.lt_of_lt_of_le h5K hKL
  have h6L : 6 < L := Nat.lt_of_lt_of_le h6K hKL
  have hcQ : carry q K = 1 := hQ.1
  have hReverse : carry q (K - 5) = (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hDelay5 : extended q K (K - 5) = (q 4 + carry q (K - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hOutput : 7 = (q 5 + carry q 5) % 10 +
      (7 + 9 * carry q 5 + carry q (K - 5)) % 10 := by
    simpa only [hQU 5 h5L, hU5, hDelay5, hQ4] using
      folded_emission_overflow q K 5 h5K hcQ
  have hDelayBound := seven_same_base_delay_le_one
    (q 5) (carry q 5) (carry q (K - 5)) (carry q (K - 6))
    (hq.2.2.1 5 h5K)
    (carry_bounded q K hq.2.2.1 5 (Nat.le_of_lt h5K))
    (carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5))
    (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
    hReverse hOutput
  have hDelay6 : extended q K (K - 6) = (q 5 + carry q (K - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 5 h5K hq.2.2.2.1
  have hU6 : u 6 = (q 6 + carry q 6) % 10 + (q 5 + carry q (K - 6)) % 10 := by
    simpa only [hQU 6 h6L, hDelay6] using
      folded_emission_overflow q K 6 h6K hcQ
  have hDigit : (q 6 + carry q 6) % 10 ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
  have hUpper : u 6 ≤ 10 := by
    rw [hU6]
    exact Nat.add_le_add hDigit hDelayBound
  exact ⟨⟨hSaved, hASaved⟩, hUpper⟩

theorem physical_ten_eight_six_seven_collapse
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hK : 7 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hEight : TenEightUpstream u L)
    (hCase : nextColumns (nextColumns (nextColumns u L) L) L 5 = 6 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 5 = 7) :
    AncestorHistory s q u J K L ∧
    TenElevenAncestorFifth s q u J K ∧
    TenEightUpstream u L ∧
    nextColumns (nextColumns (nextColumns u L) L) L 5 = 6 ∧
    nextColumns (nextColumns (nextColumns u L) L) L 6 ≤ 2 := by
  have hSaved := hEight
  let v := nextColumns u L
  let r := nextColumns v L
  have hVFlat : carry v L = 0 := hcV
  have hRFlat : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  have hLK : L = K + 1 := hHistory.2.2.1
  have h6K : 6 < K := Nat.lt_of_lt_of_le (by decide : 6 < 7) hK
  have hKL : K ≤ L := by
    rw [hLK]
    exact Nat.le_succ K
  have h6L : 6 < L := Nat.lt_of_lt_of_le h6K hKL
  have h5L : 5 < L := Nat.lt_trans (by decide : 5 < 6) h6L
  obtain ⟨_hOld, hU4, _hV4, _hR4, hUB5, hVB5, hRB5,
    hUL5, hVL5, hRL5⟩ := hEight
  have hVBack5 : carry v (L - 5) = 1 := hVB5
  have hRBack5 : carry r (L - 5) = 1 := hRB5
  have hVLow5 : carry v 5 = 0 := hVL5
  have hRLow5 : carry r 5 = 0 := hRL5
  have hA5 : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 h5L hu.2.2.2.1).2
  have hB5 : 1 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVBack5] using
      (folded_carry_transition v L 5 h5L hv.2.2.2.1).2
  have hC5 : 1 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack5] using
      (folded_carry_transition r L 5 h5L hr.2.2.2.1).2
  have hAB5 : v 5 = (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL5] using
      folded_emission_no_overflow u L 5 h5L hu.2.2.2.1 hcU
  have hBC5 : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 h5L hv.2.2.2.1 hVFlat
  have hCG5 : nextColumns r L 5 = r 5 % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRLow5, Nat.add_zero] using
      folded_emission_no_overflow r L 5 h5L hr.2.2.2.1 hRFlat
  have hGCase : nextColumns r L 5 = 6 ∨ nextColumns r L 5 = 7 := hCase
  have hPorts := zero_one_one_six_seven_ports (u 5) (v 5) (r 5) (nextColumns r L 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (hv.2.2.1 5 h5L) (hr.2.2.1 5 h5L)
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hA5 hB5 hC5 hAB5 hBC5 hCG5 hGCase
  obtain ⟨hU5, hV5, hR5, hUB6, hVB6, hG5Eq⟩ := hPorts
  have hUpper := (physical_ten_ancestor_seven_upper s q u J K L
    hq hK hHistory hAncestor hU4 hU5).2
  have hUL6 : carry u 6 = 0 := by
    simpa only [Nat.reduceAdd, hU5, hUL5, Nat.reduceDiv] using
      (folded_carry_transition u L 5 h5L hu.2.2.2.1).1
  have hVL6 : carry v 6 = 1 := by
    simpa only [Nat.reduceAdd, hV5, hVLow5, Nat.add_zero, Nat.reduceDiv] using
      (folded_carry_transition v L 5 h5L hv.2.2.2.1).1
  have hRL6 : carry r 6 = 1 := by
    simpa only [Nat.reduceAdd, hR5, hRLow5, Nat.add_zero, Nat.reduceDiv] using
      (folded_carry_transition r L 5 h5L hr.2.2.2.1).1
  have hA6 : 1 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB6] using
      (folded_carry_transition u L 6 h6L hu.2.2.2.1).2
  have hB6 : 1 = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB6] using
      (folded_carry_transition v L 6 h6L hv.2.2.2.1).2
  have hAB6 : v 6 = u 6 % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL6, Nat.add_zero] using
      folded_emission_no_overflow u L 6 h6L hu.2.2.2.1 hcU
  have hBC6 : r 6 = (v 6 + 1) % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL6] using
      folded_emission_no_overflow v L 6 h6L hv.2.2.2.1 hVFlat
  have hCollapse := two_reverse_one_small_input (u 6) (v 6) (r 6)
    (carry u (L - 7)) (carry v (L - 7)) hUpper
    (carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7))
    (carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7))
    hA6 hB6 hAB6 hBC6
  have hR6 : r 6 = 0 := hCollapse.2.2.1
  have hRBit := carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hRBitLt : carry r (L - 7) < 10 :=
    Nat.lt_of_le_of_lt hRBit (by decide : 1 < 10)
  have hRBitDiv : carry r (L - 7) / 10 = 0 := Nat.div_eq_of_lt hRBitLt
  have hRBitMod : carry r (L - 7) % 10 = carry r (L - 7) :=
    Nat.mod_eq_of_lt hRBitLt
  have hRB6 : carry r (L - 6) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hR6, Nat.zero_add, hRBitDiv] using
      (folded_carry_transition r L 6 h6L hr.2.2.2.1).2
  have hG5 : nextColumns r L 5 = 6 := by
    simpa only [hRB6, Nat.add_zero] using hG5Eq
  have hG6 : nextColumns r L 6 = 1 + carry r (L - 7) := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hR6, hRL6,
      Nat.zero_add, Nat.reduceMod, hRBitMod] using
      folded_emission_no_overflow r L 6 h6L hr.2.2.2.1 hRFlat
  have hG6Bound : nextColumns r L 6 ≤ 2 := by
    rw [hG6]
    exact Nat.add_le_add_left hRBit 1
  exact ⟨hHistory, hAncestor, hSaved, hG5, hG6Bound⟩

private theorem six_terminal_reverse_one
    (g e b d a t x y : Nat)
    (h : TenEightSixthCases g e b d a t x y) (hg : g = 6) :
    x = 1 := by
  rcases h with h1 | h6 | h7 | h8 | h9 | h10 | h15
  · have hG := h1.1
    omega
  · exact h6.2.2.2.2.2.1
  · have hG := h7.1
    omega
  · have hG := h8.1
    omega
  · have hG := h9.1
    omega
  · have hG := h10.1
    omega
  · have hG := h15.1
    omega

theorem physical_ten_eight_six_terminal_impossible
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hResult : TenEightTerminalResult g N)
    (hG5 : g 5 = 6) (hG6 : g 6 ≤ 2) : False := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let d := nextColumns b (N + 1)
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hCases : TenEightSixthCases (g 5) (e 5) (b 5) (d 5)
      (carry g (N - 5)) (carry g (N - 6))
      (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6)) :=
    hResult.2.2.2.2.2
  have hEB6 : carry e ((N + 1) - 6) = 1 :=
    six_terminal_reverse_one _ _ _ _ _ _ _ _ hCases hG5
  obtain ⟨_hOrd, _hE4, _hB4, _hD4, _hGB4, hGL5,
    _hEL5, _hBL5, _hEB5, _hBB5⟩ := hResult.1
  have h6N : 6 < N := Nat.lt_of_lt_of_le (by decide : 6 < 7) hN
  have h5N : 5 < N := Nat.lt_trans (by decide : 5 < 6) h6N
  have h6E : 6 < N + 1 := Nat.lt_of_lt_of_le h6N (Nat.le_succ N)
  have hGL6 : carry g 6 = 0 := by
    simpa only [Nat.reduceAdd, hG5, hGL5, Nat.add_zero, Nat.reduceDiv] using
      (folded_carry_transition g N 5 h5N hg.2.2.2.1).1
  have hGB7 := carry_bounded g N hg.2.2.1 (N - 7) (Nat.sub_le N 7)
  have hSum : g 6 + carry g (N - 7) < 10 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add hG6 hGB7) (by decide : 2 + 1 < 10)
  have hQuot : (g 6 + carry g (N - 7)) / 10 = 0 := Nat.div_eq_of_lt hSum
  have hGB6 : carry g (N - 6) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQuot] using
      (folded_carry_transition g N 6 h6N hg.2.2.2.1).2
  have hDelay6 : extended g N (N - 6) = 6 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG5, hGB6, Nat.add_zero, Nat.reduceMod] using
      folded_delay_update g N 5 h5N hg.2.2.2.1
  have hGMod : g 6 % 10 = g 6 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hG6 (by decide : 2 < 10))
  have hE6 : e 6 = g 6 + 6 := by
    simpa only [hGL6, Nat.add_zero, hDelay6, hGMod] using
      folded_emission_overflow g N 6 h6N hcG
  have hE6Bound : e 6 ≤ 8 := by
    rw [hE6]
    exact Nat.add_le_add_right hG6 6
  have hEBit := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 7) (Nat.sub_le (N + 1) 7)
  have hESum : e 6 + carry e ((N + 1) - 7) < 10 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add hE6Bound hEBit) (by decide : 8 + 1 < 10)
  have hEQuot : (e 6 + carry e ((N + 1) - 7)) / 10 = 0 :=
    Nat.div_eq_of_lt hESum
  have hReverse : 1 = (e 6 + carry e ((N + 1) - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEB6] using
      (folded_carry_transition e (N + 1) 6 h6E he.2.2.2.1).2
  exact Nat.noConfusion (hReverse.trans hEQuot)

#print axioms physical_ten_ancestor_seven_upper
#print axioms physical_ten_eight_six_seven_collapse
#print axioms physical_ten_eight_six_terminal_impossible
end P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical
