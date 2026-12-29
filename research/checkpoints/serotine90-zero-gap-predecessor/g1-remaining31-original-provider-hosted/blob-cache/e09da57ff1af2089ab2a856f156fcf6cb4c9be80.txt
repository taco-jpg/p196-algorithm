import P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderScalar
import P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
import P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical

/-! SOURCE_ONLY_UNCOMPILED.
The original growing B->S edge with S4=S5=12 forces S6>=8.
The original S->Q flat and Q->U growing edges then contradict
Q5=5,ordinaryQ6=0,reverseS6=0,reverseU6=0.
All rows, widths, maps and reflected ports are supplied together. -/
namespace P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderPhysical

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderScalar
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem older_active_indices (H J : Nat)
    (hH : 7 ≤ H) (hJH : J = H + 1) :
    4 < H ∧ 5 < H ∧ 6 < H ∧ 4 < J ∧ 5 < J ∧ 6 < J := by omega

private theorem chain_active_indices (H J K L : Nat)
    (hH : 7 ≤ H) (hJH : J = H + 1) (hKJ : K = J) (hLK : L = K + 1) :
    5 < J ∧ 6 < J ∧ 5 < K ∧ 6 < K ∧ 6 < L := by omega

private theorem twelve_quotient (c : Nat) (hc : c ≤ 1) :
    (12 + c) / 10 = 1 := by omega

private theorem five_bit_mod (c : Nat) (hc : c ≤ 1) :
    (5 + c) % 10 = 5 + c :=
  Nat.mod_eq_of_lt (by omega)

private theorem zero_quotient_upper (a c : Nat)
    (h : 0 = (a + c) / 10) : a ≤ 9 := by omega

theorem physical_twelve_older_sixth_lower
    (b s : Nat → Nat) (H J : Nat) (hb : Admissible H b)
    (hH : 7 ≤ H) (hJH : J = H + 1)
    (hGrow : carry b H = 1)
    (hMapB : ∀ i, i < J → nextColumns b H i = s i)
    (hPorts : TenElevenGrowingPorts b H)
    (hS4 : s 4 = 12) (hS5 : s 5 = 12) :
    TenElevenGrowingPorts b H ∧
    ((b 5 = 9 ∧ carry b (H - 4) = 0 ∧ carry b (H - 6) = 0) ∨ b 5 = 18) ∧
    8 ≤ s 6 := by
  have hSaved := hPorts
  obtain ⟨h4H, h5H, h6H, h4J, h5J, h6J⟩ := older_active_indices H J hH hJH
  obtain ⟨_hS3, _hSRange, _hB3, _hBL4, _hMonotone, _hZero,
    hB4, hBL5, _hBack3, _hBack4, _hEighteen, _hLower, _hUpper⟩ := hPorts
  have hMapB4 : nextColumns b H 4 = s 4 := hMapB 4 h4J
  have hMapB5 : nextColumns b H 5 = s 5 := hMapB 5 h5J
  have hMapB6 : nextColumns b H 6 = s 6 := hMapB 6 h6J
  have hB4Named : b 4 = 3 + 9 * carry b (H - 4) := by
    simpa only [hMapB4, hS4, Nat.reduceSub] using hB4
  have hBBack5 : carry b (H - 5) = (b 5 + carry b (H - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 5 h5H hb.2.2.2.1).2
  have hDelay5 : extended b H (H - 5) = (b 4 + carry b (H - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 4 h4H hb.2.2.2.1
  have hOutput : 12 = (b 5 + carry b (H - 4)) % 10 +
      (3 + 9 * carry b (H - 4) + (b 5 + carry b (H - 6)) / 10) % 10 := by
    simpa only [hS5, hBL5, hDelay5, hB4Named, hBBack5] using
      hMapB5.symm.trans (folded_emission_overflow b H 5 h5H hGrow)
  have hDelay6 : extended b H (H - 6) = (b 5 + carry b (H - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 5 h5H hb.2.2.2.1
  have hEmitS6 : s 6 = (b 6 + carry b 6) % 10 +
      (b 5 + carry b (H - 6)) % 10 := by
    simpa only [hDelay6] using
      hMapB6.symm.trans (folded_emission_overflow b H 6 h6H hGrow)
  have hDelayLower : (b 5 + carry b (H - 6)) % 10 ≤ s 6 := by
    rw [hEmitS6]
    exact Nat.le_add_left _ _
  have hOlder := twelve_from_three_or_twelve
    (carry b (H - 4)) (b 5) (carry b (H - 6)) (s 6)
    (carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4))
    (hb.2.2.1 5 h5H)
    (carry_bounded b H hb.2.2.1 (H - 6) (Nat.sub_le H 6))
    hOutput hDelayLower
  exact ⟨hSaved, hOlder⟩

theorem physical_twelve_older_impossible
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 7 ≤ H) (hJH : J = H + 1)
    (hGrow : carry b H = 1)
    (hMapB : ∀ i, i < J → nextColumns b H i = s i)
    (hHistory : AncestorHistory s q u J K L)
    (hPorts : TenElevenGrowingPorts b H)
    (hS4 : s 4 = 12) (hS5 : s 5 = 12)
    (hSB6 : carry s (J - 6) = 0)
    (hQ5 : q 5 = 5) (hQL6 : carry q 6 = 0)
    (hUB6 : carry u (L - 6) = 0) : False := by
  have hOlder := physical_twelve_older_sixth_lower
    b s H J hb hH hJH hGrow hMapB hPorts hS4 hS5
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hSQWidth, _hSQWhole, hQ, hS⟩ := hHistory
  have hQGrow : carry q K = 1 := hQ.1
  have hSFlat : carry s J = 0 := hS.1
  obtain ⟨h5J, h6J, h5K, h6K, h6L⟩ :=
    chain_active_indices H J K L hH hJH hKJ hLK
  have hSL5Bound := carry_bounded s J hs.2.2.1 5 (Nat.le_of_lt h5J)
  have hSL6 : carry s 6 = 1 := by
    change (s 5 + carry s 5) / 10 = 1
    rw [hS5]
    exact twelve_quotient _ hSL5Bound
  have hSBack6 : 0 = (s 6 + carry s (J - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSB6] using
      (folded_carry_transition s J 6 h6J hs.2.2.2.1).2
  have hMapS6 : nextColumns s J 6 = q 6 := hMapS 6 h6K
  have hSQ : q 6 = (s 6 + 1) % 10 + (s 6 + carry s (J - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSL6] using
      hMapS6.symm.trans (folded_emission_no_overflow s J 6 h6J hs.2.2.2.1 hSFlat)
  have hQB6Bound := carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6)
  have hDelayQ6Base : extended q K (K - 6) = (5 + carry q (K - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ5] using
      folded_delay_update q K 5 h5K hq.2.2.2.1
  have hDelayQ6 : extended q K (K - 6) = 5 + carry q (K - 6) :=
    hDelayQ6Base.trans (five_bit_mod _ hQB6Bound)
  have hMapQ6 : nextColumns q K 6 = u 6 := hMapQ 6 h6L
  have hQU : u 6 = q 6 % 10 + 5 + carry q (K - 6) := by
    simpa only [hQL6, Nat.add_zero, hDelayQ6, Nat.add_assoc] using
      hMapQ6.symm.trans (folded_emission_overflow q K 6 h6K hQGrow)
  have hUBack6 : 0 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB6] using
      (folded_carry_transition u L 6 h6L hu.2.2.2.1).2
  have hU6Upper : u 6 ≤ 9 := zero_quotient_upper _ _ hUBack6
  exact twelve_source_sixth_impossible
    (s 6) (q 6) (u 6) (carry s (J - 7)) (carry q (K - 6))
    hOlder.2.2 hU6Upper
    (carry_bounded s J hs.2.2.1 (J - 7) (Nat.sub_le J 7))
    hSBack6 hSQ hQU

#print axioms physical_twelve_older_sixth_lower
#print axioms physical_twelve_older_impossible
end P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderPhysical
