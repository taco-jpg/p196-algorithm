import P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthPhysical

/-! SOURCE_ONLY_UNCOMPILED.
Continue only the SAME S7=14/S8=18 arm, retaining the entire prior result.
The H=9 boundary is excluded before the active B9 equation is used. -/
namespace P196.Direct196Nongrowth.Earlier000NineSevenEighteenNinthPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorPhysical
open P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def SevenEighteenNinthPorts
    (b s q : Nat → Nat) (H : Nat) : Prop :=
  10 ≤ H ∧ 10 ≤ b 9 ∧ s 9 + 10 = b 9 ∧ carry b 10 = 1 ∧ q 9 ≠ 9

theorem physical_seven_eighteen_ninth_ports
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hJH : J = H + 1) (hHistory : AncestorHistory s q u J K L)
    (hcB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hPorts : NineSevenTwelveSuccessorPorts b s q u H J K L) :
    (NineSevenTwelveSuccessorPorts b s q u H J K L ∧
      (s 7 = 14 → SevenFourteenEighthPorts b s q u H J K)) ∧
    (s 7 = 14 → s 8 = 18 → SevenEighteenNinthPorts b s q H) := by
  have hOld := physical_seven_fourteen_eighth_ports b s q u H J K L
    hb hs hq hu hJH hHistory hcB hBS hPorts
  refine ⟨hOld, ?_⟩
  intro hS14 hS18
  have hNew := hOld.2 hS14
  have hH9 : 9 ≤ H := hPorts.1
  have hMax := hNew.2.2.2.2.2 hS18
  have hBL9 : carry b 9 = 0 := hMax.2.2.1
  have hHNeNine : H ≠ 9 := by
    intro hEq
    have hGrowNine : carry b 9 = 1 := by
      simpa only [hEq] using hcB
    exact Nat.zero_ne_one (hBL9.symm.trans hGrowNine)
  have hH10 : 10 ≤ H := by omega
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hQU, hSQ, _hWidth, _hTwo, hQ, hS⟩ :=
    hHistory
  have hJ11 : 11 ≤ J := by
    rw [hJH]
    exact Nat.succ_le_succ hH10
  have hK11 : 11 ≤ K := by
    rw [hKJ]
    exact hJ11
  have hL12 : 12 ≤ L := by
    rw [hLK]
    exact Nat.succ_le_succ hK11
  have h9H : 9 < H := Nat.lt_of_lt_of_le (by decide : 9 < 10) hH10
  have h8H : 8 < H := Nat.lt_trans (by decide : 8 < 9) h9H
  have h9J : 9 < J := Nat.lt_of_lt_of_le (by decide : 9 < 11) hJ11
  have h8J : 8 < J := Nat.lt_trans (by decide : 8 < 9) h9J
  have h9K : 9 < K := Nat.lt_of_lt_of_le (by decide : 9 < 11) hK11
  have h8K : 8 < K := Nat.lt_trans (by decide : 8 < 9) h9K
  have h9L : 9 < L := Nat.lt_of_lt_of_le (by decide : 9 < 12) hL12
  have hRow : q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0 := by
    rcases hNew.2.1 with h13 | h18
    · have hThirteen : s 8 = 13 := h13.1
      omega
    · exact ⟨h18.2.1, h18.2.2.1, h18.2.2.2⟩
  have hQL9 : carry q 9 = 1 := hNew.2.2.1.trans hRow.2.1
  have hU9 : 9 ≤ u 9 := hNew.2.2.2.1
  have hQB9Bit := carry_bounded q K hq.2.2.1 (K - 9) (Nat.sub_le K 9)
  have hQDelay9 : extended q K (K - 9) =
      (17 + carry q (K - 9)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRow.1] using
      folded_delay_update q K 8 h8K hq.2.2.2.1
  have hQU9 : u 9 =
      (q 9 + 1) % 10 + (17 + carry q (K - 9)) % 10 := by
    simpa only [hQL9, hQDelay9] using
      (hQU 9 h9L).symm.trans (folded_emission_overflow q K 9 h9K hQ.1)
  have hQ9NotNine : q 9 ≠ 9 := by
    intro hNine
    have hDelay : (17 + carry q (K - 9)) % 10 = 7 + carry q (K - 9) := by
      omega
    have hU9Eq : u 9 = 7 + carry q (K - 9) := by
      simpa only [hNine, Nat.reduceAdd, Nat.reduceMod, hDelay, Nat.zero_add] using hQU9
    have hSmall : u 9 ≤ 8 := by omega
    exact Nat.not_succ_le_self 8 (Nat.le_trans hU9 hSmall)
  have hBDelay9 : extended b H (H - 9) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hMax.2.1,
      hMax.2.2.2.2, Nat.reduceMod] using
      folded_delay_update b H 8 h8H hb.2.2.2.1
  have hS9 : s 9 = b 9 % 10 := by
    simpa only [hBL9, Nat.add_zero, hBDelay9] using
      (hBS 9 h9J).symm.trans (folded_emission_overflow b H 9 h9H hcB)
  have hBBack9 : 1 = (b 9 + carry b (H - 10)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hMax.2.2.2.2] using
      (folded_carry_transition b H 9 h9H hb.2.2.2.1).2
  have hBB10Bit := carry_bounded b H hb.2.2.1 (H - 10) (Nat.sub_le H 10)
  have hB9Lower : 9 ≤ b 9 := by omega
  have hSL8Bit := carry_bounded s J hs.2.2.1 8 (Nat.le_of_lt h8J)
  have hSL9Div : (18 + carry s 8) / 10 = 1 := by omega
  have hSL9 : carry s 9 = 1 := by
    simpa only [Nat.reduceAdd, hS18, hSL9Div] using
      (folded_carry_transition s J 8 h8J hs.2.2.2.1).1
  have hSBack9 : 0 = (s 9 + carry s (J - 10)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRow.2.2] using
      (folded_carry_transition s J 9 h9J hs.2.2.2.1).2
  have hSQ9 : q 9 =
      (s 9 + 1) % 10 + (s 9 + carry s (J - 10)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSL9] using
      (hSQ 9 h9K).symm.trans
        (folded_emission_no_overflow s J 9 h9J hs.2.2.2.1 hS.1)
  have hB9NotNine : b 9 ≠ 9 := by
    intro hNine
    have hSNine : s 9 = 9 := by
      simpa only [hNine, Nat.reduceMod] using hS9
    have hSB10Zero : carry s (J - 10) = 0 := by omega
    have hQNine : q 9 = 9 := by
      simpa only [hSNine, hSB10Zero, Nat.add_zero,
        Nat.reduceAdd, Nat.reduceMod] using hSQ9
    exact hQ9NotNine hQNine
  have hB9Ten : 10 ≤ b 9 := by omega
  have hB9Bound := hb.2.2.1 9 h9H
  have hBDiv : b 9 / 10 = 1 := by omega
  have hSRelation : s 9 + 10 = b 9 := by
    have hMod := Nat.mod_add_div (b 9) 10
    omega
  have hBL10 : carry b 10 = 1 := by
    change (b 9 + carry b 9) / 10 = 1
    rw [hBL9, Nat.add_zero]
    exact hBDiv
  exact ⟨hH10, hB9Ten, hSRelation, hBL10, hQ9NotNine⟩

#print axioms physical_seven_eighteen_ninth_ports
end P196.Direct196Nongrowth.Earlier000NineSevenEighteenNinthPhysical
