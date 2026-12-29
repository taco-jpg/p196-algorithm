import P196.Direct196Nongrowth.M2247LowNParents
import P196.Direct196Nongrowth.N1123FifthUpperBound

/-!
SOURCE_ONLY_UNCOMPILED. SAME supplied canonical rows retain the entire accepted
MLow full12 result as the first grouped conjunct. Explicit age t>=2 supplies the
actual preceding row of N at t-1. The upper bound11 removes only the three
nongrowing tails13/14; the tail9 ports and every growing alternative remain.
No inverse/rank/classifier/native or accepted proof is replayed by construction.
-/
namespace P196.Direct196Nongrowth.M2247LowLateNongrowingNine
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

theorem m_2247_low_late_nongrowing_nine
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (r m : Nat → Nat) (N K : Nat)
    (hr : Canonical (orbit n (t - 1)) r N)
    (hm : Canonical (orbit n t) m K) (hK : 5 ≤ K)
    (hWord : columnSum m K 0 = 2 ∧ columnSum m K 1 = 2 ∧
      columnSum m K 2 = 4 ∧ columnSum m K 3 = 7 ∧
      (columnSum m K 4 = 7 ∨ columnSum m K 4 = 8 ∨ columnSum m K 4 = 9)) :
    (
    6 ≤ K ∧ 5 ≤ N ∧ nextWidth (columnSum r N) N = K ∧
      (∀ a, a < K → nextColumns (columnSum r N) N a = columnSum m K a) ∧
      ((carry (columnSum r N) N = 0 ∧ N = K ∧
        (columnSum r N) 0 = 1 ∧ (columnSum r N) 1 = 1 ∧ (columnSum r N) 2 = 2 ∧ (columnSum r N) 3 = 3 ∧
      carry (columnSum r N) 1 = 0 ∧ carry (columnSum r N) 2 = 0 ∧ carry (columnSum r N) 3 = 0 ∧ carry (columnSum r N) 4 = 0 ∧
      backCarry (columnSum r N) N 1 = 0 ∧ backCarry (columnSum r N) N 2 = 0 ∧ backCarry (columnSum r N) N 3 = 0 ∧
      backCarry (columnSum r N) N 4 = 1 ∧
      ((columnSum m K 4 = 7 ∧ (columnSum r N) 4 = 13 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 5 = 1) ∨
       (columnSum m K 4 = 8 ∧ (columnSum r N) 4 = 14 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 5 = 0) ∨
       (columnSum m K 4 = 9 ∧ (columnSum r N) 4 = 9 ∧ carry (columnSum r N) 5 = 0 ∧ backCarry (columnSum r N) N 5 = 1) ∨
       (columnSum m K 4 = 9 ∧ (columnSum r N) 4 = 14 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 5 = 1))) ∨
       (carry (columnSum r N) N = 1 ∧ N + 1 = K ∧
        (columnSum r N) 0 = 11 ∧ carry (columnSum r N) 1 = 1 ∧
      (((columnSum r N) 1 = 0 ∧ (columnSum r N) 2 = 4 ∧ carry (columnSum r N) 2 = 0 ∧ carry (columnSum r N) 3 = 0 ∧
        backCarry (columnSum r N) N 1 = 0 ∧ backCarry (columnSum r N) N 2 = 0) ∨
       ((columnSum r N) 1 = 0 ∧ (columnSum r N) 2 = 13 ∧ carry (columnSum r N) 2 = 0 ∧ carry (columnSum r N) 3 = 1 ∧
        backCarry (columnSum r N) N 1 = 0 ∧ backCarry (columnSum r N) N 2 = 1) ∨
       ((columnSum r N) 1 = 9 ∧ (columnSum r N) 2 = 13 ∧ carry (columnSum r N) 2 = 1 ∧ carry (columnSum r N) 3 = 1 ∧
        backCarry (columnSum r N) N 1 = 1 ∧ backCarry (columnSum r N) N 2 = 1)) ∧
      (((columnSum r N) 3 = 3 ∧ carry (columnSum r N) 4 = 0 ∧ backCarry (columnSum r N) N 3 = 0) ∨
       ((columnSum r N) 3 = 12 ∧ carry (columnSum r N) 4 = 1 ∧ backCarry (columnSum r N) N 3 = 1)) ∧
      (((columnSum r N) 4 = columnSum m K 4 - 3 ∧ carry (columnSum r N) 5 = 0 ∧ backCarry (columnSum r N) N 4 = 0) ∨
       ((columnSum r N) 4 = columnSum m K 4 + 6 ∧ carry (columnSum r N) 5 = 1 ∧ backCarry (columnSum r N) N 4 = 1)) ∧
      backCarry (columnSum r N) N 5 ≤ 1))
    ) ∧
    (carry (columnSum r N) N = 0 →
      columnSum m K 4 = 9 ∧ columnSum r N 4 = 9 ∧
      carry (columnSum r N) 5 = 0 ∧ backCarry (columnSum r N) N 5 = 1 ∧
      ∃ p P, Canonical (orbit n (t - 2)) p P ∧
        5 ≤ P ∧ carry (columnSum p P) P = 1 ∧ P + 1 = N ∧
        nextWidth (columnSum p P) P = N ∧
        (∀ i, i < N → nextColumns (columnSum p P) P i = columnSum r N i) ∧
        columnSum r N 4 ≤ 11) := by
  have ht1 : 1 ≤ t := by omega
  have hOld := P196.Direct196Nongrowth.M2247LowNParents.m_2247_low_n_parents
    n t hn ht1 r m N K hr hm hK hWord
  refine ⟨hOld,?_⟩
  intro hZero
  have hK6 : 6 ≤ K := hOld.1
  rcases hOld.2.2.2.2 with hNG | hG
  · rcases hNG with
      ⟨_hZeroOld,hNK,h0,h1,h2,h3,_hLow1,_hLow2,_hLow3,_hLow4,
        _hBack1,_hBack2,_hBack3,_hBack4,hTails⟩
    have hN6 : 6 ≤ N := by omega
    obtain ⟨p,P,hp⟩ := DecimalDigits.canonical_exists (orbit n (t - 2))
      (DecimalDigits.orbit_positive n hn (t - 2))
    have hTime : (t - 1) - 1 = t - 2 := by omega
    have hpAt : Canonical (orbit n ((t - 1) - 1)) p P := by
      rw [hTime]
      exact hp
    have hBound := P196.Direct196Nongrowth.N1123FifthUpperBound.canonical_one_one_two_three_fifth_le_eleven
      n (t - 1) hn (by omega) p r P N hpAt hr hN6 ⟨h0,h1,h2,h3⟩
    obtain ⟨hP5,hPGrow,hPN,hWidth,hMap,hFifth⟩ := hBound
    have hNine : columnSum m K 4 = 9 ∧ columnSum r N 4 = 9 ∧
        carry (columnSum r N) 5 = 0 ∧ backCarry (columnSum r N) N 5 = 1 := by
      rcases hTails with ⟨hM,hN,hLow,hBack⟩ | ⟨hM,hN,hLow,hBack⟩ |
        ⟨hM,hN,hLow,hBack⟩ | ⟨hM,hN,hLow,hBack⟩
      · omega
      · omega
      · exact ⟨hM,hN,hLow,hBack⟩
      · omega
    exact ⟨hNine.1,hNine.2.1,hNine.2.2.1,hNine.2.2.2,
      p,P,hp,hP5,hPGrow,hPN,hWidth,hMap,hFifth⟩
  · have hGrow : carry (columnSum r N) N = 1 := hG.1
    omega

#print axioms m_2247_low_late_nongrowing_nine
end P196.Direct196Nongrowth.M2247LowLateNongrowingNine
