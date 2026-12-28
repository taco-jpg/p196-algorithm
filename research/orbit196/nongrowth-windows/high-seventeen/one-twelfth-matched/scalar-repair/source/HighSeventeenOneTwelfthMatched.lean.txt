import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Exact SAME older F11one/F12 correlation. Both previous M phases and all actual reflected carries remain explicit. No global orbit exclusion is asserted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)


private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he


private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he


private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

/- Proof-only scalar decomposition. ScalarColumn is exactly the nine fields
   returned by column_constraints; it introduces no new premise. -/
private def ScalarColumn (x l ln h hn : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ ln ≤ 1 ∧ h ≤ 1 ∧ hn ≤ 1 ∧
  10 * ln ≤ x + l ∧ x + l ≤ 10 * ln + 9 ∧
  10 * h ≤ x + hn ∧ x + hn ≤ 10 * h + 9

private theorem interior_indices (N i : Nat) (hi : 0 < i) (hRoom : i < N) :
    i - 1 + 1 = i ∧ i - 1 < N ∧ i < N + 1 := by
  omega

private theorem previous_eight_form (p lp l hp h : Nat)
    (hc : ScalarColumn p lp l hp h) (hP : p = 8 ∨ p = 17) :
    p + l = 8 + 10 * hp := by
  rcases hc with ⟨hx, hlp, hl, hhp, hh, hlo, hhi, hbLo, hbHi⟩
  rcases hP with h8 | h17 <;> omega

private theorem previous_four_form (p lp l hp h : Nat)
    (hc : ScalarColumn p lp l hp h) (hP : p = 4 ∨ p = 13) :
    p + l = 4 + 10 * hp := by
  rcases hc with ⟨hx, hlp, hl, hhp, hh, hlo, hhi, hbLo, hbHi⟩
  rcases hP with h4 | h13 <;> omega

private theorem ng00_implications (x ln hn y : Nat)
    (hc : ScalarColumn x 0 ln 0 hn)
    (he : y + 10 * (ln + 0) = 2 * x + 0 + hn) :
    ln = 0 ∧
    (y = 3 → x = 1 ∧ hn = 1) ∧
    (y = 4 → x = 2 ∧ hn = 0) ∧
    (y = 12 → x = 6 ∧ hn = 0) ∧
    (y = 13 → x = 6 ∧ hn = 1) := by
  rcases hc with ⟨hx, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  have hNext : ln = 0 := by omega
  have hBits : hn = 0 ∨ hn = 1 := by omega
  refine ⟨hNext, ?_, ?_, ?_, ?_⟩
  all_goals
    intro hy
    rcases hBits with h0 | h1 <;> omega

private theorem ng11_implications (x ln hn y : Nat)
    (hc : ScalarColumn x 1 ln 1 hn)
    (he : y + 10 * (ln + 1) = 2 * x + 1 + hn) :
    ln = 1 ∧
    (y = 1 → x = 10 ∧ hn = 0) ∧
    (y = 2 → x = 10 ∧ hn = 1) ∧
    (y = 6 → x = 12 ∧ hn = 1) ∧
    (y = 9 → x = 14 ∧ hn = 0) := by
  rcases hc with ⟨hx, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  have hNext : ln = 1 := by omega
  have hBits : hn = 0 ∨ hn = 1 := by omega
  refine ⟨hNext, ?_, ?_, ?_, ?_⟩
  all_goals
    intro hy
    rcases hBits with h0 | h1 <;> omega

private theorem ng10_implications (x ln hn y : Nat)
    (hc : ScalarColumn x 1 ln 0 hn)
    (he : y + 10 * (ln + 0) = 2 * x + 1 + hn) :
    (y = 10 → ln = 0 ∧ x = 4 ∧ hn = 1) ∧
    (y = 12 → ln = 0 ∧ x = 5 ∧ hn = 1) := by
  rcases hc with ⟨hx, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  have hLBits : ln = 0 ∨ ln = 1 := by omega
  have hHBits : hn = 0 ∨ hn = 1 := by omega
  constructor <;> intro hy
  all_goals
    rcases hLBits with hL0 | hL1 <;>
      rcases hHBits with hH0 | hH1 <;> omega

private theorem ng01_implications (x ln hn y : Nat)
    (hc : ScalarColumn x 0 ln 1 hn)
    (he : y + 10 * (ln + 1) = 2 * x + 0 + hn) :
    (y = 4 → ln = 1 ∧ x = 12 ∧ hn = 0) ∧
    (y = 5 → ln = 1 ∧ x = 12 ∧ hn = 1) := by
  rcases hc with ⟨hx, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  have hLBits : ln = 0 ∨ ln = 1 := by omega
  have hHBits : hn = 0 ∨ hn = 1 := by omega
  constructor <;> intro hy
  all_goals
    rcases hLBits with hL0 | hL1 <;>
      rcases hHBits with hH0 | hH1 <;> omega

private theorem matched_ng_chain
    (K J C B F kL kH jL jH cL cH bL bH : Nat)
    (hK : ScalarColumn K 0 kL 1 kH)
    (hJ : ScalarColumn J 1 jL 0 jH)
    (hC : ScalarColumn C 1 cL 1 cH)
    (hB : ScalarColumn B 0 bL 0 bH)
    (hKMap : J + 10 * (kL + 1) = 2 * K + 0 + kH)
    (hJMap : C + 10 * (jL + 0) = 2 * J + 1 + jH)
    (hCMap : B + 10 * (cL + 1) = 2 * C + 1 + cH)
    (hBMap : F + 10 * (bL + 0) = 2 * B + 0 + bH)
    (hF : F = 3 ∨ F = 4 ∨ F = 12 ∨ F = 13) :
    K = 12 ∧ kL = 1 ∧ jL = 0 ∧ cL = 1 ∧ bL = 0 ∧ jH = 1 ∧
    ((F = 3 ∧ J = 4 ∧ C = 10 ∧ B = 1 ∧ kH = 0 ∧ cH = 0 ∧ bH = 1) ∨
     (F = 4 ∧ J = 4 ∧ C = 10 ∧ B = 2 ∧ kH = 0 ∧ cH = 1 ∧ bH = 0) ∨
     (F = 12 ∧ J = 5 ∧ C = 12 ∧ B = 6 ∧ kH = 1 ∧ cH = 1 ∧ bH = 0) ∨
     (F = 13 ∧ J = 5 ∧ C = 12 ∧ B = 6 ∧ kH = 1 ∧ cH = 1 ∧ bH = 1)) := by
  obtain ⟨hbL, hb3, hb4, hb12, hb13⟩ := ng00_implications B bL bH F hB hBMap
  obtain ⟨hcL, hc1, hc2, hc6, _⟩ := ng11_implications C cL cH B hC hCMap
  obtain ⟨hj10, hj12⟩ := ng10_implications J jL jH C hJ hJMap
  obtain ⟨hk4, hk5⟩ := ng01_implications K kL kH J hK hKMap
  rcases hF with hf3 | hf4 | hf12 | hf13
  · obtain ⟨hb, hbH⟩ := hb3 hf3
    obtain ⟨hc, hcH⟩ := hc1 hb
    obtain ⟨hjL, hj, hjH⟩ := hj10 hc
    obtain ⟨hkL, hk, hkH⟩ := hk4 hj
    exact ⟨hk, hkL, hjL, hcL, hbL, hjH,
      Or.inl ⟨hf3, hj, hc, hb, hkH, hcH, hbH⟩⟩
  · obtain ⟨hb, hbH⟩ := hb4 hf4
    obtain ⟨hc, hcH⟩ := hc2 hb
    obtain ⟨hjL, hj, hjH⟩ := hj10 hc
    obtain ⟨hkL, hk, hkH⟩ := hk4 hj
    exact ⟨hk, hkL, hjL, hcL, hbL, hjH,
      Or.inr (Or.inl ⟨hf4, hj, hc, hb, hkH, hcH, hbH⟩)⟩
  · obtain ⟨hb, hbH⟩ := hb12 hf12
    obtain ⟨hc, hcH⟩ := hc6 hb
    obtain ⟨hjL, hj, hjH⟩ := hj12 hc
    obtain ⟨hkL, hk, hkH⟩ := hk5 hj
    exact ⟨hk, hkL, hjL, hcL, hbL, hjH,
      Or.inr (Or.inr (Or.inl ⟨hf12, hj, hc, hb, hkH, hcH, hbH⟩))⟩
  · obtain ⟨hb, hbH⟩ := hb13 hf13
    obtain ⟨hc, hcH⟩ := hc6 hb
    obtain ⟨hjL, hj, hjH⟩ := hj12 hc
    obtain ⟨hkL, hk, hkH⟩ := hk5 hj
    exact ⟨hk, hkL, hjL, hcL, hbL, hjH,
      Or.inr (Or.inr (Or.inr ⟨hf13, hj, hc, hb, hkH, hcH, hbH⟩))⟩

private theorem matched_growing_cell (x p lp l ln hp h hn : Nat)
    (hc : ScalarColumn x l ln h hn)
    (hPrev : ScalarColumn p lp l hp h) (hP : p = 8 ∨ p = 17)
    (he : 12 + 10 * (ln + hp) = x + p + l + h) :
    (x = 4 ∨ x = 13) ∧ x = 4 + 9 * h ∧ ln = h := by
  have hPrevious := previous_eight_form p lp l hp h hPrev hP
  rcases hc with ⟨hx, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  have hReduced : x + h = 4 + 10 * ln := by omega
  have hLBits : ln = 0 ∨ ln = 1 := by omega
  have hHBits : h = 0 ∨ h = 1 := by omega
  rcases hLBits with hL0 | hL1 <;>
    rcases hHBits with hH0 | hH1 <;> omega

private theorem growing_four_upper (x p lp l ln hp h hn K : Nat)
    (hc : ScalarColumn x l ln h hn)
    (hPrev : ScalarColumn p lp l hp h) (hP : p = 4 ∨ p = 13)
    (he : K + 10 * (ln + hp) = x + p + l + h) : K ≤ 14 := by
  have hPrevious := previous_four_form p lp l hp h hPrev hP
  rcases hc with ⟨hx, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  omega

private theorem ng11_upper_fourteen (x ln hn y : Nat)
    (hc : ScalarColumn x 1 ln 1 hn)
    (he : y + 10 * (ln + 1) = 2 * x + 1 + hn)
    (hx : x ≤ 14) : ln = 1 ∧ y ≤ 10 := by
  rcases hc with ⟨hx18, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  omega

private theorem reflected_one_source_lower (x l ln hn : Nat)
    (hc : ScalarColumn x l ln 1 hn) : 9 ≤ x := by
  rcases hc with ⟨hx, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  omega

private theorem ng01_low_input (x ln hn y : Nat)
    (hc : ScalarColumn x 0 ln 1 hn)
    (he : y + 10 * (ln + 1) = 2 * x + 0 + hn)
    (hx : x ≤ 10) (hy : 9 ≤ y) : x = 9 ∧ ln = 0 ∧ hn = 1 ∧ y = 9 := by
  rcases hc with ⟨hx18, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  have hCases : x = 9 ∨ x = 10 := by omega
  rcases hCases with h9 | h10 <;> omega

private theorem ng11_nine_input (x ln hn y : Nat)
    (hc : ScalarColumn x 1 ln 1 hn)
    (he : y + 10 * (ln + 1) = 2 * x + 1 + hn)
    (hx : x = 9) : ln = 1 ∧ hn = 1 ∧ y = 0 := by
  rcases hc with ⟨hx18, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  omega

private theorem ng_zero_input (x ln h hn y : Nat)
    (hc : ScalarColumn x 0 ln h hn)
    (he : y + 10 * (ln + h) = 2 * x + 0 + hn)
    (hx : x = 0) : ln = 0 ∧ h = 0 ∧ (y = 0 ∨ y = 1) := by
  rcases hc with ⟨hx18, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  have hBits : hn = 0 ∨ hn = 1 := by omega
  rcases hBits with h0 | h1 <;> omega

private theorem high_ng_chain
    (K J C B F kL kH jL jH cL cH bL bInH bH : Nat)
    (hK : ScalarColumn K 1 kL 1 kH)
    (hJ : ScalarColumn J 0 jL 1 jH)
    (hC : ScalarColumn C 1 cL 1 cH)
    (hB : ScalarColumn B 0 bL bInH bH)
    (hKMap : J + 10 * (kL + 1) = 2 * K + 1 + kH)
    (hJMap : C + 10 * (jL + 1) = 2 * J + 0 + jH)
    (hCMap : B + 10 * (cL + 1) = 2 * C + 1 + cH)
    (hBMap : F + 10 * (bL + bInH) = 2 * B + 0 + bH)
    (hUpper : K ≤ 14) :
    K = 14 ∧ J = 9 ∧ C = 9 ∧ B = 0 ∧ (F = 0 ∨ F = 1) ∧ bInH = 0 ∧
    kL = 1 ∧ jL = 0 ∧ cL = 1 ∧ bL = 0 ∧ kH = 0 ∧ jH = 1 ∧ cH = 1 := by
  obtain ⟨hkL, hJUpper⟩ := ng11_upper_fourteen K kL kH J hK hKMap hUpper
  have hCLower := reflected_one_source_lower C 1 cL cH hC
  obtain ⟨hj, hjL, hjH, hc⟩ := ng01_low_input J jL jH C hJ hJMap hJUpper hCLower
  obtain ⟨hcL, hcH, hb⟩ := ng11_nine_input C cL cH B hC hCMap hc
  obtain ⟨hbL, hbInH, hf⟩ := ng_zero_input B bL bInH bH F hB hBMap hb
  have hKAtNine := (ng11_implications K kL kH J hK hKMap).2.2.2.2
  obtain ⟨hk, hkH⟩ := hKAtNine hj
  exact ⟨hk, hj, hc, hb, hf, hbInH, hkL, hjL, hcL, hbL, hkH, hjH, hcH⟩

private theorem growing_four_at_fourteen (x p lp l ln hp h hn : Nat)
    (hc : ScalarColumn x l ln h hn)
    (hPrev : ScalarColumn p lp l hp h) (hP : p = 4 ∨ p = 13)
    (he : 14 + 10 * (ln + hp) = x + p + l + h) :
    p = 4 ∧ x = 9 ∧ l = 0 ∧ h = 1 ∧ ln = 0 ∧ hn = 1 := by
  have hPrevious := previous_four_form p lp l hp h hPrev hP
  rcases hc with ⟨hx, hl, hln, hh, hhn, hlo, hhi, hbLo, hbHi⟩
  have hReduced : x + h = 10 + 10 * ln := by omega
  have hNext : ln = 0 := by omega
  have hCurrent : x = 9 ∧ l = 0 ∧ h = 1 ∧ hn = 1 := by omega
  rcases hPrev with ⟨hp18, hlp, hpl, hphp, hph, hpLo, hpHi, hpBLo, hpBHi⟩
  rcases hP with hp4 | hp13 <;> omega


theorem high_seventeen_one_twelfth_matched
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c) (hb : Admissible (N+1) b)
    (hi : 0<i) (hRoom : i<N)
    (hMG : carry m N=1) (hKNG : carry k (N+1)=0)
    (hJNG : carry j (N+1)=0) (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : nextColumns m N i=k i) (hKJ : nextColumns k (N+1) i=j i)
    (hJC : nextColumns j (N+1) i=c i) (hCB : nextColumns c (N+1) i=b i)
    (hBF : nextColumns b (N+1) i=f i)
    (hMPrev : m (i-1)=8 ∨ m (i-1)=17)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=0)
    (hF : f i=3 ∨ f i=4 ∨ f i=12 ∨ f i=13) :
    k i=12 ∧ (m i=4 ∨ m i=13) ∧
    m i=4+9*backCarry m N i ∧ carry m (i+1)=backCarry m N i ∧
    carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    backCarry j (N+1) (i+1)=1 ∧
    ((f i=3 ∧ j i=4 ∧ c i=10 ∧ b i=1 ∧
      backCarry k (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=0 ∧
      backCarry b (N+1) (i+1)=1) ∨
     (f i=4 ∧ j i=4 ∧ c i=10 ∧ b i=2 ∧
      backCarry k (N+1) (i+1)=0 ∧ backCarry c (N+1) (i+1)=1 ∧
      backCarry b (N+1) (i+1)=0) ∨
     (f i=12 ∧ j i=5 ∧ c i=12 ∧ b i=6 ∧
      backCarry k (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1 ∧
      backCarry b (N+1) (i+1)=0) ∨
     (f i=13 ∧ j i=5 ∧ c i=12 ∧ b i=6 ∧
      backCarry k (N+1) (i+1)=1 ∧ backCarry c (N+1) (i+1)=1 ∧
      backCarry b (N+1) (i+1)=1)) := by
  obtain ⟨hPred, hPrevRoom, hWideRoom⟩ := interior_indices N i hi hRoom
  have hM := column_constraints m N i hm hRoom
  have hMPrevious := column_constraints m N (i-1) hm hPrevRoom
  rw [hPred] at hMPrevious
  have hK := column_constraints k (N+1) i hk hWideRoom
  have hJ := column_constraints j (N+1) i hj hWideRoom
  have hC := column_constraints c (N+1) i hc hWideRoom
  have hB := column_constraints b (N+1) i hb hWideRoom
  have hMMap := growing_balance m N i hm hi hRoom hMG
  rw [hMK] at hMMap
  have hKMap := nongrowing_balance k (N+1) i hk hWideRoom hKNG
  rw [hKJ] at hKMap
  have hJMap := nongrowing_balance j (N+1) i hj hWideRoom hJNG
  rw [hJC] at hJMap
  have hCMap := nongrowing_balance c (N+1) i hc hWideRoom hCNG
  rw [hCB] at hCMap
  have hBMap := nongrowing_balance b (N+1) i hb hWideRoom hBNG
  rw [hBF] at hBMap
  rcases hLow with ⟨hKL, hJL, hCL, hBL⟩
  rcases hBack with ⟨hKH, hJH, hCH, hBH⟩
  obtain ⟨hKExact, hKLNext, hJLNext, hCLNext, hBLNext, hJHNext, hCases⟩ :=
    matched_ng_chain (k i) (j i) (c i) (b i) (f i)
      (carry k (i+1)) (backCarry k (N+1) (i+1))
      (carry j (i+1)) (backCarry j (N+1) (i+1))
      (carry c (i+1)) (backCarry c (N+1) (i+1))
      (carry b (i+1)) (backCarry b (N+1) (i+1))
      (by simpa only [ScalarColumn, hKL, hKH] using hK)
      (by simpa only [ScalarColumn, hJL, hJH] using hJ)
      (by simpa only [ScalarColumn, hCL, hCH] using hC)
      (by simpa only [ScalarColumn, hBL, hBH] using hB)
      (by simpa only [hKL, hKH] using hKMap)
      (by simpa only [hJL, hJH] using hJMap)
      (by simpa only [hCL, hCH] using hCMap)
      (by simpa only [hBL, hBH] using hBMap) hF
  rw [hKExact] at hMMap
  obtain ⟨hMExact, hMCorrelated, hMNext⟩ :=
    matched_growing_cell (m i) (m (i-1)) (carry m (i-1))
      (carry m i) (carry m (i+1)) (backCarry m N (i-1))
      (backCarry m N i) (backCarry m N (i+1)) hM hMPrevious hMPrev hMMap
  exact ⟨hKExact, hMExact, hMCorrelated, hMNext, hKLNext, hJLNext,
    hCLNext, hBLNext, hJHNext, hCases⟩


#print axioms high_seventeen_one_twelfth_matched
theorem high_seventeen_one_high_twelfth_tail
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c) (hb : Admissible (N+1) b)
    (hi : 0<i) (hRoom : i<N)
    (hMG : carry m N=1) (hKNG : carry k (N+1)=0)
    (hJNG : carry j (N+1)=0) (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : nextColumns m N i=k i) (hKJ : nextColumns k (N+1) i=j i)
    (hJC : nextColumns j (N+1) i=c i) (hCB : nextColumns c (N+1) i=b i)
    (hBF : nextColumns b (N+1) i=f i)
    (hMPrev : m (i-1)=4 ∨ m (i-1)=13)
    (hLow : carry k i=1 ∧ carry j i=0 ∧ carry c i=1 ∧ carry b i=0)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=1 ∧
      backCarry c (N+1) i=1) :
    m (i-1)=4 ∧ m i=9 ∧ k i=14 ∧ j i=9 ∧ c i=9 ∧ b i=0 ∧
    (f i=0 ∨ f i=1) ∧
    carry m i=0 ∧ backCarry m N i=1 ∧
    carry m (i+1)=0 ∧ backCarry m N (i+1)=1 ∧
    backCarry b (N+1) i=0 ∧
    carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=0 ∧
    backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=1 ∧
    backCarry c (N+1) (i+1)=1 := by
  obtain ⟨hPred, hPrevRoom, hWideRoom⟩ := interior_indices N i hi hRoom
  have hM := column_constraints m N i hm hRoom
  have hMPrevious := column_constraints m N (i-1) hm hPrevRoom
  rw [hPred] at hMPrevious
  have hK := column_constraints k (N+1) i hk hWideRoom
  have hJ := column_constraints j (N+1) i hj hWideRoom
  have hC := column_constraints c (N+1) i hc hWideRoom
  have hB := column_constraints b (N+1) i hb hWideRoom
  have hMMap := growing_balance m N i hm hi hRoom hMG
  rw [hMK] at hMMap
  have hKMap := nongrowing_balance k (N+1) i hk hWideRoom hKNG
  rw [hKJ] at hKMap
  have hJMap := nongrowing_balance j (N+1) i hj hWideRoom hJNG
  rw [hJC] at hJMap
  have hCMap := nongrowing_balance c (N+1) i hc hWideRoom hCNG
  rw [hCB] at hCMap
  have hBMap := nongrowing_balance b (N+1) i hb hWideRoom hBNG
  rw [hBF] at hBMap
  have hKUpper :=
    growing_four_upper (m i) (m (i-1)) (carry m (i-1))
      (carry m i) (carry m (i+1)) (backCarry m N (i-1))
      (backCarry m N i) (backCarry m N (i+1)) (k i)
      hM hMPrevious hMPrev hMMap
  rcases hLow with ⟨hKL, hJL, hCL, hBL⟩
  rcases hBack with ⟨hKH, hJH, hCH⟩
  obtain ⟨hKExact, hJExact, hCExact, hBExact, hF, hBH,
      hKLNext, hJLNext, hCLNext, hBLNext, hKHNext, hJHNext, hCHNext⟩ :=
    high_ng_chain (k i) (j i) (c i) (b i) (f i)
      (carry k (i+1)) (backCarry k (N+1) (i+1))
      (carry j (i+1)) (backCarry j (N+1) (i+1))
      (carry c (i+1)) (backCarry c (N+1) (i+1))
      (carry b (i+1)) (backCarry b (N+1) i) (backCarry b (N+1) (i+1))
      (by simpa only [ScalarColumn, hKL, hKH] using hK)
      (by simpa only [ScalarColumn, hJL, hJH] using hJ)
      (by simpa only [ScalarColumn, hCL, hCH] using hC)
      (by simpa only [ScalarColumn, hBL] using hB)
      (by simpa only [hKL, hKH] using hKMap)
      (by simpa only [hJL, hJH] using hJMap)
      (by simpa only [hCL, hCH] using hCMap)
      (by simpa only [hBL] using hBMap) hKUpper
  rw [hKExact] at hMMap
  obtain ⟨hPrevExact, hMExact, hML, hMH, hMLNext, hMHNext⟩ :=
    growing_four_at_fourteen (m i) (m (i-1)) (carry m (i-1))
      (carry m i) (carry m (i+1)) (backCarry m N (i-1))
      (backCarry m N i) (backCarry m N (i+1)) hM hMPrevious hMPrev hMMap
  exact ⟨hPrevExact, hMExact, hKExact, hJExact, hCExact, hBExact, hF,
    hML, hMH, hMLNext, hMHNext, hBH, hKLNext, hJLNext, hCLNext, hBLNext,
    hKHNext, hJHNext, hCHNext⟩

#print axioms high_seventeen_one_high_twelfth_tail

end P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched
