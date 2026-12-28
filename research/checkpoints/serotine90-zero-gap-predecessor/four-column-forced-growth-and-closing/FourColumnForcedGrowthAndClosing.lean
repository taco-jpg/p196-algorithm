import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.OneSixSeventeenObstruction
import P196.Direct196Nongrowth.FiveEarlierCycleCarryPhase

/-! SOURCE_ONLY_UNCOMPILED. Four actual prefix coefficients suffice.
The primitive actual [2,13,15] obstruction and the existing matched-nine
carry/seam theorems are reused. No fifth coefficient, prefix inverse,
finite rank, or numerical search enters either public statement. -/
namespace P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196
open OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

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
    (ha : Admissible L q) (hi : i < L) (hZero : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hZero
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem nine_step (b : Nat) (hb : b ≤ 1) :
    (9+b)/10=b := by omega

private theorem previous_width_lower (q : Nat → Nat) (W V r : Nat)
    (hV : r + 1 ≤ V) (hw : nextWidth q W = V) : r ≤ W := by
  unfold nextWidth at hw
  split at hw <;> omega

private theorem canonical_next_map
    (n s : Nat) (b d : Nat → Nat) (K L : Nat)
    (hb : Canonical (orbit n s) b K)
    (hd : Canonical (orbit n (s + 1)) d L) :
    nextWidth (columnSum b K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i := by
  let q : Nat → Nat := columnSum b K
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n s) b q K hb
    (fun _ _ => rfl)
  have hdStep : Canonical (step (orbit n s)) d L := hd
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n s)) f d (nextWidth q K) L hf hdStep
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by rw [hw]; exact hi)).symm.trans
    (hcols i (by rw [hw]; exact hi))

private theorem actual_clocks (t : Nat) (ht : 4 ≤ t) :
    3 ≤ t - 1 ∧ t - 1 + 1 = t ∧ t - 2 + 1 = t - 1 ∧
      (t - 1) - 1 = t - 2 := by
  omega


private theorem low_step_zero (q : Nat → Nat) (i : Nat)
    (h : carry q i = 0) : carry q (i + 1) = q i / 10 := by
  rw [carry,h,Nat.add_zero]

private theorem low_step_one (q : Nat → Nat) (i : Nat)
    (h : carry q i = 1) : carry q (i + 1) = (q i + 1) / 10 := by
  rw [carry,h]

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

private theorem core_clock (t : Nat) (ht : 3 ≤ t) :
    2 ≤ t - 1 ∧ t - 1 + 1 = t := by omega

private theorem four_width_cases (N : Nat) (hN : 4 ≤ N) (hn : ¬ 7 ≤ N) :
    N = 4 ∨ N = 5 ∨ N = 6 := by omega

private theorem four_prefix_room (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 4 ≤ N)
    (h03 : q 0 ≠ q 3) (h13 : q 1 ≠ q 3) (h23 : q 2 ≠ q 3) :
    7 ≤ N := by
  by_contra hNot
  rcases four_width_cases N hN hNot with hFour | hFive | hSix
  · subst N
    have hs := hq.2.2.2.1 0 (by decide)
    change q 0 = q 3 at hs
    exact h03 hs
  · subst N
    have hs := hq.2.2.2.1 1 (by decide)
    change q 1 = q 3 at hs
    exact h13 hs
  · subst N
    have hs := hq.2.2.2.1 2 (by decide)
    change q 2 = q 3 at hs
    exact h23 hs

private theorem ng_five_outer (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (he : 5 + 10 * (c + 0) = 2 * x + 0 + b) :
    x = 2 ∧ c = 0 ∧ b = 1 := by omega

private theorem ng_seven_next (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 1 = (x + b) / 10)
    (he : 7 + 10 * (c + 1) = 2 * x + 0 + b) :
    x = 13 ∧ c = 1 ∧ b = 1 := by omega

private theorem ng_twelve_next (x c b : Nat) (hb : b ≤ 1)
    (hc : c = (x + 1) / 10) (hr : 1 = (x + b) / 10)
    (he : 12 + 10 * (c + 1) = 2 * x + 1 + b) :
    x = 15 ∧ c = 1 ∧ b = 1 := by omega

private theorem grow_five_outer (x c : Nat) (hc : c ≤ 1)
    (he : 5 + 10 * c = x + 1) :
    (x = 4 ∧ c = 0) ∨ (x = 14 ∧ c = 1) := by omega

private theorem grow_seven_next (x c b z : Nat) (hb : b ≤ 1) (hz : z ≤ 1)
    (hc : c = (x + 1) / 10) (hr : b = (x + z) / 10)
    (he : 7 + 10 * (c + 1) = x + 14 + 1 + b) :
    (x = 2 ∧ c = 0 ∧ b = 0) ∨ (x = 11 ∧ c = 1 ∧ b = 1) := by omega

private theorem grow_twelve_after_eleven (x c b : Nat) (hb : b ≤ 1)
    (hc : c = (x + 1) / 10)
    (he : 12 + 10 * (c + 1) = x + 11 + 1 + b) : False := by omega

private theorem grow_twelve_after_two (x c b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (hc : c = x / 10)
    (he : 12 + 10 * (c + 0) = x + 2 + 0 + b) :
    x = 9 ∧ c = 0 ∧ b = 1 := by omega

private theorem grow_nine_after_nine (x c b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (hc : c = x / 10)
    (he : 9 + 10 * (c + 1) = x + 9 + 0 + b) :
    x = 9 ∧ c = 0 ∧ b = 1 := by omega


private theorem grow_ten_outer (x c : Nat) (hx : x ≤ 18)
    (he : 10 + 10 * c = x + 1) : x = 9 ∧ c = 0 := by omega

private theorem grow_fifteen_after_nine (x c : Nat)
    (hc : c = x / 10)
    (he : 15 + 10 * (c + 1) = x + 9 + 0 + 1) : False := by omega

private theorem ng_ten_outer (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : 10 + 10 * (c + 0) = 2 * x + 0 + b) :
    x = 5 ∧ c = 0 ∧ b = 0 := by omega

private theorem ng_fifteen_next (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : 15 + 10 * (c + 0) = 2 * x + 0 + b) :
    x = 7 ∧ c = 0 ∧ b = 1 := by omega

private theorem ng_five_next (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 1 = (x + b) / 10)
    (he : 5 + 10 * (c + 1) = 2 * x + 0 + b) :
    x = 12 ∧ c = 1 ∧ b = 1 := by omega

private theorem ng_zero_next (x c b : Nat) (hb : b ≤ 1)
    (hc : c = (x + 1) / 10) (hr : 1 = (x + b) / 10)
    (he : 0 + 10 * (c + 1) = 2 * x + 1 + b) :
    x = 9 ∧ c = 1 ∧ b = 1 := by omega

private theorem nongrowing_five_seven_twelve
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 4 ≤ N)
    (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 5) (h1 : nextColumns q N 1 = 7)
    (h2 : nextColumns q N 2 = 12) :
    q 0 = 2 ∧ q 1 = 13 ∧ q 2 = 15 := by
  have h0N : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 4) hN
  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 4) hN
  have h2N : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 4) hN
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have he0 := nongrowing_balance q N 0 hq h0N hZero
  rw [h0,hLow0,hBack0] at he0
  obtain ⟨hq0,hLow1,hBack1⟩ := ng_five_outer
    (q 0) (carry q 1) (backCarry q N 1) (back_bit q N 1 hq)
    (low_step_zero q 0 hLow0) he0
  have hs1 := back_step q N 1 hq h1N
  rw [hBack1] at hs1
  have he1 := nongrowing_balance q N 1 hq h1N hZero
  rw [h1,hLow1,hBack1] at he1
  obtain ⟨hq1,hLow2,hBack2⟩ := ng_seven_next
    (q 1) (carry q 2) (backCarry q N 2) (back_bit q N 2 hq)
    (low_step_zero q 1 hLow1) hs1 he1
  have hs2 := back_step q N 2 hq h2N
  rw [hBack2] at hs2
  have he2 := nongrowing_balance q N 2 hq h2N hZero
  rw [h2,hLow2,hBack2] at he2
  obtain ⟨hq2,_hLow3,_hBack3⟩ := ng_twelve_next
    (q 2) (carry q 3) (backCarry q N 3) (back_bit q N 3 hq)
    (low_step_one q 2 hLow2) hs2 he2
  exact ⟨hq0,hq1,hq2⟩


private theorem growing_five_seven_twelve_nine
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 4 ≤ N)
    (hGrow : carry q N = 1)
    (h0 : nextColumns q N 0 = 5) (h1 : nextColumns q N 1 = 7)
    (h2 : nextColumns q N 2 = 12) (h3 : nextColumns q N 3 = 9) :
    q 0 = 14 ∧ q 1 = 2 ∧ q 2 = 9 ∧ q 3 = 9 := by
  have h0N : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 4) hN
  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 4) hN
  have h2N : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 4) hN
  have h3N : 3 < N := Nat.lt_of_lt_of_le (by decide : 3 < 4) hN
  have he0 := next_column_overflow_outer q N h0N hGrow
  rw [h0] at he0
  have hLow1Bit := carry_bounded q N hq.2.2.1 1 (Nat.le_of_lt h1N)
  have hHead : q 0 = 14 ∧ carry q 1 = 1 := by
    rcases grow_five_outer (q 0) (carry q 1) hLow1Bit he0 with
      ⟨hFour,_hLow⟩ | hFourteen
    · have hBad := NormalizationBridge.outer_small_no_overflow q N hq
        (by rw [hFour]; decide)
      rw [hGrow] at hBad
      exact False.elim ((by decide : (1 : Nat) ≠ 0) hBad)
    · exact hFourteen
  obtain ⟨hq0,hLow1⟩ := hHead
  have hBack0 : backCarry q N 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have he1 := growing_balance q N 1 hq (by decide) h1N hGrow
  change nextColumns q N 1 + 10 * (carry q 2 + backCarry q N 0) =
    q 1 + q 0 + carry q 1 + backCarry q N 1 at he1
  rw [h1,hq0,hLow1,hBack0] at he1
  have hFirst := grow_seven_next (q 1) (carry q 2)
    (backCarry q N 1) (backCarry q N 2)
    (back_bit q N 1 hq) (back_bit q N 2 hq)
    (low_step_one q 1 hLow1) (back_step q N 1 hq h1N) he1
  have hFirstTwo : q 1 = 2 ∧ carry q 2 = 0 ∧ backCarry q N 1 = 0 := by
    rcases hFirst with hTwo | ⟨hEleven,hLow2,hBack1⟩
    · exact hTwo
    · have he2 := growing_balance q N 2 hq (by decide) h2N hGrow
      change nextColumns q N 2 + 10 * (carry q 3 + backCarry q N 1) =
        q 2 + q 1 + carry q 2 + backCarry q N 2 at he2
      rw [h2,hEleven,hLow2,hBack1] at he2
      exact False.elim (grow_twelve_after_eleven (q 2) (carry q 3)
        (backCarry q N 2) (back_bit q N 2 hq)
        (low_step_one q 2 hLow2) he2)
  obtain ⟨hq1,hLow2,hBack1⟩ := hFirstTwo
  have he2 := growing_balance q N 2 hq (by decide) h2N hGrow
  change nextColumns q N 2 + 10 * (carry q 3 + backCarry q N 1) =
    q 2 + q 1 + carry q 2 + backCarry q N 2 at he2
  rw [h2,hq1,hLow2,hBack1] at he2
  obtain ⟨hq2,hLow3,hBack2⟩ := grow_twelve_after_two
    (q 2) (carry q 3) (backCarry q N 2)
    (hq.2.2.1 2 h2N) (back_bit q N 2 hq)
    (low_step_zero q 2 hLow2) he2
  have he3 := growing_balance q N 3 hq (by decide) h3N hGrow
  change nextColumns q N 3 + 10 * (carry q 4 + backCarry q N 2) =
    q 3 + q 2 + carry q 3 + backCarry q N 3 at he3
  rw [h3,hq2,hLow3,hBack2] at he3
  obtain ⟨hq3,_hLow4,_hBack3⟩ := grow_nine_after_nine
    (q 3) (carry q 4) (backCarry q N 3)
    (hq.2.2.1 3 h3N) (back_bit q N 3 hq)
    (low_step_zero q 3 hLow3) he3
  exact ⟨hq0,hq1,hq2,hq3⟩


private theorem closing_parent_four
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 4 ≤ N)
    (h0 : nextColumns q N 0 = 10) (h1 : nextColumns q N 1 = 15)
    (h2 : nextColumns q N 2 = 5) (h3 : nextColumns q N 3 = 0) :
    q 0 = 5 ∧ q 1 = 7 ∧ q 2 = 12 ∧ q 3 = 9 := by
  have h0N : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 4) hN
  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 4) hN
  have h2N : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 4) hN
  have h3N : 3 < N := Nat.lt_of_lt_of_le (by decide : 3 < 4) hN
  have hZero : carry q N = 0 := by
    by_cases hz : carry q N = 0
    · exact hz
    · have hGrow := bit_one (carry q N)
        (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hz
      have he0 := next_column_overflow_outer q N h0N hGrow
      rw [h0] at he0
      obtain ⟨hq0,hLow1⟩ := grow_ten_outer (q 0) (carry q 1)
        (hq.2.2.1 0 h0N) he0
      have hBack0 : backCarry q N 0 = 1 := by
        simpa only [backCarry,Nat.sub_zero] using hGrow
      have hBack1 : backCarry q N 1 = 1 := by
        have hs0 := back_step q N 0 hq h0N
        rw [hBack0,hq0,nine_step (backCarry q N 1) (back_bit q N 1 hq)] at hs0
        exact hs0.symm
      have he1 := growing_balance q N 1 hq (by decide) h1N hGrow
      change nextColumns q N 1 + 10 * (carry q 2 + backCarry q N 0) =
        q 1 + q 0 + carry q 1 + backCarry q N 1 at he1
      rw [h1,hq0,hLow1,hBack0,hBack1] at he1
      exact False.elim (grow_fifteen_after_nine (q 1) (carry q 2)
        (low_step_zero q 1 hLow1) he1)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hs0 := back_step q N 0 hq h0N
  rw [hBack0] at hs0
  have he0 := nongrowing_balance q N 0 hq h0N hZero
  rw [h0,hLow0,hBack0] at he0
  obtain ⟨hq0,hLow1,hBack1⟩ := ng_ten_outer
    (q 0) (carry q 1) (backCarry q N 1) (back_bit q N 1 hq)
    (low_step_zero q 0 hLow0) hs0 he0
  have hs1 := back_step q N 1 hq h1N
  rw [hBack1] at hs1
  have he1 := nongrowing_balance q N 1 hq h1N hZero
  rw [h1,hLow1,hBack1] at he1
  obtain ⟨hq1,hLow2,hBack2⟩ := ng_fifteen_next
    (q 1) (carry q 2) (backCarry q N 2) (back_bit q N 2 hq)
    (low_step_zero q 1 hLow1) hs1 he1
  have hs2 := back_step q N 2 hq h2N
  rw [hBack2] at hs2
  have he2 := nongrowing_balance q N 2 hq h2N hZero
  rw [h2,hLow2,hBack2] at he2
  obtain ⟨hq2,hLow3,hBack3⟩ := ng_five_next
    (q 2) (carry q 3) (backCarry q N 3) (back_bit q N 3 hq)
    (low_step_zero q 2 hLow2) hs2 he2
  have hs3 := back_step q N 3 hq h3N
  rw [hBack3] at hs3
  have he3 := nongrowing_balance q N 3 hq h3N hZero
  rw [h3,hLow3,hBack3] at he3
  obtain ⟨hq3,_hLow4,_hBack4⟩ := ng_zero_next
    (q 3) (carry q 4) (backCarry q N 4) (back_bit q N 4 hq)
    (low_step_one q 3 hLow3) hs3 he3
  exact ⟨hq0,hq1,hq2,hq3⟩


theorem four_column_prefix_forces_growth
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (c b : Nat → Nat) (M K : Nat)
    (hc : Canonical (orbit n (t - 1)) c M)
    (hb : Canonical (orbit n t) b K)
    (hK : 4 ≤ K)
    (hPrefix : columnSum b K 0 = 5 ∧ columnSum b K 1 = 7 ∧
      columnSum b K 2 = 12 ∧ columnSum b K 3 = 9) :
    carry (columnSum c M) M = 1 ∧ K = M + 1 ∧
    (∀ i, i < K → nextColumns (columnSum c M) M i = columnSum b K i) ∧
    columnSum c M 0 = 14 ∧ columnSum c M 1 = 2 ∧
    columnSum c M 2 = 9 ∧ columnSum c M 3 = 9 ∧
    carry (columnSum c M) 3 = 0 ∧ backCarry (columnSum c M) M 3 = 1 ∧
    backCarry (columnSum b K) K 3 = 0 ∧
    nextColumns (columnSum b K) K 3 ≠ 0 := by
  let C : Nat → Nat := columnSum c M
  let B : Nat → Nat := columnSum b K
  have hC : Admissible M C :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) c M hc
  have hB : Admissible K B :=
    NormalizationBridge.canonical_admissible (orbit n t) b K hb
  change B 0 = 5 ∧ B 1 = 7 ∧ B 2 = 12 ∧ B 3 = 9 at hPrefix
  obtain ⟨hB0,hB1,hB2,hB3⟩ := hPrefix
  have hK7 := four_prefix_room B K hB hK
    (by rw [hB0,hB3]; decide)
    (by rw [hB1,hB3]; decide)
    (by rw [hB2,hB3]; decide)
  obtain ⟨hAge,hClock⟩ := core_clock t ht
  have hbNext : Canonical (orbit n ((t - 1) + 1)) b K := by
    rw [hClock]
    exact hb
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) c b M K hc hbNext
  change nextWidth C M = K at hWidth
  change ∀ i, i < K → nextColumns C M i = B i at hMap
  have hM6 := previous_width_lower C M K 6 hK7 hWidth
  have hM4 : 4 ≤ M := Nat.le_trans (by decide : 4 ≤ 6) hM6
  have hM3 : 3 ≤ M := Nat.le_trans (by decide : 3 ≤ 6) hM6
  have hOut0 : nextColumns C M 0 = 5 :=
    (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 4) hK)).trans hB0
  have hOut1 : nextColumns C M 1 = 7 :=
    (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 4) hK)).trans hB1
  have hOut2 : nextColumns C M 2 = 12 :=
    (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 4) hK)).trans hB2
  have hOut3 : nextColumns C M 3 = 9 :=
    (hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 4) hK)).trans hB3
  have hNonzero : carry C M ≠ 0 := by
    intro hZero
    obtain ⟨hC0,hC1,hC2⟩ := nongrowing_five_seven_twelve
      C M hC hM4 hZero hOut0 hOut1 hOut2
    exact OneSixSeventeenObstruction.numeric_no_prefix_two_thirteen_fifteen
      n (t - 1) hn hAge c M hc ⟨hM3,hC0,hC1,hC2⟩
  have hGrow := bit_one (carry C M)
    (carry_bounded C M hC.2.2.1 M (Nat.le_refl M)) hNonzero
  obtain ⟨hC0,hC1,hC2,hC3⟩ := growing_five_seven_twelve_nine
    C M hC hM4 hGrow hOut0 hOut1 hOut2 hOut3
  have hKWidth : K = M + 1 := by
    simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hWidth.symm
  have hBGrown : Admissible (M + 1) B := by
    rw [← hKWidth]
    exact hB
  have hMapSmall : ∀ r, r < M → nextColumns C M r = B r := by
    intro r hr
    exact hMap r (by
      rw [hKWidth]
      exact Nat.lt_trans hr (Nat.lt_succ_self M))
  have hPhase := FiveEarlierCycleCarryPhase.growing_fourteen_child_back_zero
    C B M hC hBGrown hM4 hC0 hC1 hC2 hC3 hB1 hB2 hB3 hMapSmall
  have hBackB3 : backCarry B K 3 = 0 := by
    rw [hKWidth]
    exact hPhase.2.2.2
  have hNoClosing : nextColumns B K 3 ≠ 0 := by
    intro hClosing
    have hClosing' : nextColumns B (M + 1) 3 = 0 := by
      rw [← hKWidth]
      exact hClosing
    exact FiveEarlierCycleCarryPhase.repeated_cycle_seam_impossible
      C B M hC hBGrown hM4 hC0 hC1 hC2 hC3 hB0 hB1 hB2 hB3
      hMapSmall hClosing'
  exact ⟨hGrow,hKWidth,hMap,hC0,hC1,hC2,hC3,
    hPhase.2.1,hPhase.2.2.1,hBackB3,hNoClosing⟩

theorem numeric_no_prefix_ten_fifteen_five_zero
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 4 ≤ L)
    (hPrefix : columnSum d L 0 = 10 ∧ columnSum d L 1 = 15 ∧
      columnSum d L 2 = 5 ∧ columnSum d L 3 = 0) : False := by
  let Z : Nat → Nat := columnSum d L
  have hZ : Admissible L Z :=
    NormalizationBridge.canonical_admissible (orbit n t) d L hd
  change Z 0 = 10 ∧ Z 1 = 15 ∧ Z 2 = 5 ∧ Z 3 = 0 at hPrefix
  obtain ⟨hZ0,hZ1,hZ2,hZ3⟩ := hPrefix
  have hL7 := four_prefix_room Z L hZ hL
    (by rw [hZ0,hZ3]; decide)
    (by rw [hZ1,hZ3]; decide)
    (by rw [hZ2,hZ3]; decide)
  obtain ⟨hAge,hBClock,_hCClock,hTwoClock⟩ := actual_clocks t ht
  obtain ⟨b,K,hb⟩ := canonical_exists (orbit n (t - 1))
    (orbit_positive n hn (t - 1))
  let B : Nat → Nat := columnSum b K
  have hB : Admissible K B :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) b K hb
  have hdNext : Canonical (orbit n ((t - 1) + 1)) d L := by
    rw [hBClock]
    exact hd
  obtain ⟨hWidthB,hMapB⟩ := canonical_next_map n (t - 1) b d K L hb hdNext
  change nextWidth B K = L at hWidthB
  change ∀ i, i < L → nextColumns B K i = Z i at hMapB
  have hK6 := previous_width_lower B K L 6 hL7 hWidthB
  have hK4 : 4 ≤ K := Nat.le_trans (by decide : 4 ≤ 6) hK6
  have hOut0 : nextColumns B K 0 = 10 :=
    (hMapB 0 (Nat.lt_of_lt_of_le (by decide : 0 < 4) hL)).trans hZ0
  have hOut1 : nextColumns B K 1 = 15 :=
    (hMapB 1 (Nat.lt_of_lt_of_le (by decide : 1 < 4) hL)).trans hZ1
  have hOut2 : nextColumns B K 2 = 5 :=
    (hMapB 2 (Nat.lt_of_lt_of_le (by decide : 2 < 4) hL)).trans hZ2
  have hOut3 : nextColumns B K 3 = 0 :=
    (hMapB 3 (Nat.lt_of_lt_of_le (by decide : 3 < 4) hL)).trans hZ3
  obtain ⟨hB0,hB1,hB2,hB3⟩ := closing_parent_four
    B K hB hK4 hOut0 hOut1 hOut2 hOut3
  obtain ⟨c,M,hc⟩ := canonical_exists (orbit n (t - 2))
    (orbit_positive n hn (t - 2))
  have hcPrior : Canonical (orbit n ((t - 1) - 1)) c M := by
    rw [hTwoClock]
    exact hc
  have hForced := four_column_prefix_forces_growth n (t - 1) hn hAge
    c b M K hcPrior hb hK4 ⟨hB0,hB1,hB2,hB3⟩
  exact hForced.2.2.2.2.2.2.2.2.2.2 hOut3

#print axioms four_column_prefix_forces_growth
#print axioms numeric_no_prefix_ten_fifteen_five_zero

end P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing
