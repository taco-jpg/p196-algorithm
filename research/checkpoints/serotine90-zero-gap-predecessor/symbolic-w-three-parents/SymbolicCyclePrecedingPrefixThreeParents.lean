import P196.Direct196Nongrowth.TenPrefixLocalObstructions
import P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing

/-! SOURCE_ONLY_UNCOMPILED. Symbolic replacement of the actual W predecessor
classification. Explicit five-entry lists are definitionally the old
wordPrefix at length five; no ActualPrefix, PrefixInverse or rank import
is required. Both local carry exclusions and the actual four-column
closing obstruction are applied without replay. -/
namespace P196.Direct196Nongrowth.SymbolicCyclePrecedingPrefixThreeParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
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

private theorem low_step_zero (q : Nat → Nat) (i : Nat)
    (h : carry q i = 0) : carry q (i + 1) = q i / 10 := by
  rw [carry,h,Nat.add_zero]

private theorem low_step_one (q : Nat → Nat) (i : Nat)
    (h : carry q i = 1) : carry q (i + 1) = (q i + 1) / 10 := by
  rw [carry,h]

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

private theorem actual_clocks (t : Nat) (ht : 5 ≤ t) :
    4 ≤ t - 1 ∧ t - 1 + 1 = t ∧ t - 2 + 1 = t - 1 := by
  omega

private theorem previous_width_lower (q : Nat → Nat) (W V r : Nat)
    (hV : r + 1 ≤ V) (hw : nextWidth q W = V) : r ≤ W := by
  unfold nextWidth at hw
  split at hw <;> omega

private theorem short_width_cases (L : Nat) (hL : 5 ≤ L) (hNot : ¬ 9 ≤ L) :
    L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by
  omega

private theorem preceding_width_nine (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L)
    (h0 : q 0 = 1) (h1 : q 1 = 7) (h2 : q 2 = 11)
    (h3 : q 3 = 5) (h4 : q 4 = 0) : 9 ≤ L := by
  by_contra hNot
  rcases short_width_cases L hL hNot with hFive | hSix | hSeven | hEight
  · subst L
    have hs := hq.2.2.2.1 0 (by decide)
    change q 0 = q 4 at hs
    rw [h0,h4] at hs
    exact (by decide : (1 : Nat) ≠ 0) hs
  · subst L
    have hs := hq.2.2.2.1 1 (by decide)
    change q 1 = q 4 at hs
    rw [h1,h4] at hs
    exact (by decide : (7 : Nat) ≠ 0) hs
  · subst L
    have hs := hq.2.2.2.1 2 (by decide)
    change q 2 = q 4 at hs
    rw [h2,h4] at hs
    exact (by decide : (11 : Nat) ≠ 0) hs
  · subst L
    have hs := hq.2.2.2.1 3 (by decide)
    change q 3 = q 4 at hs
    rw [h3,h4] at hs
    exact (by decide : (5 : Nat) ≠ 0) hs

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

private theorem five_fields (q : Nat → Nat) (a b c d e : Nat)
    (h : [q 0,q 1,q 2,q 3,q 4] = [a,b,c,d,e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  obtain ⟨h0,h⟩ := List.cons.inj h
  obtain ⟨h1,h⟩ := List.cons.inj h
  obtain ⟨h2,h⟩ := List.cons.inj h
  obtain ⟨h3,h⟩ := List.cons.inj h
  exact ⟨h0,h1,h2,h3,(List.cons.inj h).1⟩

private theorem five_map (q r : Nat → Nat)
    (hMap : ∀ i, i < 5 → q i = r i) :
    [q 0,q 1,q 2,q 3,q 4] = [r 0,r 1,r 2,r 3,r 4] := by
  rw [hMap 0 (by decide),hMap 1 (by decide),hMap 2 (by decide),
    hMap 3 (by decide),hMap 4 (by decide)]

private theorem one_outer (x c : Nat) (hx : 0 < x) (hc : c ≤ 1)
    (he : 1 + 10 * c = x + 1) : x = 10 ∧ c = 1 := by omega

private theorem seven_after_ten (x c b z : Nat) (hb : b ≤ 1) (hz : z ≤ 1)
    (hr : b = (x + z) / 10)
    (he : 7 + 10 * (c + 1) = x + 10 + 1 + b) :
    (x = 6 ∧ c = 0 ∧ b = 0) ∨ (x = 15 ∧ c = 1 ∧ b = 1) := by omega

private theorem eleven_after_seven (x c b z h : Nat)
    (hb : b ≤ 1) (hz : z ≤ 1) (hr : b = (x + z) / 10)
    (he : 11 + 10 * (c + h) = x + (6 + 9 * h) + h + b) :
    (x = 5 ∧ c = 0 ∧ b = 0) ∨ (x = 14 ∧ c = 1 ∧ b = 1) := by omega

private theorem zero_residual (x c b z k : Nat)
    (hc : c = x / 10) (hr : b = (x + z) / 10)
    (he : k + 10 * (c + 0) = x + k + 0 + b) :
    x = 0 ∧ c = 0 ∧ b = 0 := by omega

private theorem one_residual (x c b z : Nat) (hx : x ≤ 18) (hz : z ≤ 1)
    (hc : c = (x + 1) / 10) (hr : b = (x + z) / 10)
    (he : 5 + 10 * (c + 1) = x + 14 + 1 + b) :
    (x = 0 ∧ c = 0 ∧ b = 0) ∨
      (x = 9 ∧ c = 1 ∧ b = 1 ∧ z = 1) := by omega

private theorem nine_tail (x c : Nat) (hx : x ≤ 18)
    (he : 0 + 10 * (c + 1) = x + 9 + 1 + 1) :
    x = 9 ∧ c = 1 := by omega

private theorem symbolic_preceding_parents
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (h0 : nextColumns q N 0 = 1) (h1 : nextColumns q N 1 = 7)
    (h2 : nextColumns q N 2 = 11) (h3 : nextColumns q N 3 = 5)
    (h4 : nextColumns q N 4 = 0) :
    carry q N = 1 ∧
      ([q 0,q 1,q 2,q 3,q 4] = [10,6,5,0,0] ∨
       [q 0,q 1,q 2,q 3,q 4] = [10,6,14,0,0] ∨
       [q 0,q 1,q 2,q 3,q 4] = [10,6,14,9,9] ∨
       [q 0,q 1,q 2,q 3,q 4] = [10,15,5,0,0] ∨
       [q 0,q 1,q 2,q 3,q 4] = [10,15,14,0,0] ∨
       [q 0,q 1,q 2,q 3,q 4] = [10,15,14,9,9]) := by
  have h0N : 0 < N := Nat.lt_of_lt_of_le (by decide : 0 < 5) hN
  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 5) hN
  have h2N : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 5) hN
  have h3N : 3 < N := Nat.lt_of_lt_of_le (by decide : 3 < 5) hN
  have h4N : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 5) hN
  have hGrow : carry q N = 1 := by
    apply bit_one (carry q N) (carry_bounded q N hq.2.2.1 N (Nat.le_refl N))
    intro hZero
    have hBad := DecimalPrefixObstruction.no_overflow_outer_ge_two q N hq hZero
    rw [h0] at hBad
    exact (by decide : ¬ (2 : Nat) ≤ 1) hBad
  have he0 := next_column_overflow_outer q N h0N hGrow
  rw [h0] at he0
  obtain ⟨hq0,hLow1⟩ := one_outer (q 0) (carry q 1) hq.2.1
    (carry_bounded q N hq.2.2.1 1 (Nat.le_of_lt h1N)) he0
  have hBack0 : backCarry q N 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have he1 := growing_balance q N 1 hq (by decide) h1N hGrow
  change nextColumns q N 1 + 10 * (carry q 2 + backCarry q N 0) =
    q 1 + q 0 + carry q 1 + backCarry q N 1 at he1
  rw [h1,hq0,hLow1,hBack0] at he1
  have hPhase1 := seven_after_ten (q 1) (carry q 2)
    (backCarry q N 1) (backCarry q N 2)
    (back_bit q N 1 hq) (back_bit q N 2 hq)
    (back_step q N 1 hq h1N) he1
  have hQ1 : q 1 = 6 ∨ q 1 = 15 := by
    rcases hPhase1 with hSix | hFifteen
    · exact Or.inl hSix.1
    · exact Or.inr hFifteen.1
  have hPrev : q 1 = 6 + 9 * carry q 2 := by
    rcases hPhase1 with ⟨hx,hc,_hb⟩ | ⟨hx,hc,_hb⟩
    · simpa only [hc] using hx
    · simpa only [hc] using hx
  have hBackEq : backCarry q N 1 = carry q 2 := by
    rcases hPhase1 with ⟨_hx,hc,hb⟩ | ⟨_hx,hc,hb⟩
    · rw [hc,hb]
    · rw [hc,hb]
  have he2 := growing_balance q N 2 hq (by decide) h2N hGrow
  change nextColumns q N 2 + 10 * (carry q 3 + backCarry q N 1) =
    q 2 + q 1 + carry q 2 + backCarry q N 2 at he2
  rw [h2,hPrev,hBackEq] at he2
  have hPhase2 := eleven_after_seven (q 2) (carry q 3)
    (backCarry q N 2) (backCarry q N 3) (carry q 2)
    (back_bit q N 2 hq) (back_bit q N 3 hq)
    (back_step q N 2 hq h2N) he2
  have hTail :
      (q 2 = 5 ∧ q 3 = 0 ∧ q 4 = 0) ∨
      (q 2 = 14 ∧ q 3 = 0 ∧ q 4 = 0) ∨
      (q 2 = 14 ∧ q 3 = 9 ∧ q 4 = 9) := by
    rcases hPhase2 with ⟨hq2,hLow3,hBack2⟩ | ⟨hq2,hLow3,hBack2⟩
    · have he3 := growing_balance q N 3 hq (by decide) h3N hGrow
      change nextColumns q N 3 + 10 * (carry q 4 + backCarry q N 2) =
        q 3 + q 2 + carry q 3 + backCarry q N 3 at he3
      rw [h3,hq2,hLow3,hBack2] at he3
      obtain ⟨hq3,hLow4,hBack3⟩ := zero_residual
        (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4) 5
        (low_step_zero q 3 hLow3) (back_step q N 3 hq h3N) he3
      have he4 := growing_balance q N 4 hq (by decide) h4N hGrow
      change nextColumns q N 4 + 10 * (carry q 5 + backCarry q N 3) =
        q 4 + q 3 + carry q 4 + backCarry q N 4 at he4
      rw [h4,hq3,hLow4,hBack3] at he4
      obtain ⟨hq4,_hLow5,_hBack4⟩ := zero_residual
        (q 4) (carry q 5) (backCarry q N 4) (backCarry q N 5) 0
        (low_step_zero q 4 hLow4) (back_step q N 4 hq h4N) he4
      exact Or.inl ⟨hq2,hq3,hq4⟩
    · have he3 := growing_balance q N 3 hq (by decide) h3N hGrow
      change nextColumns q N 3 + 10 * (carry q 4 + backCarry q N 2) =
        q 3 + q 2 + carry q 3 + backCarry q N 3 at he3
      rw [h3,hq2,hLow3,hBack2] at he3
      have hPhase3 := one_residual
        (q 3) (carry q 4) (backCarry q N 3) (backCarry q N 4)
        (hq.2.2.1 3 h3N) (back_bit q N 4 hq)
        (low_step_one q 3 hLow3) (back_step q N 3 hq h3N) he3
      rcases hPhase3 with ⟨hq3,hLow4,hBack3⟩ | ⟨hq3,hLow4,hBack3,hBack4⟩
      · have he4 := growing_balance q N 4 hq (by decide) h4N hGrow
        change nextColumns q N 4 + 10 * (carry q 5 + backCarry q N 3) =
          q 4 + q 3 + carry q 4 + backCarry q N 4 at he4
        rw [h4,hq3,hLow4,hBack3] at he4
        obtain ⟨hq4,_hLow5,_hBack4⟩ := zero_residual
          (q 4) (carry q 5) (backCarry q N 4) (backCarry q N 5) 0
          (low_step_zero q 4 hLow4) (back_step q N 4 hq h4N) he4
        exact Or.inr (Or.inl ⟨hq2,hq3,hq4⟩)
      · have he4 := growing_balance q N 4 hq (by decide) h4N hGrow
        change nextColumns q N 4 + 10 * (carry q 5 + backCarry q N 3) =
          q 4 + q 3 + carry q 4 + backCarry q N 4 at he4
        rw [h4,hq3,hLow4,hBack3,hBack4] at he4
        obtain ⟨hq4,_hLow5⟩ := nine_tail
          (q 4) (carry q 5) (hq.2.2.1 4 h4N) he4
        exact Or.inr (Or.inr ⟨hq2,hq3,hq4⟩)
  refine ⟨hGrow,?_⟩
  rcases hQ1 with hSix | hFifteen
  · rcases hTail with hFive | hZero | hNine
    · exact Or.inl (by rw [hq0,hSix,hFive.1,hFive.2.1,hFive.2.2])
    · exact Or.inr (Or.inl (by rw [hq0,hSix,hZero.1,hZero.2.1,hZero.2.2]))
    · exact Or.inr (Or.inr (Or.inl
        (by rw [hq0,hSix,hNine.1,hNine.2.1,hNine.2.2])))
  · rcases hTail with hFive | hZero | hNine
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (by rw [hq0,hFifteen,hFive.1,hFive.2.1,hFive.2.2]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by rw [hq0,hFifteen,hZero.1,hZero.2.1,hZero.2.2])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by rw [hq0,hFifteen,hNine.1,hNine.2.1,hNine.2.2])))))

theorem numeric_one_seven_eleven_five_zero_three_parents
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L)
    (hWord : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,11,5,0]) :
    ∃ b K, Canonical (orbit n (t - 1)) b K ∧ 8 ≤ K ∧
      carry (columnSum b K) K = 1 ∧ L = K + 1 ∧
      (∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i) ∧
      ([columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4] = [10,6,14,0,0] ∨
       [columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4] = [10,6,14,9,9] ∨
       [columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4] = [10,15,14,9,9]) := by
  let w : Nat → Nat := columnSum d L
  have hw : Admissible L w :=
    NormalizationBridge.canonical_admissible (orbit n t) d L hd
  obtain ⟨hw0,hw1,hw2,hw3,hw4⟩ := five_fields w 1 7 11 5 0 hWord
  have hL9 := preceding_width_nine w L hw hL hw0 hw1 hw2 hw3 hw4
  obtain ⟨hAge,hBStep,hCStep⟩ := actual_clocks t ht
  obtain ⟨b,K,hb⟩ := canonical_exists (orbit n (t - 1))
    (orbit_positive n hn (t - 1))
  have hdNext : Canonical (orbit n ((t - 1) + 1)) d L := by
    rw [hBStep]
    exact hd
  obtain ⟨hWidthB,hMapB⟩ := canonical_next_map n (t - 1) b d K L hb hdNext
  have hK8 : 8 ≤ K :=
    previous_width_lower (columnSum b K) K L 8 hL9 hWidthB
  have hK5 : 5 ≤ K := Nat.le_trans (by decide : 5 ≤ 8) hK8
  have hK4 : 4 ≤ K := Nat.le_trans (by decide : 4 ≤ 8) hK8
  have hbA : Admissible K (columnSum b K) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) b K hb
  have hPrefixB := five_map (nextColumns (columnSum b K) K) (columnSum d L)
    (fun i hi => hMapB i (Nat.lt_of_lt_of_le hi hL))
  obtain ⟨hOut0,hOut1,hOut2,hOut3,hOut4⟩ :=
    five_fields (nextColumns (columnSum b K) K) 1 7 11 5 0 (hPrefixB.trans hWord)
  obtain ⟨hGrow,hCases⟩ := symbolic_preceding_parents
    (columnSum b K) K hbA hK5 hOut0 hOut1 hOut2 hOut3 hOut4
  obtain ⟨c,M,hc⟩ := canonical_exists (orbit n (t - 2))
    (orbit_positive n hn (t - 2))
  have hbNext : Canonical (orbit n ((t - 2) + 1)) b K := by
    rw [hCStep]
    exact hb
  obtain ⟨hWidthC,hMapC⟩ := canonical_next_map n (t - 2) c b M K hc hbNext
  have hM7 : 7 ≤ M :=
    previous_width_lower (columnSum c M) M K 7 hK8 hWidthC
  have hM5 : 5 ≤ M := Nat.le_trans (by decide : 5 ≤ 7) hM7
  have hM4 : 4 ≤ M := Nat.le_trans (by decide : 4 ≤ 7) hM7
  have hcA : Admissible M (columnSum c M) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 2)) c M hc
  have hPrefixC := five_map (nextColumns (columnSum c M) M) (columnSum b K)
    (fun i hi => hMapC i (Nat.lt_of_lt_of_le hi hK5))
  have hRemaining :
      [columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4] = [10,6,14,0,0] ∨
      [columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4] = [10,6,14,9,9] ∨
      [columnSum b K 0,columnSum b K 1,columnSum b K 2,
        columnSum b K 3,columnSum b K 4] = [10,15,14,9,9] := by
    rcases hCases with hEmpty0 | hKeep0 | hKeep1 | hClosing | hEmpty1 | hKeep2
    · obtain ⟨h0,h1,h2,h3,h4⟩ :=
        five_fields (nextColumns (columnSum c M) M) 10 6 5 0 0
          (hPrefixC.trans hEmpty0)
      exact False.elim
        (TenPrefixLocalObstructions.no_output_ten_six_five_zero_zero
          (columnSum c M) M hcA hM5 h0 h1 h2 h3 h4)
    · exact Or.inl hKeep0
    · exact Or.inr (Or.inl hKeep1)
    · obtain ⟨h0,h1,h2,h3,_h4⟩ :=
        five_fields (columnSum b K) 10 15 5 0 0 hClosing
      exact False.elim
        (FourColumnForcedGrowthAndClosing.numeric_no_prefix_ten_fifteen_five_zero
          n (t - 1) hn hAge b K hb hK4 ⟨h0,h1,h2,h3⟩)
    · obtain ⟨h0,h1,h2,h3,_h4⟩ :=
        five_fields (nextColumns (columnSum c M) M) 10 15 14 0 0
          (hPrefixC.trans hEmpty1)
      exact False.elim
        (TenPrefixLocalObstructions.no_output_ten_fifteen_fourteen_zero
          (columnSum c M) M hcA hM4 h0 h1 h2 h3)
    · exact Or.inr (Or.inr hKeep2)
  have hWidth : L = K + 1 := hWidthB.symm.trans (by
    simp only [nextWidth,hGrow,Nat.one_ne_zero,if_false])
  exact ⟨b,K,hb,hK8,hGrow,hWidth,hMapB,hRemaining⟩

#print axioms numeric_one_seven_eleven_five_zero_three_parents
end P196.Direct196Nongrowth.SymbolicCyclePrecedingPrefixThreeParents
