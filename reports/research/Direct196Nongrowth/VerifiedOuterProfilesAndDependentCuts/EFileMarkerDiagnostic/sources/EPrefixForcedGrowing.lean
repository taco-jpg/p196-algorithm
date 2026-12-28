import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! SOURCE_ONLY_UNCOMPILED. Symbolic E-prefix ancestry.
The existing small PrefixObstruction provider imports only canonical Foundation.
Saved predecessor rows are provenance only; no inverse table or rank is imported.
The high fifth-coefficient branches retain their free following reflected bit. -/
namespace P196.Direct196Nongrowth.EPrefixForcedGrowing
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_imports_and_options"

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_back_bit"

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_back_step"

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_growing_balance"

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hZero : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hZero
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_nongrowing_balance"

private theorem low_step_zero (q : Nat → Nat) (i : Nat)
    (h : carry q i = 0) : carry q (i + 1) = q i / 10 := by
  rw [carry,h,Nat.add_zero]

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_low_step_zero"

private theorem low_step_one (q : Nat → Nat) (i : Nat)
    (h : carry q i = 1) : carry q (i + 1) = (q i + 1) / 10 := by
  rw [carry,h]

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_low_step_one"

private theorem nine_step (b : Nat) (hb : b ≤ 1) :
    (9+b)/10=b := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_nine_step"

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_bit_one"

private theorem one_outer (x c : Nat) (hx : 0 < x) (hc : c ≤ 1)
    (he : 1 + 10 * c = x + 1) : x = 10 ∧ c = 1 := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_one_outer"

private theorem previous_width_lower (q : Nat → Nat) (W V r : Nat)
    (hV : r + 1 ≤ V) (hw : nextWidth q W = V) : r ≤ W := by
  unfold nextWidth at hw
  split at hw <;> omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_previous_width_lower"

private theorem short_width_cases (L : Nat) (hL : 5 ≤ L) (hNot : ¬ 9 ≤ L) :
    L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by
  omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_short_width_cases"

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

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_canonical_next_map"

private theorem first_one_second_bound (y x c b : Nat) (hb : b ≤ 1)
    (hc : c = (x + 1) / 10)
    (he : y + 10 * (c + 1) = x + 10 + 1 + b) : y ≤ 10 := by
  omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_first_one_second_bound"

private theorem ng_three_outer (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (he : 3 + 10 * (c + 0) = 2 * x + 0 + b) :
    x = 1 ∧ c = 0 ∧ b = 1 := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_ng_three_outer"

private theorem ng_ten_after_one (x c b : Nat) (hb : b ≤ 1)
    (hc : c = x / 10) (hr : 1 = (x + b) / 10)
    (he : 10 + 10 * (c + 1) = 2 * x + 0 + b) :
    x = 15 ∧ c = 1 ∧ b = 0 := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_ng_ten_after_one"

private theorem growing_three_outer (x c b : Nat) (hb : b ≤ 1)
    (hr : 1 = (x + b) / 10) (he : 3 + 10 * c = x + 1) :
    x = 12 ∧ c = 1 := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_growing_three_outer"

private theorem ten_after_twelve (x c b z : Nat) (hb : b ≤ 1) (hz : z ≤ 1)
    (hr : b = (x + z) / 10)
    (he : 10 + 10 * (c + 1) = x + 12 + 1 + b) :
    (x = 7 ∧ c = 0 ∧ b = 0) ∨ (x = 16 ∧ c = 1 ∧ b = 1) := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hbZero | hbOne <;> subst b <;> omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_ten_after_twelve"

private theorem eleven_after_ten (x c b z h : Nat)
    (hb : b ≤ 1) (hz : z ≤ 1) (hr : b = (x + z) / 10)
    (he : 11 + 10 * (c + h) = x + (7 + 9 * h) + h + b) :
    (x = 4 ∧ c = 0 ∧ b = 0) ∨ (x = 13 ∧ c = 1 ∧ b = 1) := by
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hbZero | hbOne <;> subst b <;> omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_eleven_after_ten"

private theorem fourteen_after_thirteen_impossible (x c b : Nat)
    (_hx : x ≤ 18) (hb : b ≤ 1) (hc : c = (x + 1) / 10)
    (he : 14 + 10 * (c + 1) = x + 13 + 1 + b) : False := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_fourteen_after_thirteen_impossible"

private theorem fourteen_after_four (x c b : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) (hc : c = x / 10)
    (he : 14 + 10 * (c + 0) = x + 4 + 0 + b) :
    x = 9 ∧ c = 0 ∧ b = 1 := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_fourteen_after_four"

private theorem fifth_phase (y x c b : Nat)
    (hy : y = 8 ∨ y = 4 ∨ y = 9 ∨ y = 6)
    (hx : x ≤ 18) (hb : b ≤ 1) (hc : c = x / 10)
    (hr : 1 = (x + b) / 10)
    (he : y + 10 * (c + 1) = x + 9 + 0 + 1) :
    (y = 8 ∧ x = 18 ∧ c = 1) ∨
    (y = 4 ∧ x = 14 ∧ c = 1) ∨
    (y = 9 ∧ x = 9 ∧ c = 0 ∧ b = 1) ∨
    (y = 6 ∧ x = 16 ∧ c = 1) := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_fifth_phase"

private theorem tail_distinct (y : Nat)
    (hy : y = 8 ∨ y = 4 ∨ y = 9 ∨ y = 6) :
    y ≠ 3 ∧ y ≠ 10 ∧ y ≠ 11 ∧ y ≠ 14 := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_tail_distinct"

private theorem two_step_clocks (t : Nat) (ht : 2 ≤ t) :
    t - 1 + 1 = t ∧ t - 2 + 1 = t - 1 := by omega

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_two_step_clocks"

private theorem e_width_nine (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L)
    (h0 : q 0 = 3) (h1 : q 1 = 10) (h2 : q 2 = 11) (h3 : q 3 = 14)
    (h4 : q 4 = 8 ∨ q 4 = 4 ∨ q 4 = 9 ∨ q 4 = 6) : 9 ≤ L := by
  have hNe := tail_distinct (q 4) h4
  by_cases hNine : 9 ≤ L
  · exact hNine
  · rcases short_width_cases L hL hNine with hFive | hSix | hSeven | hEight
    · subst L
      have hs := hq.2.2.2.1 0 (by decide)
      change q 0 = q 4 at hs
      rw [h0] at hs
      exact hNe.1 hs.symm
    · subst L
      have hs := hq.2.2.2.1 1 (by decide)
      change q 1 = q 4 at hs
      rw [h1] at hs
      exact hNe.2.1 hs.symm
    · subst L
      have hs := hq.2.2.2.1 2 (by decide)
      change q 2 = q 4 at hs
      rw [h2] at hs
      exact hNe.2.2.1 hs.symm
    · subst L
      have hs := hq.2.2.2.1 3 (by decide)
      change q 3 = q 4 at hs
      rw [h3] at hs
      exact hNe.2.2.2 hs.symm
  
#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_e_width_nine"

theorem one_head_second_le_ten
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 2 ≤ N)
    (h0 : nextColumns q N 0 = 1) : nextColumns q N 1 ≤ 10 := by

  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 2) hN
  have hGrow : carry q N = 1 := by
    apply bit_one (carry q N) (carry_bounded q N hq.2.2.1 N (Nat.le_refl N))
    intro hZero
    have hBad := DecimalPrefixObstruction.no_overflow_outer_ge_two q N hq hZero
    rw [h0] at hBad
    exact (by decide : ¬ (2 : Nat) ≤ 1) hBad
  have he0 := next_column_overflow_outer q N hq.1 hGrow
  rw [h0] at he0
  obtain ⟨hq0,hLow1⟩ := one_outer (q 0) (carry q 1) hq.2.1
    (carry_bounded q N hq.2.2.1 1 (Nat.le_of_lt h1N)) he0
  have hBack0 : backCarry q N 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have he1 := growing_balance q N 1 hq (by decide) h1N hGrow
  change nextColumns q N 1 + 10 * (carry q 2 + backCarry q N 0) =
    q 1 + q 0 + carry q 1 + backCarry q N 1 at he1
  rw [hq0,hLow1,hBack0] at he1
  exact first_one_second_bound (nextColumns q N 1) (q 1)
    (carry q 2) (backCarry q N 1) (back_bit q N 1 hq)
    (low_step_one q 1 hLow1) he1

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_one_head_second_le_ten"

private theorem nongrowing_three_ten_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 2 ≤ N)
    (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 3) (h1 : nextColumns q N 1 = 10) :
    q 0 = 1 ∧ q 1 = 15 := by
  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 2) hN
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hs0 := back_step q N 0 hq hq.1
  rw [hBack0] at hs0
  have he0 := nongrowing_balance q N 0 hq hq.1 hZero
  rw [h0,hLow0,hBack0] at he0
  obtain ⟨hq0,hLow1,hBack1⟩ := ng_three_outer
    (q 0) (carry q 1) (backCarry q N 1) (back_bit q N 1 hq)
    (low_step_zero q 0 hLow0) hs0 he0
  have hs1 := back_step q N 1 hq h1N
  rw [hBack1] at hs1
  have he1 := nongrowing_balance q N 1 hq h1N hZero
  rw [h1,hLow1,hBack1] at he1
  obtain ⟨hq1,_hLow2,_hBack2⟩ := ng_ten_after_one
    (q 1) (carry q 2) (backCarry q N 2) (back_bit q N 2 hq)
    (low_step_zero q 1 hLow1) hs1 he1
  exact ⟨hq0,hq1⟩

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_nongrowing_three_ten_ports"

private theorem growing_e_prefix_ports
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hGrow : carry q N = 1)
    (h0 : nextColumns q N 0 = 3) (h1 : nextColumns q N 1 = 10)
    (h2 : nextColumns q N 2 = 11) (h3 : nextColumns q N 3 = 14)
    (h4 : nextColumns q N 4 = 8 ∨ nextColumns q N 4 = 4 ∨
      nextColumns q N 4 = 9 ∨ nextColumns q N 4 = 6) :
    q 0 = 12 ∧ q 2 = 4 ∧ q 3 = 9 ∧
      carry q 1 = 1 ∧ carry q 3 = 0 ∧ carry q 4 = 0 ∧
      backCarry q N 2 = 0 ∧ backCarry q N 3 = 1 ∧
      backCarry q N 4 = 1 ∧ backCarry q N 5 ≤ 1 ∧
      ((q 1 = 7 ∧ carry q 2 = 0 ∧ backCarry q N 1 = 0) ∨
       (q 1 = 16 ∧ carry q 2 = 1 ∧ backCarry q N 1 = 1)) ∧
      ((nextColumns q N 4 = 8 ∧ q 4 = 18 ∧ carry q 5 = 1) ∨
       (nextColumns q N 4 = 4 ∧ q 4 = 14 ∧ carry q 5 = 1) ∨
       (nextColumns q N 4 = 9 ∧ q 4 = 9 ∧ carry q 5 = 0 ∧
         backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 6 ∧ q 4 = 16 ∧ carry q 5 = 1)) := by

  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 5) hN
  have h2N : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 5) hN
  have h3N : 3 < N := Nat.lt_of_lt_of_le (by decide : 3 < 5) hN
  have h4N : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 5) hN
  have hBack0 : backCarry q N 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hs0 := back_step q N 0 hq hq.1
  rw [hBack0] at hs0
  have he0 := next_column_overflow_outer q N hq.1 hGrow
  rw [h0] at he0
  obtain ⟨hq0,hLow1⟩ := growing_three_outer (q 0) (carry q 1)
    (backCarry q N 1) (back_bit q N 1 hq) hs0 he0
  have he1 := growing_balance q N 1 hq (by decide) h1N hGrow
  change nextColumns q N 1 + 10 * (carry q 2 + backCarry q N 0) =
    q 1 + q 0 + carry q 1 + backCarry q N 1 at he1
  rw [h1,hq0,hLow1,hBack0] at he1
  have hPhase1 := ten_after_twelve (q 1) (carry q 2)
    (backCarry q N 1) (backCarry q N 2)
    (back_bit q N 1 hq) (back_bit q N 2 hq)
    (back_step q N 1 hq h1N) he1
  have hPrev : q 1 = 7 + 9 * carry q 2 := by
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
  have hPhase2 := eleven_after_ten (q 2) (carry q 3)
    (backCarry q N 2) (backCarry q N 3) (carry q 2)
    (back_bit q N 2 hq) (back_bit q N 3 hq)
    (back_step q N 2 hq h2N) he2
  have hFour : q 2 = 4 ∧ carry q 3 = 0 ∧ backCarry q N 2 = 0 := by
    rcases hPhase2 with hFour | ⟨hq2,hLow3,hBack2⟩
    · exact hFour
    · have he3 := growing_balance q N 3 hq (by decide) h3N hGrow
      change nextColumns q N 3 + 10 * (carry q 4 + backCarry q N 2) =
        q 3 + q 2 + carry q 3 + backCarry q N 3 at he3
      rw [h3,hq2,hLow3,hBack2] at he3
      exact False.elim (fourteen_after_thirteen_impossible
        (q 3) (carry q 4) (backCarry q N 3)
        (hq.2.2.1 3 h3N) (back_bit q N 3 hq)
        (low_step_one q 3 hLow3) he3)
  obtain ⟨hq2,hLow3,hBack2⟩ := hFour
  have he3 := growing_balance q N 3 hq (by decide) h3N hGrow
  change nextColumns q N 3 + 10 * (carry q 4 + backCarry q N 2) =
    q 3 + q 2 + carry q 3 + backCarry q N 3 at he3
  rw [h3,hq2,hLow3,hBack2] at he3
  obtain ⟨hq3,hLow4,hBack3⟩ := fourteen_after_four
    (q 3) (carry q 4) (backCarry q N 3)
    (hq.2.2.1 3 h3N) (back_bit q N 3 hq)
    (low_step_zero q 3 hLow3) he3
  have hs3 := back_step q N 3 hq h3N
  rw [hBack3,hq3,nine_step (backCarry q N 4) (back_bit q N 4 hq)] at hs3
  have hBack4 : backCarry q N 4 = 1 := hs3.symm
  have hs4 := back_step q N 4 hq h4N
  rw [hBack4] at hs4
  have he4 := growing_balance q N 4 hq (by decide) h4N hGrow
  change nextColumns q N 4 + 10 * (carry q 5 + backCarry q N 3) =
    q 4 + q 3 + carry q 4 + backCarry q N 4 at he4
  rw [hq3,hLow4,hBack3,hBack4] at he4
  have hPhase4 := fifth_phase (nextColumns q N 4) (q 4) (carry q 5)
    (backCarry q N 5) h4 (hq.2.2.1 4 h4N) (back_bit q N 5 hq)
    (low_step_zero q 4 hLow4) hs4 he4
  exact ⟨hq0,hq2,hq3,hLow1,hLow3,hLow4,hBack2,hBack3,hBack4,
    back_bit q N 5 hq,hPhase1,hPhase4⟩

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_growing_e_prefix_ports"

theorem e_prefix_forces_growing_predecessor
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (f e : Nat → Nat) (M L : Nat)
    (hf : Canonical (orbit n (t - 1)) f M)
    (he : Canonical (orbit n t) e L) (hL : 5 ≤ L)
    (hWord : columnSum e L 0 = 3 ∧ columnSum e L 1 = 10 ∧
      columnSum e L 2 = 11 ∧ columnSum e L 3 = 14 ∧
      (columnSum e L 4 = 8 ∨ columnSum e L 4 = 4 ∨
       columnSum e L 4 = 9 ∨ columnSum e L 4 = 6)) :
    8 ≤ M ∧ carry (columnSum f M) M = 1 ∧ L = M + 1 ∧
      (∀ i, i < L → nextColumns (columnSum f M) M i = columnSum e L i) ∧
      (columnSum f M) 0 = 12 ∧ (columnSum f M) 2 = 4 ∧ (columnSum f M) 3 = 9 ∧
      carry (columnSum f M) 1 = 1 ∧ carry (columnSum f M) 3 = 0 ∧ carry (columnSum f M) 4 = 0 ∧
      backCarry (columnSum f M) M 2 = 0 ∧ backCarry (columnSum f M) M 3 = 1 ∧
      backCarry (columnSum f M) M 4 = 1 ∧ backCarry (columnSum f M) M 5 ≤ 1 ∧
      (((columnSum f M) 1 = 7 ∧ carry (columnSum f M) 2 = 0 ∧ backCarry (columnSum f M) M 1 = 0) ∨
       ((columnSum f M) 1 = 16 ∧ carry (columnSum f M) 2 = 1 ∧ backCarry (columnSum f M) M 1 = 1)) ∧
      ((columnSum e L 4 = 8 ∧ (columnSum f M) 4 = 18 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 4 ∧ (columnSum f M) 4 = 14 ∧ carry (columnSum f M) 5 = 1) ∨
       (columnSum e L 4 = 9 ∧ (columnSum f M) 4 = 9 ∧ carry (columnSum f M) 5 = 0 ∧
         backCarry (columnSum f M) M 5 = 1) ∨
       (columnSum e L 4 = 6 ∧ (columnSum f M) 4 = 16 ∧ carry (columnSum f M) 5 = 1)) := by

  have heA : Admissible L (columnSum e L) :=
    NormalizationBridge.canonical_admissible (orbit n t) e L he
  obtain ⟨he0,he1,he2,he3,he4⟩ := hWord
  have hL9 := e_width_nine (columnSum e L) L heA hL he0 he1 he2 he3 he4
  obtain ⟨hFStep,hCStep⟩ := two_step_clocks t ht
  have heNext : Canonical (orbit n ((t - 1) + 1)) e L := by
    rw [hFStep]
    exact he
  obtain ⟨hWidthF,hMapF⟩ := canonical_next_map n (t - 1) f e M L hf heNext
  have hM8 : 8 ≤ M :=
    previous_width_lower (columnSum f M) M L 8 hL9 hWidthF
  have hM5 : 5 ≤ M := Nat.le_trans (by decide : 5 ≤ 8) hM8
  have hM2 : 2 ≤ M := Nat.le_trans (by decide : 2 ≤ 8) hM8
  have hfA : Admissible M (columnSum f M) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) f M hf
  have hOut0 := (hMapF 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hL)).trans he0
  have hOut1 := (hMapF 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hL)).trans he1
  have hOut2 := (hMapF 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hL)).trans he2
  have hOut3 := (hMapF 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hL)).trans he3
  have hOut4 : nextColumns (columnSum f M) M 4 = 8 ∨
      nextColumns (columnSum f M) M 4 = 4 ∨
      nextColumns (columnSum f M) M 4 = 9 ∨
      nextColumns (columnSum f M) M 4 = 6 := by
    rw [hMapF 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hL)]
    exact he4
  have hGrow : carry (columnSum f M) M = 1 := by
    by_cases hZero : carry (columnSum f M) M = 0
    · obtain ⟨hf0,hf1⟩ := nongrowing_three_ten_ports
        (columnSum f M) M hfA hM2 hZero hOut0 hOut1
      obtain ⟨c,H,hc⟩ := canonical_exists (orbit n (t - 2))
        (orbit_positive n hn (t - 2))
      have hfNext : Canonical (orbit n ((t - 2) + 1)) f M := by
        rw [hCStep]
        exact hf
      obtain ⟨hWidthC,hMapC⟩ := canonical_next_map n (t - 2) c f H M hc hfNext
      have hH7 : 7 ≤ H :=
        previous_width_lower (columnSum c H) H M 7 hM8 hWidthC
      have hH2 : 2 ≤ H := Nat.le_trans (by decide : 2 ≤ 7) hH7
      have hcA : Admissible H (columnSum c H) :=
        NormalizationBridge.canonical_admissible (orbit n (t - 2)) c H hc
      have hc0 := (hMapC 0 (Nat.lt_of_lt_of_le (by decide : 0 < 8) hM8)).trans hf0
      have hBound := one_head_second_le_ten (columnSum c H) H hcA hH2 hc0
      rw [hMapC 1 (Nat.lt_of_lt_of_le (by decide : 1 < 8) hM8),hf1] at hBound
      exact False.elim ((by decide : ¬ (15 : Nat) ≤ 10) hBound)
    · exact bit_one (carry (columnSum f M) M)
        (carry_bounded (columnSum f M) M hfA.2.2.1 M (Nat.le_refl M)) hZero
  have hWidth : L = M + 1 := hWidthF.symm.trans (by
    simp only [nextWidth,hGrow,Nat.one_ne_zero,if_false])
  have hPorts := growing_e_prefix_ports (columnSum f M) M hfA hM5 hGrow
    hOut0 hOut1 hOut2 hOut3 hOut4
  rw [hMapF 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hL)] at hPorts
  exact ⟨hM8,hGrow,hWidth,hMapF,hPorts⟩

#eval IO.FS.writeFile "/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers/LAST_COMPLETED_DECLARATION.txt" "after_e_prefix_forces_growing_predecessor"

#print axioms one_head_second_le_ten
#print axioms e_prefix_forces_growing_predecessor
end P196.Direct196Nongrowth.EPrefixForcedGrowing
