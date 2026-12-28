import P196.Foundations.LychrelDigitSums
import P196.Agent104P620Witness.ActualPrefix
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate

/-! SOURCE_ONLY_UNCOMPILED. The two saved finite alternatives are excluded
at the SAME actual predecessor age t-1, using the existing numeric rank
transport. Canonical transport then supplies equal widths and the full
D-to-C map. All carry conclusions come from the same predecessor D.
This is a necessary restriction, not an occurrence or global196 claim. -/
namespace P196.Direct196Nongrowth.ForcedGrowingPrefixHasNongrowingPredecessor
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196
open OverflowCarryNormalization SevenColumn SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem clock_succ (t : Nat) (ht : 4 ≤ t) :
    t - 1 + 1 = t := by omega

private theorem age_not_two (t : Nat) (ht : 4 ≤ t) (h : t - 1 ≤ 2) :
    False := by omega

private theorem next_width_room (q : Nat → Nat) (M K : Nat)
    (hM : 6 ≤ M) (hw : nextWidth q M = K) : M ≤ K ∧ 6 ≤ K := by
  unfold nextWidth at hw
  split at hw <;> omega

private theorem prefix_five_fields (q : Nat → Nat) (a b c d e : Nat)
    (h : wordPrefix q 5 = [a,b,c,d,e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  change [q 0,q 1,q 2,q 3,q 4] = [a,b,c,d,e] at h
  obtain ⟨h0,h⟩ := List.cons.inj h
  obtain ⟨h1,h⟩ := List.cons.inj h
  obtain ⟨h2,h⟩ := List.cons.inj h
  obtain ⟨h3,h⟩ := List.cons.inj h
  exact ⟨h0,h1,h2,h3,(List.cons.inj h).1⟩

private theorem rank_two_impossible
    (tree : RankTree) (hrows : CheckedRows tree prefixPredecessors)
    (hwidths : tree.All (fun w _r => w.length = 5 ∧
      EarlierFiveAncestryCuts.shortWidthConflict w = true))
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n (t - 1)) d L)
    (hL : 5 ≤ L)
    (hr : lookup tree (wordPrefix (columnSum d L) 5) = some 2) : False :=
  age_not_two t ht
    (EarlierFiveAncestryCuts.numeric_time_le_rank tree hrows hwidths
      n hn (t - 1) d L 2 hd hL hr)

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hZero : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hZero
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem scalar_zero (x b : Nat) (h : x = x + b) :
    b = 0 := by omega

private theorem scalar_one (x b : Nat) (h : x + 1 = x + b) :
    b = 1 := by omega

theorem forced_growing_prefix_has_nongrowing_predecessor
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d c : Nat → Nat) (L M : Nat)
    (hd : Canonical (orbit n (t - 1)) d L)
    (hc : Canonical (orbit n t) c M) (hL : 6 ≤ L)
    (hWord : wordPrefix (columnSum c M) 5 = [14,2,9,9,14] ∨
      wordPrefix (columnSum c M) 5 = [14,2,9,9,9]) :
    carry (columnSum d L) L = 0 ∧ M = L ∧
    (∀ i, i < M → nextColumns (columnSum d L) L i = columnSum c M i) ∧
    columnSum d L 0 = 7 ∧ columnSum d L 1 = 1 ∧
    columnSum d L 2 = 4 ∧ columnSum d L 3 = 9 ∧
    carry (columnSum d L) 1 = 0 ∧ carry (columnSum d L) 2 = 0 ∧
    carry (columnSum d L) 3 = 0 ∧ carry (columnSum d L) 4 = 0 ∧
    backCarry (columnSum d L) L 1 = 0 ∧ backCarry (columnSum d L) L 2 = 0 ∧
    backCarry (columnSum d L) L 3 = 1 ∧ backCarry (columnSum d L) L 4 = 1 ∧
    ((columnSum c M 4 = 14 ∧ columnSum d L 4 = 17 ∧
        carry (columnSum d L) 5 = 1 ∧ backCarry (columnSum d L) L 5 = 0) ∨
      (columnSum c M 4 = 9 ∧ columnSum d L 4 = 9 ∧
        carry (columnSum d L) 5 = 0 ∧ backCarry (columnSum d L) L 5 = 1) ∨
      (columnSum c M 4 = 9 ∧ columnSum d L 4 = 14 ∧
        carry (columnSum d L) 5 = 1 ∧ backCarry (columnSum d L) L 5 = 1)) := by
  let q : Nat → Nat := columnSum d L
  let k : Nat → Nat := columnSum c M
  have hq : Admissible L q :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) d L hd
  have hL5 : 5 ≤ L := Nat.le_trans (by decide : 5 ≤ 6) hL
  have hcBefore : Canonical (orbit n ((t - 1) + 1)) c M := by
    rw [clock_succ t ht]
    exact hc
  have hcStep : Canonical (step (orbit n (t - 1))) c M := hcBefore
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n (t - 1)) d q L hd
    (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t - 1))) f c (nextWidth q L) M hf hcStep
  obtain ⟨_hLM,hM6⟩ := next_width_room q L M hL hw
  have hMap (i : Nat) (hi : i < M) : nextColumns q L i = k i :=
    (hrep i (by rw [hw]; exact hi)).symm.trans
      (hcols i (by rw [hw]; exact hi))
  have h0M : 0 < M := Nat.lt_of_lt_of_le (by decide : 0 < 6) hM6
  have h1M : 1 < M := Nat.lt_of_lt_of_le (by decide : 1 < 6) hM6
  have h2M : 2 < M := Nat.lt_of_lt_of_le (by decide : 2 < 6) hM6
  have h3M : 3 < M := Nat.lt_of_lt_of_le (by decide : 3 < 6) hM6
  have h4M : 4 < M := Nat.lt_of_lt_of_le (by decide : 4 < 6) hM6
  have h0L : 0 < L := Nat.lt_of_lt_of_le (by decide : 0 < 6) hL
  have h1L : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 6) hL
  have h2L : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 6) hL
  have h3L : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  have h4L : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 6) hL
  have hPrefix : wordPrefix (nextColumns q L) 5 = wordPrefix k 5 := by
    change [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
      nextColumns q L 3,nextColumns q L 4] = [k 0,k 1,k 2,k 3,k 4]
    rw [hMap 0 h0M,hMap 1 h1M,hMap 2 h2M,hMap 3 h3M,hMap 4 h4M]
  have hMem : wordPrefix q 5 ∈ prefixPredecessors (wordPrefix k 5) := by
    rw [← hPrefix]
    exact actual_mem_prefixPredecessors q L 5 hq (by decide) hL5
  have hSelected :
      (wordPrefix q 5 = [7,1,4,9,17] ∧ wordPrefix k 5 = [14,2,9,9,14]) ∨
      (wordPrefix q 5 = [7,1,4,9,9] ∧ wordPrefix k 5 = [14,2,9,9,9]) ∨
      (wordPrefix q 5 = [7,1,4,9,14] ∧ wordPrefix k 5 = [14,2,9,9,9]) := by
    rcases hWord with hFourteen | hNine
    · change wordPrefix k 5 = [14,2,9,9,14] at hFourteen
      rw [hFourteen] at hMem
      change wordPrefix q 5 ∈
        prefixPredecessors ForcedGrowingPrefixPredecessorCertificate.rootFourteen at hMem
      rw [ForcedGrowingPrefixPredecessorCertificate.exact_fourteen_predecessors] at hMem
      have hCases : wordPrefix q 5 = [7,1,4,9,17] ∨
          wordPrefix q 5 = ForcedGrowingPrefixPredecessorCertificate.finiteFourteen := by
        simpa only [List.mem_cons,List.mem_singleton] using hMem
      rcases hCases with hSurvives | hFinite
      · exact Or.inl ⟨hSurvives,hFourteen⟩
      · have hr : lookup ForcedGrowingPrefixPredecessorCertificate.rankTree
            (wordPrefix q 5) = some 2 := by
          rw [hFinite]
          exact ForcedGrowingPrefixPredecessorCertificate.finite_ranks.1
        exact False.elim (rank_two_impossible
          ForcedGrowingPrefixPredecessorCertificate.rankTree
          ForcedGrowingPrefixPredecessorCertificate.checked_rows
          ForcedGrowingPrefixPredecessorCertificate.checked_widths
          n t hn ht d L hd hL5 hr)
    · change wordPrefix k 5 = [14,2,9,9,9] at hNine
      rw [hNine] at hMem
      change wordPrefix q 5 ∈
        prefixPredecessors ForcedGrowingPrefixPredecessorCertificate.rootNine at hMem
      rw [ForcedGrowingPrefixPredecessorCertificate.exact_nine_predecessors] at hMem
      have hCases : wordPrefix q 5 = [7,1,4,9,9] ∨
          wordPrefix q 5 = [7,1,4,9,14] ∨
          wordPrefix q 5 = ForcedGrowingPrefixPredecessorCertificate.finiteNine := by
        simpa only [List.mem_cons,List.mem_singleton] using hMem
      rcases hCases with hNineParent | hFourteenParent | hFinite
      · exact Or.inr (Or.inl ⟨hNineParent,hNine⟩)
      · exact Or.inr (Or.inr ⟨hFourteenParent,hNine⟩)
      · have hr : lookup ForcedGrowingPrefixPredecessorCertificate.rankTree
            (wordPrefix q 5) = some 2 := by
          rw [hFinite]
          exact ForcedGrowingPrefixPredecessorCertificate.finite_ranks.2
        exact False.elim (rank_two_impossible
          ForcedGrowingPrefixPredecessorCertificate.rankTree
          ForcedGrowingPrefixPredecessorCertificate.checked_rows
          ForcedGrowingPrefixPredecessorCertificate.checked_widths
          n t hn ht d L hd hL5 hr)
  have hFields : q 0 = 7 ∧ q 1 = 1 ∧ q 2 = 4 ∧ q 3 = 9 ∧
      k 0 = 14 ∧ k 1 = 2 ∧ k 2 = 9 ∧ k 3 = 9 ∧
      ((k 4 = 14 ∧ q 4 = 17) ∨ (k 4 = 9 ∧ q 4 = 9) ∨
        (k 4 = 9 ∧ q 4 = 14)) := by
    rcases hSelected with ⟨hD,hC⟩ | ⟨hD,hC⟩ | ⟨hD,hC⟩
    · obtain ⟨hd0,hd1,hd2,hd3,hd4⟩ := prefix_five_fields q 7 1 4 9 17 hD
      obtain ⟨hc0,hc1,hc2,hc3,hc4⟩ := prefix_five_fields k 14 2 9 9 14 hC
      exact ⟨hd0,hd1,hd2,hd3,hc0,hc1,hc2,hc3,Or.inl ⟨hc4,hd4⟩⟩
    · obtain ⟨hd0,hd1,hd2,hd3,hd4⟩ := prefix_five_fields q 7 1 4 9 9 hD
      obtain ⟨hc0,hc1,hc2,hc3,hc4⟩ := prefix_five_fields k 14 2 9 9 9 hC
      exact ⟨hd0,hd1,hd2,hd3,hc0,hc1,hc2,hc3,Or.inr (Or.inl ⟨hc4,hd4⟩)⟩
    · obtain ⟨hd0,hd1,hd2,hd3,hd4⟩ := prefix_five_fields q 7 1 4 9 14 hD
      obtain ⟨hc0,hc1,hc2,hc3,hc4⟩ := prefix_five_fields k 14 2 9 9 9 hC
      exact ⟨hd0,hd1,hd2,hd3,hc0,hc1,hc2,hc3,Or.inr (Or.inr ⟨hc4,hd4⟩)⟩
  obtain ⟨hq0,hq1,hq2,hq3,hk0,hk1,hk2,hk3,hLast⟩ := hFields
  have hZero : carry q L = 0 :=
    NormalizationBridge.outer_small_no_overflow q L hq (by rw [hq0]; decide)
  have hWidth : M = L := hw.symm.trans (by simp [nextWidth,hZero])
  have hLow0 : carry q 0 = 0 := rfl
  have hLow1 : carry q 1 = 0 := by simp [carry,hq0]
  have hLow2 : carry q 2 = 0 := by simp [carry,hq1,hLow1]
  have hLow3 : carry q 3 = 0 := by simp [carry,hq2,hLow2]
  have hLow4 : carry q 4 = 0 := by simp [carry,hq3,hLow3]
  have hBack0 : backCarry q L 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have he0 := nongrowing_balance q L 0 hq h0L hZero
  change nextColumns q L 0 + 10 * (carry q 1 + backCarry q L 0) =
    2 * q 0 + carry q 0 + backCarry q L 1 at he0
  rw [hMap 0 h0M,hk0,hq0,hLow1,hLow0,hBack0] at he0
  have hBack1 := scalar_zero 14 (backCarry q L 1) he0
  have he1 := nongrowing_balance q L 1 hq h1L hZero
  change nextColumns q L 1 + 10 * (carry q 2 + backCarry q L 1) =
    2 * q 1 + carry q 1 + backCarry q L 2 at he1
  rw [hMap 1 h1M,hk1,hq1,hLow2,hLow1,hBack1] at he1
  have hBack2 := scalar_zero 2 (backCarry q L 2) he1
  have he2 := nongrowing_balance q L 2 hq h2L hZero
  change nextColumns q L 2 + 10 * (carry q 3 + backCarry q L 2) =
    2 * q 2 + carry q 2 + backCarry q L 3 at he2
  rw [hMap 2 h2M,hk2,hq2,hLow3,hLow2,hBack2] at he2
  have hBack3 := scalar_one 8 (backCarry q L 3) he2
  have he3 := nongrowing_balance q L 3 hq h3L hZero
  change nextColumns q L 3 + 10 * (carry q 4 + backCarry q L 3) =
    2 * q 3 + carry q 3 + backCarry q L 4 at he3
  rw [hMap 3 h3M,hk3,hq3,hLow4,hLow3,hBack3] at he3
  have hBack4 := scalar_one 18 (backCarry q L 4) he3
  have hLastPorts :
      (k 4 = 14 ∧ q 4 = 17 ∧ carry q 5 = 1 ∧ backCarry q L 5 = 0) ∨
      (k 4 = 9 ∧ q 4 = 9 ∧ carry q 5 = 0 ∧ backCarry q L 5 = 1) ∨
      (k 4 = 9 ∧ q 4 = 14 ∧ carry q 5 = 1 ∧ backCarry q L 5 = 1) := by
    have he4 := nongrowing_balance q L 4 hq h4L hZero
    change nextColumns q L 4 + 10 * (carry q 5 + backCarry q L 4) =
      2 * q 4 + carry q 4 + backCarry q L 5 at he4
    rcases hLast with ⟨hk4,hq4⟩ | ⟨hk4,hq4⟩ | ⟨hk4,hq4⟩
    · have hLow5 : carry q 5 = 1 := by simp [carry,hq4,hLow4]
      rw [hMap 4 h4M,hk4,hq4,hLow5,hLow4,hBack4] at he4
      exact Or.inl ⟨hk4,hq4,hLow5,scalar_zero 34 (backCarry q L 5) he4⟩
    · have hLow5 : carry q 5 = 0 := by simp [carry,hq4,hLow4]
      rw [hMap 4 h4M,hk4,hq4,hLow5,hLow4,hBack4] at he4
      exact Or.inr (Or.inl ⟨hk4,hq4,hLow5,scalar_one 18 (backCarry q L 5) he4⟩)
    · have hLow5 : carry q 5 = 1 := by simp [carry,hq4,hLow4]
      rw [hMap 4 h4M,hk4,hq4,hLow5,hLow4,hBack4] at he4
      exact Or.inr (Or.inr ⟨hk4,hq4,hLow5,scalar_one 28 (backCarry q L 5) he4⟩)
  exact ⟨hZero,hWidth,hMap,hq0,hq1,hq2,hq3,
    hLow1,hLow2,hLow3,hLow4,hBack1,hBack2,hBack3,hBack4,hLastPorts⟩

#print axioms forced_growing_prefix_has_nongrowing_predecessor
end P196.Direct196Nongrowth.ForcedGrowingPrefixHasNongrowingPredecessor
