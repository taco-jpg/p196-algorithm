import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
The two H prefixes [15,11,9,13,5/14] force a nongrowing SAME I predecessor,
respectively [7,15,14,6,2/7], with complete correlated carry ports.
The numeric age-one boundary and both supplied canonical witnesses are retained.
No prefix inverse, finite-rank certificate or occurrence assertion is imported.
-/

namespace P196.Direct196Nongrowth.HTwoPrefixesNongrowingIParents
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false

private theorem fringe_carry_equations (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) :
    carry q (i+1)=(q i+carry q i)/10 ∧
      backCarry q N i=(q i+backCarry q N (i+1))/10 := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    folded_carry_transition q N i hi hq.2.2.2.1

private theorem fringe_nongrowing_equation (q : Nat→Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i<N) (hZero : carry q N=0) :
    nextColumns q N i+10*(carry q (i+1)+backCarry q N i) =
      2*q i+carry q i+backCarry q N (i+1) := by
  have hIndex : N-1-i=N-(i+1) := by omega
  simpa only [backCarry,hIndex] using
    next_column_no_overflow q N i hi hq.2.2.2.1 hZero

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

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega

private theorem scalar_growing_fifteen (x c : Nat)
    (hc : c = x / 10) (he : 15 + 10 * c = x + 1) : False := by
  omega

private theorem scalar_fifteen_outer (x c b : Nat)
    (hb : b ≤ 1) (hc : c = x / 10) (hr : 0 = (x + b) / 10)
    (he : 15 + 10 * c = 2 * x + b) :
    x = 7 ∧ c = 0 ∧ b = 1 := by
  omega

private theorem fifteen_forces_nongrowing (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (h0 : nextColumns q N 0 = 15) :
    carry q N = 0 := by
  by_cases hZero : carry q N = 0
  · exact hZero
  · have hGrow := bit_one (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero
    have hEq := next_column_overflow_outer q N hq.1 hGrow
    rw [h0] at hEq
    have hLow : carry q 1 = q 0 / 10 := rfl
    exact False.elim (scalar_growing_fifteen (q 0) (carry q 1) hLow hEq)

private theorem one_step_clock (t : Nat) (ht : 1 ≤ t) :
    (t - 1) + 1 = t := by
  omega

private theorem scalar_eleven_after_seven (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 11 + 10 * (c + 1) = 2 * x + b) :
    x = 15 ∧ c = 1 ∧ b = 1 := by
  omega

private theorem scalar_nine_after_fifteen (x c b : Nat)
    (hx : x ≤ 18)
    (_hb : b ≤ 1) (_hc : c = (x + 1) / 10) (_hr : 1 = (x + b) / 10)
    (_he : 9 + 10 * (c + 1) = 2 * x + 1 + b) :
    x = 14 ∧ c = 1 ∧ b = 0 := by
  omega

private theorem omitted_scalar_bound_counterexample :
    (0 : Nat) ≤ 1 ∧ 2 = (19 + 1) / 10 ∧ 1 = (19 + 0) / 10 ∧
      9 + 10 * (2 + 1) = 2 * 19 + 1 + 0 ∧
      ¬ (19 = 14 ∧ (2 : Nat) = 1 ∧ (0 : Nat) = 0) := by
  decide

private theorem scalar_thirteen_after_fourteen (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = (x + 1) / 10) (_hr : 0 = (x + b) / 10)
    (_he : 13 + 10 * c = 2 * x + 1 + b) :
    x = 6 ∧ c = 0 ∧ b = 0 := by
  omega

private theorem scalar_five_or_fourteen_tail (u x c b : Nat)
    (hu : u = 5 ∨ u = 14) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : u + 10 * c = 2 * x + b) :
    c = 0 ∧ ((u = 5 ∧ x = 2 ∧ b = 1) ∨
      (u = 14 ∧ x = 7 ∧ b = 0)) := by
  rcases hu with rfl | rfl <;> omega

private theorem h_short_width (J : Nat) (_hJ : 5 ≤ J) (_hNot : ¬ 9 ≤ J) :
    J = 5 ∨ J = 6 ∨ J = 7 ∨ J = 8 := by
  omega

private theorem h_tail_distinct (u : Nat) (hu : u = 5 ∨ u = 14) :
    u ≠ 15 ∧ u ≠ 11 ∧ u ≠ 9 ∧ u ≠ 13 := by
  rcases hu with rfl | rfl <;> decide

private theorem h_width_nine (q : Nat → Nat) (J : Nat)
    (hq : Admissible J q) (hJ : 5 ≤ J)
    (h0 : q 0 = 15) (h1 : q 1 = 11) (h2 : q 2 = 9)
    (h3 : q 3 = 13) (h4 : q 4 = 5 ∨ q 4 = 14) :
    9 ≤ J := by
  by_cases hEnough : 9 ≤ J
  · exact hEnough
  · have hTail := h_tail_distinct (q 4) h4
    rcases h_short_width J hJ hEnough with rfl | rfl | rfl | rfl
    · have hs : q 0 = q 4 := hq.2.2.2.1 0 (by decide : 0 < 5)
      exact False.elim (hTail.1 (hs.symm.trans h0))
    · have hs : q 1 = q 4 := hq.2.2.2.1 1 (by decide : 1 < 6)
      exact False.elim (hTail.2.1 (hs.symm.trans h1))
    · have hs : q 2 = q 4 := hq.2.2.2.1 2 (by decide : 2 < 7)
      exact False.elim (hTail.2.2.1 (hs.symm.trans h2))
    · have hs : q 3 = q 4 := hq.2.2.2.1 3 (by decide : 3 < 8)
      exact False.elim (hTail.2.2.2 (hs.symm.trans h3))

private theorem exactly_nine (Q : Nat) (_hQ : 9 ≤ Q) (_hNot : ¬ 10 ≤ Q) :
    Q = 9 := by
  omega

private theorem correlated_center_width_ten
    (q r : Nat → Nat) (Q : Nat)
    (hq : Admissible Q q) (hr : Admissible Q r) (hQ : 9 ≤ Q)
    (hTail : (r 4 = 5 ∧ q 4 = 2) ∨ (r 4 = 14 ∧ q 4 = 7)) :
    10 ≤ Q := by
  by_cases hEnough : 10 ≤ Q
  · exact hEnough
  · have hNine := exactly_nine Q hQ hEnough
    subst Q
    rcases hTail with ⟨hR,_⟩ | ⟨_,hQ4⟩
    · have he := hr.2.2.2.2 4 (by decide : 4 < 9) (by decide : 4 = 9-1-4)
      rw [hR] at he
      exact False.elim ((by decide : ¬ (5 : Nat) % 2 = 0) he)
    · have he := hq.2.2.2.2 4 (by decide : 4 < 9) (by decide : 4 = 9-1-4)
      rw [hQ4] at he
      exact False.elim ((by decide : ¬ (7 : Nat) % 2 = 0) he)

private theorem nongrowing_h_two_ports (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 15) (h1 : nextColumns q N 1 = 11)
    (h2 : nextColumns q N 2 = 9) (h3 : nextColumns q N 3 = 13)
    (h4 : nextColumns q N 4 = 5 ∨ nextColumns q N 4 = 14) :
    q 0 = 7 ∧ q 1 = 15 ∧ q 2 = 14 ∧ q 3 = 6 ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
      carry q 4 = 0 ∧ carry q 5 = 0 ∧
      backCarry q N 1 = 1 ∧ backCarry q N 2 = 1 ∧
      backCarry q N 3 = 0 ∧ backCarry q N 4 = 0 ∧
      ((nextColumns q N 4 = 5 ∧ q 4 = 2 ∧ backCarry q N 5 = 1) ∨
       (nextColumns q N 4 = 14 ∧ q 4 = 7 ∧ backCarry q N 5 = 0)) := by
  have hIndex (i : Nat) (hi : i < 5) : i < N :=
    Nat.lt_of_lt_of_le hi hN
  have hBit (i : Nat) : backCarry q N i ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - i) (Nat.sub_le N i)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hDiv0 : carry q 1 = q 0 / 10 := rfl
  have hStep0 := (fringe_carry_equations q N 0 hq (hIndex 0 (by decide))).2
  rw [hBack0] at hStep0
  have hEq0 := fringe_nongrowing_equation q N 0 hq (hIndex 0 (by decide)) hZero
  rw [h0,hBack0,hLow0] at hEq0
  have hEq0' : 15 + 10 * carry q 1 = 2 * q 0 + backCarry q N 1 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq0
  obtain ⟨hQ0,hLow1,hBack1⟩ := scalar_fifteen_outer
    (q 0) (carry q 1) (backCarry q N 1) (hBit 1) hDiv0 hStep0 hEq0'
  have hDiv1 : carry q 2 = q 1 / 10 := by
    rw [carry,hLow1,Nat.add_zero]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  rw [hBack1] at hStep1
  have hEq1 := fringe_nongrowing_equation q N 1 hq (hIndex 1 (by decide)) hZero
  rw [h1,hBack1,hLow1] at hEq1
  have hEq1' : 11 + 10 * (carry q 2 + 1) = 2 * q 1 + backCarry q N 2 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq1
  obtain ⟨hQ1,hLow2,hBack2⟩ := scalar_eleven_after_seven
    (q 1) (carry q 2) (backCarry q N 2) (hBit 2) hDiv1 hStep1 hEq1'
  have hDiv2 : carry q 3 = (q 2 + 1) / 10 := by
    rw [carry,hLow2]
  have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
  rw [hBack2] at hStep2
  have hEq2 := fringe_nongrowing_equation q N 2 hq (hIndex 2 (by decide)) hZero
  rw [h2,hBack2,hLow2] at hEq2
  have hEq2' : 9 + 10 * (carry q 3 + 1) = 2 * q 2 + 1 + backCarry q N 3 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq2
  obtain ⟨hQ2,hLow3,hBack3⟩ := scalar_nine_after_fifteen
    (q 2) (carry q 3) (backCarry q N 3)
      (hq.2.2.1 2 (hIndex 2 (by decide))) (hBit 3) hDiv2 hStep2 hEq2'
  have hDiv3 : carry q 4 = (q 3 + 1) / 10 := by
    rw [carry,hLow3]
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  rw [hBack3] at hStep3
  have hEq3 := fringe_nongrowing_equation q N 3 hq (hIndex 3 (by decide)) hZero
  rw [h3,hBack3,hLow3] at hEq3
  have hEq3' : 13 + 10 * carry q 4 = 2 * q 3 + 1 + backCarry q N 4 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq3
  obtain ⟨hQ3,hLow4,hBack4⟩ := scalar_thirteen_after_fourteen
    (q 3) (carry q 4) (backCarry q N 4) (hBit 4) hDiv3 hStep3 hEq3'
  have hDiv4 : carry q 5 = q 4 / 10 := by
    rw [carry,hLow4,Nat.add_zero]
  have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
  rw [hBack4] at hStep4
  have hEq4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hZero
  rw [hBack4,hLow4] at hEq4
  have hEq4' : nextColumns q N 4 + 10 * carry q 5 = 2 * q 4 + backCarry q N 5 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq4
  obtain ⟨hLow5,hTail⟩ := scalar_five_or_fourteen_tail
    (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5)
    h4 (hBit 5) hDiv4 hStep4 hEq4'
  exact ⟨hQ0,hQ1,hQ2,hQ3,hLow1,hLow2,hLow3,hLow4,hLow5,
    hBack1,hBack2,hBack3,hBack4,hTail⟩

theorem h_two_prefixes_nongrowing_i_parents
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (i h : Nat → Nat) (Q J : Nat)
    (hi : Canonical (orbit n (t - 1)) i Q)
    (hh : Canonical (orbit n t) h J) (hJ : 5 ≤ J)
    (hWord : columnSum h J 0 = 15 ∧ columnSum h J 1 = 11 ∧
      columnSum h J 2 = 9 ∧ columnSum h J 3 = 13 ∧
      (columnSum h J 4 = 5 ∨ columnSum h J 4 = 14)) :
    10 ≤ J ∧ 10 ≤ Q ∧ carry (columnSum i Q) Q = 0 ∧ Q = J ∧
      (∀ k, k < J → nextColumns (columnSum i Q) Q k = columnSum h J k) ∧
      (columnSum i Q) 0 = 7 ∧ (columnSum i Q) 1 = 15 ∧ (columnSum i Q) 2 = 14 ∧ (columnSum i Q) 3 = 6 ∧
      carry (columnSum i Q) 1 = 0 ∧ carry (columnSum i Q) 2 = 1 ∧ carry (columnSum i Q) 3 = 1 ∧
      carry (columnSum i Q) 4 = 0 ∧ carry (columnSum i Q) 5 = 0 ∧
      backCarry (columnSum i Q) Q 1 = 1 ∧ backCarry (columnSum i Q) Q 2 = 1 ∧
      backCarry (columnSum i Q) Q 3 = 0 ∧ backCarry (columnSum i Q) Q 4 = 0 ∧
      ((columnSum h J 4 = 5 ∧ (columnSum i Q) 4 = 2 ∧ backCarry (columnSum i Q) Q 5 = 1) ∨
       (columnSum h J 4 = 14 ∧ (columnSum i Q) 4 = 7 ∧ backCarry (columnSum i Q) Q 5 = 0)) := by
  have _positiveSeed : 0 < n := hn
  obtain ⟨hH0,hH1,hH2,hH3,hHTail⟩ := hWord
  have hhA : Admissible J (columnSum h J) :=
    NormalizationBridge.canonical_admissible (orbit n t) h J hh
  have hJ9 := h_width_nine (columnSum h J) J hhA hJ hH0 hH1 hH2 hH3 hHTail
  have hhNext : Canonical (orbit n ((t - 1) + 1)) h J := by
    rw [one_step_clock t ht]
    exact hh
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) i h Q J hi hhNext
  have hiA : Admissible Q (columnSum i Q) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) i Q hi
  have hOut0 := (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hJ)).trans hH0
  have hOut1 := (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hJ)).trans hH1
  have hOut2 := (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hJ)).trans hH2
  have hOut3 := (hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hJ)).trans hH3
  have hOut4 : nextColumns (columnSum i Q) Q 4 = 5 ∨
      nextColumns (columnSum i Q) Q 4 = 14 := by
    rw [hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hJ)]
    exact hHTail
  have hZero := fifteen_forces_nongrowing (columnSum i Q) Q hiA hOut0
  have hQJ : Q = J := by
    simpa only [nextWidth,hZero,if_pos] using hWidth
  have hQ5 : 5 ≤ Q := by
    rw [hQJ]
    exact hJ
  have hQ9 : 9 ≤ Q := by
    rw [hQJ]
    exact hJ9
  obtain ⟨hI0,hI1,hI2,hI3,hLow1,hLow2,hLow3,hLow4,hLow5,
    hBack1,hBack2,hBack3,hBack4,hTail⟩ :=
      nongrowing_h_two_ports (columnSum i Q) Q hiA hQ5 hZero
        hOut0 hOut1 hOut2 hOut3 hOut4
  rw [hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hJ)] at hTail
  have hhAtQ : Admissible Q (columnSum h J) := by
    rw [hQJ]
    exact hhA
  have hCenterTail :
      (columnSum h J 4 = 5 ∧ columnSum i Q 4 = 2) ∨
      (columnSum h J 4 = 14 ∧ columnSum i Q 4 = 7) :=
    hTail.elim (fun z => Or.inl ⟨z.1,z.2.1⟩)
      (fun z => Or.inr ⟨z.1,z.2.1⟩)
  have hQ10 := correlated_center_width_ten
    (columnSum i Q) (columnSum h J) Q hiA hhAtQ hQ9 hCenterTail
  have hJ10 : 10 ≤ J := by
    rw [← hQJ]
    exact hQ10
  exact ⟨hJ10,hQ10,hZero,hQJ,hMap,hI0,hI1,hI2,hI3,
    hLow1,hLow2,hLow3,hLow4,hLow5,hBack1,hBack2,hBack3,hBack4,hTail⟩

#print axioms h_two_prefixes_nongrowing_i_parents
end P196.Direct196Nongrowth.HTwoPrefixesNongrowingIParents
