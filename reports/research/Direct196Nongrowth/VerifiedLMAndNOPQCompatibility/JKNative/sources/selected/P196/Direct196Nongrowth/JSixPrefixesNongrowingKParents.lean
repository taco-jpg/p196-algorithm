import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Every supplied canonical J prefix in the six surviving cases has a nongrowing,
equal-width SAME K predecessor. The six exact tail correlations and all carry
ports are retained. The t=1 boundary is included. No inverse, rank certificate
or occurrence assertion is imported.
-/

namespace P196.Direct196Nongrowth.JSixPrefixesNongrowingKParents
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

private theorem one_step_clock (t : Nat) (ht : 1 ≤ t) :
    (t - 1) + 1 = t := by
  omega

private theorem scalar_growing_sixteen (x c : Nat)
    (_hc : c = x / 10) (_he : 16 + 10 * c = x + 1) : False := by
  omega

private theorem scalar_sixteen_outer (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 16 + 10 * c = 2 * x + b) :
    x = 8 ∧ c = 0 ∧ b = 0 := by
  omega

private theorem scalar_seventeen_after_eight (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 17 + 10 * c = 2 * x + b) :
    x = 8 ∧ c = 0 ∧ b = 1 := by
  omega

private theorem scalar_fifteen_after_eight (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 15 + 10 * (c + 1) = 2 * x + b) :
    x = 17 ∧ c = 1 ∧ b = 1 := by
  omega

private theorem scalar_zero_after_seventeen (x c b : Nat)
    (_hb : b ≤ 1) (_hc : c = (x + 1) / 10) (_hr : 1 = (x + b) / 10)
    (_he : 10 * (c + 1) = 2 * x + 1 + b) :
    x = 9 ∧ c = 1 ∧ b = 1 := by
  omega

private theorem scalar_nine_after_seventeen (x c b : Nat)
    (_hx : x ≤ 18) (_hb : b ≤ 1) (_hc : c = (x + 1) / 10) (_hr : 1 = (x + b) / 10)
    (_he : 9 + 10 * (c + 1) = 2 * x + 1 + b) :
    x = 14 ∧ c = 1 ∧ b = 0 := by
  omega

private theorem scalar_four_low_tails (u x c b : Nat)
    (hu : u = 2 ∨ u = 11 ∨ u = 7 ∨ u = 16) (_hb : b ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : 1 = (x + b) / 10)
    (_he : u + 10 * (c + 1) = 2 * x + 1 + b) :
    c = 1 ∧
      ((u = 2 ∧ x = 10 ∧ b = 1) ∨
       (u = 11 ∧ x = 15 ∧ b = 0) ∨
       (u = 7 ∧ x = 13 ∧ b = 0) ∨
       (u = 16 ∧ x = 17 ∧ b = 1)) := by
  have hBit : b = 0 ∨ b = 1 := by omega
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hBit with rfl | rfl <;> omega

private theorem scalar_two_high_tails (u x c b : Nat)
    (hu : u = 11 ∨ u = 16) (_hb : b ≤ 1)
    (_hc : c = (x + 1) / 10) (_hr : 0 = (x + b) / 10)
    (_he : u + 10 * c = 2 * x + 1 + b) :
    c = 0 ∧
      ((u = 11 ∧ x = 5 ∧ b = 0) ∨
       (u = 16 ∧ x = 7 ∧ b = 1)) := by
  have hBit : b = 0 ∨ b = 1 := by omega
  rcases hu with rfl | rfl <;> rcases hBit with rfl | rfl <;> omega

private theorem sixteen_forces_nongrowing (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (h0 : nextColumns q N 0 = 16) :
    carry q N = 0 := by
  by_cases hZero : carry q N = 0
  · exact hZero
  · have hGrow := bit_one (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero
    have hEq := next_column_overflow_outer q N hq.1 hGrow
    rw [h0] at hEq
    have hLow : carry q 1 = q 0 / 10 := rfl
    exact False.elim (scalar_growing_sixteen (q 0) (carry q 1) hLow hEq)

private theorem nongrowing_j_six_ports (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N) (hZero : carry q N = 0)
    (h0 : nextColumns q N 0 = 16) (h1 : nextColumns q N 1 = 17)
    (h2 : nextColumns q N 2 = 15)
    (hCases :
      ((nextColumns q N 3 = 0 ∧
        (nextColumns q N 4 = 2 ∨ nextColumns q N 4 = 11 ∨
          nextColumns q N 4 = 7 ∨ nextColumns q N 4 = 16)) ∨
       (nextColumns q N 3 = 9 ∧
        (nextColumns q N 4 = 11 ∨ nextColumns q N 4 = 16)))) :
    q 0 = 8 ∧ q 1 = 8 ∧ q 2 = 17 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧
      backCarry q N 1 = 0 ∧ backCarry q N 2 = 1 ∧ backCarry q N 3 = 1 ∧
      ((nextColumns q N 3 = 0 ∧ q 3 = 9 ∧ backCarry q N 4 = 1 ∧
         carry q 5 = 1 ∧
         ((nextColumns q N 4 = 2 ∧ q 4 = 10 ∧ backCarry q N 5 = 1) ∨
          (nextColumns q N 4 = 11 ∧ q 4 = 15 ∧ backCarry q N 5 = 0) ∨
          (nextColumns q N 4 = 7 ∧ q 4 = 13 ∧ backCarry q N 5 = 0) ∨
          (nextColumns q N 4 = 16 ∧ q 4 = 17 ∧ backCarry q N 5 = 1))) ∨
       (nextColumns q N 3 = 9 ∧ q 3 = 14 ∧ backCarry q N 4 = 0 ∧
         carry q 5 = 0 ∧
         ((nextColumns q N 4 = 11 ∧ q 4 = 5 ∧ backCarry q N 5 = 0) ∨
          (nextColumns q N 4 = 16 ∧ q 4 = 7 ∧ backCarry q N 5 = 1)))) := by
  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N - a) (Nat.sub_le N a)
  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have hDiv0 : carry q 1 = q 0 / 10 := rfl
  have hStep0 := (fringe_carry_equations q N 0 hq (hIndex 0 (by decide))).2
  rw [hBack0] at hStep0
  have hEq0 := fringe_nongrowing_equation q N 0 hq (hIndex 0 (by decide)) hZero
  rw [h0,hBack0,hLow0] at hEq0
  have hEq0' : 16 + 10 * carry q 1 = 2 * q 0 + backCarry q N 1 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq0
  obtain ⟨hQ0,hLow1,hBack1⟩ := scalar_sixteen_outer
    (q 0) (carry q 1) (backCarry q N 1) (hBit 1) hDiv0 hStep0 hEq0'
  have hDiv1 : carry q 2 = q 1 / 10 := by
    rw [carry,hLow1,Nat.add_zero]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  rw [hBack1] at hStep1
  have hEq1 := fringe_nongrowing_equation q N 1 hq (hIndex 1 (by decide)) hZero
  rw [h1,hBack1,hLow1] at hEq1
  have hEq1' : 17 + 10 * carry q 2 = 2 * q 1 + backCarry q N 2 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq1
  obtain ⟨hQ1,hLow2,hBack2⟩ := scalar_seventeen_after_eight
    (q 1) (carry q 2) (backCarry q N 2) (hBit 2) hDiv1 hStep1 hEq1'
  have hDiv2 : carry q 3 = q 2 / 10 := by
    rw [carry,hLow2,Nat.add_zero]
  have hStep2 := (fringe_carry_equations q N 2 hq (hIndex 2 (by decide))).2
  rw [hBack2] at hStep2
  have hEq2 := fringe_nongrowing_equation q N 2 hq (hIndex 2 (by decide)) hZero
  rw [h2,hBack2,hLow2] at hEq2
  have hEq2' : 15 + 10 * (carry q 3 + 1) = 2 * q 2 + backCarry q N 3 := by
    simpa only [Nat.add_zero,Nat.zero_add] using hEq2
  obtain ⟨hQ2,hLow3,hBack3⟩ := scalar_fifteen_after_eight
    (q 2) (carry q 3) (backCarry q N 3) (hBit 3) hDiv2 hStep2 hEq2'
  have hDiv3 : carry q 4 = (q 3 + 1) / 10 := by
    rw [carry,hLow3]
  have hStep3 := (fringe_carry_equations q N 3 hq (hIndex 3 (by decide))).2
  rw [hBack3] at hStep3
  have hEq3 := fringe_nongrowing_equation q N 3 hq (hIndex 3 (by decide)) hZero
  rw [hBack3,hLow3] at hEq3
  rcases hCases with ⟨hOut3,hOut4⟩ | ⟨hOut3,hOut4⟩
  · rw [hOut3] at hEq3
    have hEq3' : 10 * (carry q 4 + 1) = 2 * q 3 + 1 + backCarry q N 4 := by
      simpa only [Nat.zero_add] using hEq3
    obtain ⟨hQ3,hLow4,hBack4⟩ := scalar_zero_after_seventeen
      (q 3) (carry q 4) (backCarry q N 4) (hBit 4) hDiv3 hStep3 hEq3'
    have hDiv4 : carry q 5 = (q 4 + 1) / 10 := by
      rw [carry,hLow4]
    have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
    rw [hBack4] at hStep4
    have hEq4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hZero
    rw [hBack4,hLow4] at hEq4
    obtain ⟨hLow5,hTail⟩ := scalar_four_low_tails
      (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5)
      hOut4 (hBit 5) hDiv4 hStep4 hEq4
    exact ⟨hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hLow4,hBack1,hBack2,hBack3,
      Or.inl ⟨hOut3,hQ3,hBack4,hLow5,hTail⟩⟩
  · rw [hOut3] at hEq3
    obtain ⟨hQ3,hLow4,hBack4⟩ := scalar_nine_after_seventeen
      (q 3) (carry q 4) (backCarry q N 4)
      (hq.2.2.1 3 (hIndex 3 (by decide))) (hBit 4) hDiv3 hStep3 hEq3
    have hDiv4 : carry q 5 = (q 4 + 1) / 10 := by
      rw [carry,hLow4]
    have hStep4 := (fringe_carry_equations q N 4 hq (hIndex 4 (by decide))).2
    rw [hBack4] at hStep4
    have hEq4 := fringe_nongrowing_equation q N 4 hq (hIndex 4 (by decide)) hZero
    rw [hBack4,hLow4] at hEq4
    have hEq4' : nextColumns q N 4 + 10 * carry q 5 =
        2 * q 4 + 1 + backCarry q N 5 := by
      simpa only [Nat.add_zero] using hEq4
    obtain ⟨hLow5,hTail⟩ := scalar_two_high_tails
      (nextColumns q N 4) (q 4) (carry q 5) (backCarry q N 5)
      hOut4 (hBit 5) hDiv4 hStep4 hEq4'
    exact ⟨hQ0,hQ1,hQ2,hLow1,hLow2,hLow3,hLow4,hBack1,hBack2,hBack3,
      Or.inr ⟨hOut3,hQ3,hBack4,hLow5,hTail⟩⟩

theorem j_six_prefixes_nongrowing_k_parents
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (k j : Nat → Nat) (Q J : Nat)
    (hk : Canonical (orbit n (t - 1)) k Q)
    (hj : Canonical (orbit n t) j J) (hJ : 5 ≤ J)
    (hWord : columnSum j J 0 = 16 ∧ columnSum j J 1 = 17 ∧
      columnSum j J 2 = 15 ∧
      ((columnSum j J 3 = 0 ∧
        (columnSum j J 4 = 2 ∨ columnSum j J 4 = 11 ∨
          columnSum j J 4 = 7 ∨ columnSum j J 4 = 16)) ∨
       (columnSum j J 3 = 9 ∧
        (columnSum j J 4 = 11 ∨ columnSum j J 4 = 16)))) :
    5 ≤ Q ∧ carry (columnSum k Q) Q = 0 ∧ Q = J ∧
      nextWidth (columnSum k Q) Q = J ∧
      (∀ a, a < J → nextColumns (columnSum k Q) Q a = columnSum j J a) ∧
      (columnSum k Q) 0 = 8 ∧ (columnSum k Q) 1 = 8 ∧ (columnSum k Q) 2 = 17 ∧
      carry (columnSum k Q) 1 = 0 ∧ carry (columnSum k Q) 2 = 0 ∧ carry (columnSum k Q) 3 = 1 ∧ carry (columnSum k Q) 4 = 1 ∧
      backCarry (columnSum k Q) Q 1 = 0 ∧ backCarry (columnSum k Q) Q 2 = 1 ∧ backCarry (columnSum k Q) Q 3 = 1 ∧
      ((columnSum j J 3 = 0 ∧ (columnSum k Q) 3 = 9 ∧ backCarry (columnSum k Q) Q 4 = 1 ∧
         carry (columnSum k Q) 5 = 1 ∧
         ((columnSum j J 4 = 2 ∧ (columnSum k Q) 4 = 10 ∧ backCarry (columnSum k Q) Q 5 = 1) ∨
          (columnSum j J 4 = 11 ∧ (columnSum k Q) 4 = 15 ∧ backCarry (columnSum k Q) Q 5 = 0) ∨
          (columnSum j J 4 = 7 ∧ (columnSum k Q) 4 = 13 ∧ backCarry (columnSum k Q) Q 5 = 0) ∨
          (columnSum j J 4 = 16 ∧ (columnSum k Q) 4 = 17 ∧ backCarry (columnSum k Q) Q 5 = 1))) ∨
       (columnSum j J 3 = 9 ∧ (columnSum k Q) 3 = 14 ∧ backCarry (columnSum k Q) Q 4 = 0 ∧
         carry (columnSum k Q) 5 = 0 ∧
         ((columnSum j J 4 = 11 ∧ (columnSum k Q) 4 = 5 ∧ backCarry (columnSum k Q) Q 5 = 0) ∨
          (columnSum j J 4 = 16 ∧ (columnSum k Q) 4 = 7 ∧ backCarry (columnSum k Q) Q 5 = 1)))) := by
  have _positiveSeed : 0 < n := hn
  obtain ⟨hJ0,hJ1,hJ2,hJCases⟩ := hWord
  have hjNext : Canonical (orbit n ((t - 1) + 1)) j J := by
    rw [one_step_clock t ht]
    exact hj
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) k j Q J hk hjNext
  have hkA : Admissible Q (columnSum k Q) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) k Q hk
  have hOut0 := (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hJ)).trans hJ0
  have hOut1 := (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hJ)).trans hJ1
  have hOut2 := (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hJ)).trans hJ2
  have hOutCases :
      ((nextColumns (columnSum k Q) Q 3 = 0 ∧
        (nextColumns (columnSum k Q) Q 4 = 2 ∨
          nextColumns (columnSum k Q) Q 4 = 11 ∨
          nextColumns (columnSum k Q) Q 4 = 7 ∨
          nextColumns (columnSum k Q) Q 4 = 16)) ∨
       (nextColumns (columnSum k Q) Q 3 = 9 ∧
        (nextColumns (columnSum k Q) Q 4 = 11 ∨
          nextColumns (columnSum k Q) Q 4 = 16))) := by
    rw [hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hJ),
      hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hJ)]
    exact hJCases
  have hZero := sixteen_forces_nongrowing (columnSum k Q) Q hkA hOut0
  have hQJ : Q = J := by
    simpa only [nextWidth,hZero,if_pos] using hWidth
  have hQ5 : 5 ≤ Q := by
    rw [hQJ]
    exact hJ
  have hPorts := nongrowing_j_six_ports (columnSum k Q) Q hkA hQ5 hZero
    hOut0 hOut1 hOut2 hOutCases
  rw [hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hJ),
    hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hJ)] at hPorts
  exact ⟨hQ5,hZero,hQJ,hWidth,hMap,hPorts⟩

#print axioms j_six_prefixes_nongrowing_k_parents
end P196.Direct196Nongrowth.JSixPrefixesNongrowingKParents
