import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Incoming growth for an actual row beginning [5,4,15] at age at least3.
This concerns the transition into that row, independently of its outgoing
terminal carry. Existing PrefixObstruction one-six delayed-digit and
outer-two bounds are reused without reproof. No finite inverse or rank
certificate is used.
-/
namespace P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction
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

private theorem one_step_clock (t : Nat) (ht : 1 ≤ t) :
    (t - 1) + 1 = t := by
  omega

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hne : b ≠ 0) :
    b = 1 := by omega


private theorem scalar_odd_zero_inlet (x a c b : Nat)
    (_hx : x≤18) (hc : c≤1) (hb : b≤1)
    (_hLow : c=(x+0)/10) (_hBack : 0=(x+b)/10)
    (_hEq : (2*a+1)+10*(c+0)=2*x+0+b) :
    x=a ∧ c=0 ∧ b=1 := by
  have hC : c=0 ∨ c=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  rcases hC with rfl | rfl <;> rcases hB with rfl | rfl <;> omega

private theorem scalar_four_after_two (x c b : Nat)
    (_hx : x≤18) (hc : c≤1) (hb : b≤1)
    (_hLow : c=(x+0)/10) (_hBack : 1=(x+b)/10)
    (_hEq : 4+10*(c+1)=2*x+0+b) :
    x=12 ∧ c=1 ∧ b=0 := by
  have hC : c=0 ∨ c=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  rcases hC with rfl | rfl <;> rcases hB with rfl | rfl <;> omega

private theorem scalar_fifteen_after_twelve (x c b : Nat)
    (_hx : x≤18) (hc : c≤1) (hb : b≤1)
    (_hLow : c=(x+1)/10) (_hBack : 0=(x+b)/10)
    (_hEq : 15+10*(c+0)=2*x+1+b) :
    x=7 ∧ c=0 ∧ b=0 := by
  have hC : c=0 ∨ c=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  rcases hC with rfl | rfl <;> rcases hB with rfl | rfl <;> omega

private theorem two_step_clock (t : Nat) (ht : 2≤t) :
    t-2+2=t := by omega

private theorem previous_age_two (t : Nat) (ht : 3≤t) :
    2≤t-1 := by omega

private theorem growing_width_lower (Q P : Nat)
    (hP : 5≤P) (hQP : Q+1=P) : 4≤Q := by omega

theorem no_output_prefix_one_six_three (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) :
    ¬ Prefix (nextColumns q N) (nextWidth q N) 1 6 3 := by
  intro hWord
  have hN4 := input_width_ge_four q N 1 6 3 hq hWord (by decide) (by decide)
  by_cases hZero : carry q N=0
  · have hOuter := no_overflow_outer_ge_two q N hq hZero
    rw [hWord.2.1] at hOuter
    exact (by decide : ¬ (2≤1)) hOuter
  · have hBound := carry_bounded q N hq.2.2.1 N (Nat.le_refl N)
    have hGrow : carry q N=1 := bit_one (carry q N) hBound hZero
    have hDelay :=
      (overflow_one_six_forces_large_delay q N hq
        (Nat.le_trans (by decide : 3≤4) hN4) hGrow hWord.2.1 hWord.2.2.1).2.2
    have hEmission := folded_emission_overflow q N 2
      (Nat.lt_of_lt_of_le (by decide : 2<4) hN4) hGrow
    have hLower : 4≤nextColumns q N 2 := by
      rw [hEmission]
      exact Nat.le_trans hDelay (Nat.le_add_left _ _)
    rw [hWord.2.2.2] at hLower
    exact (by decide : ¬ (4≤3)) hLower

private theorem prefix_two_twelve_seven_inverse (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q)
    (hWord : Prefix (nextColumns q N) (nextWidth q N) 2 12 7) :
    carry q N=0 ∧ Prefix q N 1 6 3 := by
  have hN4 := input_width_ge_four q N 2 12 7 hq hWord (by decide) (by decide)
  have hZero : carry q N=0 := by
    by_cases hz : carry q N=0
    · exact hz
    · have hBound := carry_bounded q N hq.2.2.1 N (Nat.le_refl N)
      have hGrow : carry q N=1 := bit_one (carry q N) hBound hz
      have hUpper := overflow_outer_two_second_le_eleven q N hq
        (Nat.le_trans (by decide : 2≤4) hN4) hGrow hWord.2.1
      rw [hWord.2.2.1] at hUpper
      exact False.elim ((by decide : ¬ (12≤11)) hUpper)
  have hEven0 := even_no_overflow_inverse q N 0 1 hq hq.1 hZero rfl
    (by simpa only [Nat.sub_zero] using hZero) hWord.2.1
  have hEven1 := even_no_overflow_inverse q N 1 6 hq
    (Nat.lt_of_lt_of_le (by decide : 1<4) hN4) hZero hEven0.2.1
    (by simpa only [Nat.sub_zero] using hEven0.2.2) hWord.2.2.1
  have hLow2 : carry q 2=0 := hEven1.2.1
  have hBack2 : backCarry q N 2=0 := by
    simpa only [backCarry,Nat.sub_sub] using hEven1.2.2
  have hIndex2 : 2<N := Nat.lt_of_lt_of_le (by decide : 2<4) hN4
  obtain ⟨hLowEq,hBackEq⟩ := fringe_carry_equations q N 2 hq hIndex2
  have hEmission := fringe_nongrowing_equation q N 2 hq hIndex2 hZero
  rw [hLow2] at hLowEq
  rw [hBack2] at hBackEq
  rw [hWord.2.2.2,hLow2,hBack2] at hEmission
  obtain ⟨hQ2,_hLow3,_hBack3⟩ :=
    scalar_odd_zero_inlet (q 2) 3 (carry q 3) (backCarry q N 3)
      (hq.2.2.1 2 hIndex2)
      (carry_bounded q N hq.2.2.1 3 (Nat.le_trans (by decide : 3≤4) hN4))
      (carry_bounded q N hq.2.2.1 (N-3) (Nat.sub_le N 3))
      hLowEq hBackEq hEmission
  exact ⟨hZero,Nat.le_trans (by decide : 3≤4) hN4,hEven0.1,hEven1.1,hQ2⟩

private theorem no_two_step_prefix_two_twelve_seven (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) :
    ¬ Prefix (iterPairs q N 2).2 (iterPairs q N 2).1 2 12 7 := by
  intro hWord
  have hNext := NormalizationBridge.admissible_next q N hq
  have hInverse := prefix_two_twelve_seven_inverse
    (nextColumns q N) (nextWidth q N) hNext hWord
  exact no_output_prefix_one_six_three q N hq hInverse.2

private theorem numeric_two_step_no_two_twelve_seven
    (n : Nat) (hn : 0<n) (d : Nat→Nat) (L : Nat)
    (hd : Canonical (orbit n 2) d L) :
    ¬ Prefix (columnSum d L) L 2 12 7 := by
  obtain ⟨e,W,he⟩ := canonical_exists n hn
  let q := columnSum e W
  have hq : Admissible W q :=
    NormalizationBridge.canonical_admissible n e W he
  obtain ⟨f,hf,hRep⟩ := iterPairs_representation n e q W 2 he (fun _ _ => rfl)
  intro hWord
  exact no_two_step_prefix_two_twelve_seven q W hq
    ((represented_prefix_iff (orbit n 2) f d (iterPairs q W 2).2
      (iterPairs q W 2).1 L 2 12 7 hf hd hRep).mpr hWord)

theorem numeric_after_two_no_two_twelve_seven
    (n t : Nat) (hn : 0<n) (ht : 2≤t)
    (d : Nat→Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ Prefix (columnSum d L) L 2 12 7 := by
  have hOrbit := LychrelCertificates.orbit_add n (t-2) 2
  rw [two_step_clock t ht] at hOrbit
  have hCanonical : Canonical (orbit (orbit n (t-2)) 2) d L := by
    rw [← hOrbit]
    exact hd
  exact numeric_two_step_no_two_twelve_seven
    (orbit n (t-2)) (orbit_positive n hn _) d L hCanonical

theorem nongrowing_five_four_fifteen_inverse (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) (hZero : carry q N=0)
    (hWord : Prefix (nextColumns q N) (nextWidth q N) 5 4 15) :
    Prefix q N 2 12 7 ∧
      carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=0 ∧
      backCarry q N 1=1 ∧ backCarry q N 2=0 ∧ backCarry q N 3=0 := by
  have hN4 := input_width_ge_four q N 5 4 15 hq hWord (by decide) (by decide)
  have hIndex (i : Nat) (hi : i<3) : i<N :=
    Nat.lt_of_lt_of_le hi (Nat.le_trans (by decide : 3≤4) hN4)
  have hLow (i : Nat) (hi : i≤3) : carry q i≤1 :=
    carry_bounded q N hq.2.2.1 i
      (Nat.le_trans hi (Nat.le_trans (by decide : 3≤4) hN4))
  have hBack (i : Nat) : backCarry q N i≤1 :=
    carry_bounded q N hq.2.2.1 (N-i) (Nat.sub_le N i)
  have hLow0 : carry q 0=0 := rfl
  have hBack0 : backCarry q N 0=0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  obtain ⟨hc0,hb0⟩ := fringe_carry_equations q N 0 hq (hIndex 0 (by decide))
  have he0 := fringe_nongrowing_equation q N 0 hq (hIndex 0 (by decide)) hZero
  rw [hLow0] at hc0
  rw [hBack0] at hb0
  rw [hWord.2.1,hLow0,hBack0] at he0
  obtain ⟨hQ0,hLow1,hBack1⟩ := scalar_odd_zero_inlet
    (q 0) 2 (carry q 1) (backCarry q N 1)
    (hq.2.2.1 0 (hIndex 0 (by decide))) (hLow 1 (by decide)) (hBack 1)
    hc0 hb0 he0
  obtain ⟨hc1,hb1⟩ := fringe_carry_equations q N 1 hq (hIndex 1 (by decide))
  have he1 := fringe_nongrowing_equation q N 1 hq (hIndex 1 (by decide)) hZero
  rw [hLow1] at hc1
  rw [hBack1] at hb1
  rw [hWord.2.2.1,hLow1,hBack1] at he1
  obtain ⟨hQ1,hLow2,hBack2⟩ := scalar_four_after_two
    (q 1) (carry q 2) (backCarry q N 2)
    (hq.2.2.1 1 (hIndex 1 (by decide))) (hLow 2 (by decide)) (hBack 2)
    hc1 hb1 he1
  obtain ⟨hc2,hb2⟩ := fringe_carry_equations q N 2 hq (hIndex 2 (by decide))
  have he2 := fringe_nongrowing_equation q N 2 hq (hIndex 2 (by decide)) hZero
  rw [hLow2] at hc2
  rw [hBack2] at hb2
  rw [hWord.2.2.2,hLow2,hBack2] at he2
  obtain ⟨hQ2,hLow3,hBack3⟩ := scalar_fifteen_after_twelve
    (q 2) (carry q 3) (backCarry q N 3)
    (hq.2.2.1 2 (hIndex 2 (by decide))) (hLow 3 (by decide)) (hBack 3)
    hc2 hb2 he2
  exact ⟨⟨Nat.le_trans (by decide : 3≤4) hN4,hQ0,hQ1,hQ2⟩,
    hLow1,hLow2,hLow3,hBack1,hBack2,hBack3⟩

theorem five_four_fifteen_incoming_growing
    (n t : Nat) (hn : 0<n) (ht : 3≤t)
    (q p : Nat→Nat) (Q P : Nat)
    (hq : Canonical (orbit n (t-1)) q Q)
    (hp : Canonical (orbit n t) p P) (hP : 3≤P)
    (hWord : columnSum p P 0=5 ∧ columnSum p P 1=4 ∧ columnSum p P 2=15) :
    5≤P ∧ 4≤Q ∧ carry (columnSum q Q) Q=1 ∧ P=Q+1 ∧
      nextWidth (columnSum q Q) Q=P ∧
      (∀ i, i<P → nextColumns (columnSum q Q) Q i=columnSum p P i) := by
  obtain ⟨h0,h1,h2⟩ := hWord
  have hpA : Admissible P (columnSum p P) :=
    NormalizationBridge.canonical_admissible (orbit n t) p P hp
  have hP5 := prefix_width_ge_five (columnSum p P) P 5 4 15 hpA
    ⟨hP,h0,h1,h2⟩ (by decide) (by decide)
  have hpNext : Canonical (orbit n ((t-1)+1)) p P := by
    rw [one_step_clock t (Nat.le_trans (by decide : 1≤3) ht)]
    exact hp
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t-1) q p Q P hq hpNext
  have hqA : Admissible Q (columnSum q Q) :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) q Q hq
  have hIndex (i : Nat) (hi : i<3) : i<P := Nat.lt_of_lt_of_le hi hP
  have hRawWord :
      Prefix (nextColumns (columnSum q Q) Q)
        (nextWidth (columnSum q Q) Q) 5 4 15 := by
    refine ⟨?_,(hMap 0 (hIndex 0 (by decide))).trans h0,
      (hMap 1 (hIndex 1 (by decide))).trans h1,
      (hMap 2 (hIndex 2 (by decide))).trans h2⟩
    rw [hWidth]
    exact hP
  have hGrow : carry (columnSum q Q) Q=1 := by
    by_cases hZero : carry (columnSum q Q) Q=0
    · have hInverse := nongrowing_five_four_fifteen_inverse
        (columnSum q Q) Q hqA hZero hRawWord
      have hNoPrefix := numeric_after_two_no_two_twelve_seven
        n (t-1) hn (previous_age_two t ht) q Q hq
      exact False.elim (hNoPrefix hInverse.1)
    · exact bit_one (carry (columnSum q Q) Q)
        (carry_bounded (columnSum q Q) Q hqA.2.2.1 Q (Nat.le_refl Q)) hZero
  have hQP : Q+1=P := by
    simpa only [nextWidth,hGrow,Nat.one_ne_zero,if_false] using hWidth
  exact ⟨hP5,growing_width_lower Q P hP5 hQP,hGrow,hQP.symm,hWidth,hMap⟩

#print axioms no_output_prefix_one_six_three
#print axioms numeric_after_two_no_two_twelve_seven
#print axioms nongrowing_five_four_fifteen_inverse
#print axioms five_four_fifteen_incoming_growing
end P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing
