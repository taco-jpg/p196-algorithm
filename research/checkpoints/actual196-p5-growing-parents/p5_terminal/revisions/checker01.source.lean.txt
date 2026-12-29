import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Exact finite-depth obstruction for the actual decimal pair dynamics.
No admissible one-step output begins [1,16,2]. Every output beginning
[3,12,5] is nongrowing and has the same complete source beginning [1,16,2],
with the exact low and reflected carry profile. Consequently no positive
numeric orbit has prefix [3,12,5] at age at least2. No inverse enumeration,
rank certificate, or occurrence in the196 orbit is assumed. -/
namespace P196.Direct196Nongrowth.ThreeTwelveFiveObstruction
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem fringe_carries (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (i+1) = (q i + carry q i) / 10 ∧
      backCarry q N i = (q i + backCarry q N (i+1)) / 10 := by
  have hIndex : N-1-i = N-(i+1) := by omega
  simpa only [backCarry, hIndex] using
    folded_carry_transition q N i hi hq.2.2.2.1

private theorem nongrowing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) (hZero : carry q N = 0) :
    nextColumns q N i + 10 * (carry q (i+1) + backCarry q N i) =
      2 * q i + carry q i + backCarry q N (i+1) := by
  have hIndex : N-1-i = N-(i+1) := by omega
  simpa only [backCarry, hIndex] using
    next_column_no_overflow q N i hi hq.2.2.2.1 hZero

private theorem growing_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi0 : 0 < i) (hi : i < N)
    (hGrow : carry q N = 1) :
    nextColumns q N i + 10 * (carry q (i+1) + backCarry q N (i-1)) =
      q i + q (i-1) + carry q i + backCarry q N i := by
  have hIndex : N-(i-1) = N-i+1 := by omega
  simpa only [backCarry, hIndex] using
    next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hGrow

private theorem scalar_g0 (x c b : Nat) (_hx : x ≤ 18) (_hc : c ≤ 1)
    (_hb : b ≤ 1) (_he : 3 + 10*c = x+1) (_hr : 1 = (x+b)/10) :
    x=12 ∧ c=1 := by omega

private theorem scalar_g1 (x c b d : Nat) (_hx : x ≤ 18) (hc : c ≤ 1)
    (hb : b ≤ 1) (_hd : d ≤ 1)
    (_he : 12 + 10*(c+1) = x+12+1+b)
    (_hl : c = (x+1)/10) (_hr : b = (x+d)/10) :
    x=18 ∧ c=1 ∧ b=1 := by
  have hC : c=0 ∨ c=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  rcases hC with rfl | rfl <;> rcases hB with rfl | rfl <;> omega

private theorem scalar_g2_impossible (x c b : Nat) (_hx : x ≤ 18)
    (hc : c ≤ 1) (_hb : b ≤ 1)
    (_he : 5 + 10*(c+1) = x+18+1+b) (_hl : c = (x+1)/10) : False := by
  have hC : c=0 ∨ c=1 := by omega
  rcases hC with rfl | rfl <;> omega

private theorem scalar_n0 (x c b : Nat) (_hx : x ≤ 18)
    (hc : c ≤ 1) (hb : b ≤ 1)
    (_he : 3+10*c = 2*x+b) (_hl : c=x/10) (_hr : 0=(x+b)/10) :
    x=1 ∧ c=0 ∧ b=1 := by
  have hC : c=0 ∨ c=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  rcases hC with rfl | rfl <;> rcases hB with rfl | rfl <;> omega

private theorem scalar_n1 (x c b : Nat) (_hx : x ≤ 18)
    (hc : c ≤ 1) (hb : b ≤ 1)
    (_he : 12+10*(c+1) = 2*x+b) (_hl : c=x/10) (_hr : 1=(x+b)/10) :
    x=16 ∧ c=1 ∧ b=0 := by
  have hC : c=0 ∨ c=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  rcases hC with rfl | rfl <;> rcases hB with rfl | rfl <;> omega

private theorem scalar_n2 (x c b : Nat) (_hx : x ≤ 18)
    (hc : c ≤ 1) (hb : b ≤ 1)
    (_he : 5+10*c = 2*x+1+b) (_hl : c=(x+1)/10) (_hr : 0=(x+b)/10) :
    x=2 ∧ c=0 ∧ b=0 := by
  have hC : c=0 ∨ c=1 := by omega
  have hB : b=0 ∨ b=1 := by omega
  rcases hC with rfl | rfl <;> rcases hB with rfl | rfl <;> omega

/-- With overflowing outer output1, the delayed high digit is at most1,
so the following folded coefficient is at most10. -/
theorem overflow_outer_one_second_le_ten (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 2 ≤ N) (hGrow : carry q N = 1)
    (h0 : nextColumns q N 0 = 1) : nextColumns q N 1 ≤ 10 := by
  have hOuter := next_column_overflow_outer q N hq.1 hGrow
  have hC1 := carry_bounded q N hq.2.2.1 1 (by omega)
  have hPositive := hq.2.1
  have hQ0 : q 0 = 10 := by omega
  have hB1 := carry_bounded q N hq.2.2.1 (N-1) (Nat.sub_le N 1)
  have hDelay := folded_delay_update q N 0 hq.1 hq.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero, hQ0] at hDelay
  have hDelayBound : extended q N (N-1) ≤ 1 := by omega
  have hEmission := folded_emission_overflow q N 1 (by omega) hGrow
  omega

/-- The complete actual one-step image excludes the prefix [1,16,2]. -/
theorem no_output_prefix_one_sixteen_two (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) :
    ¬ Prefix (nextColumns q N) (nextWidth q N) 1 16 2 := by
  intro hWord
  have hN4 := input_width_ge_four q N 1 16 2 hq hWord (by decide) (by decide)
  have hBound := carry_bounded q N hq.2.2.1 N (Nat.le_refl N)
  by_cases hZero : carry q N=0
  · have hOuter := no_overflow_outer_ge_two q N hq hZero
    have h0 := hWord.2.1
    omega
  · have hGrow : carry q N=1 := by omega
    have hUpper := overflow_outer_one_second_le_ten q N hq (by omega) hGrow hWord.2.1
    have h1 := hWord.2.2.1
    omega

/-- Both possible terminal carries are checked. Every actual output
prefix [3,12,5] has this exact nongrowing full-source carry profile. -/
theorem prefix_three_twelve_five_inverse (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q)
    (hWord : Prefix (nextColumns q N) (nextWidth q N) 3 12 5) :
    carry q N=0 ∧ Prefix q N 1 16 2 ∧
      carry q 1=0 ∧ carry q 2=1 ∧ carry q 3=0 ∧
      backCarry q N 1=1 ∧ backCarry q N 2=0 ∧ backCarry q N 3=0 := by
  have hN4 := input_width_ge_four q N 3 12 5 hq hWord (by decide) (by decide)
  have hi (i : Nat) (h : i < 3) : i < N := by omega
  have hqB (i : Nat) (h : i < 3) : q i ≤ 18 := hq.2.2.1 i (hi i h)
  have hcB (i : Nat) (h : i ≤ 3) : carry q i ≤ 1 :=
    carry_bounded q N hq.2.2.1 i (by omega)
  have hbB (i : Nat) : backCarry q N i ≤ 1 := backCarry_bounded q N i hq.2.2.1
  have hc0 : carry q 0=0 := rfl
  have h0 := hWord.2.1
  have h1 := hWord.2.2.1
  have h2 := hWord.2.2.2
  have hZero : carry q N=0 := by
    by_cases hz : carry q N=0
    · exact hz
    · have hBound := carry_bounded q N hq.2.2.1 N (Nat.le_refl N)
      have hGrow : carry q N=1 := by omega
      have hb0 : backCarry q N 0=1 := by
        simpa only [backCarry,Nat.sub_zero] using hGrow
      have r0 := fringe_carries q N 0 hq (hi 0 (by decide))
      have r1 := fringe_carries q N 1 hq (hi 1 (by decide))
      have r2 := fringe_carries q N 2 hq (hi 2 (by decide))
      have e0 := next_column_overflow_outer q N hq.1 hGrow
      have e1 := growing_equation q N 1 hq (by decide) (hi 1 (by decide)) hGrow
      have e2 := growing_equation q N 2 hq (by decide) (hi 2 (by decide)) hGrow
      simp only [h0,hb0,hc0,Nat.add_zero,Nat.zero_add] at e0 r0
      obtain ⟨q0,c1⟩ := scalar_g0 (q 0) (carry q 1) (backCarry q N 1)
        (hqB 0 (by decide)) (hcB 1 (by decide)) (hbB 1) e0 r0.2
      simp only [h1,q0,c1,hb0,Nat.add_zero,Nat.zero_add] at e1 r1
      obtain ⟨q1,c2,b1⟩ := scalar_g1 (q 1) (carry q 2)
        (backCarry q N 1) (backCarry q N 2)
        (hqB 1 (by decide)) (hcB 2 (by decide)) (hbB 1) (hbB 2) e1 r1.1 r1.2
      simp only [h2,q1,c2,b1,Nat.add_zero,Nat.zero_add] at e2 r2
      exact False.elim (scalar_g2_impossible (q 2) (carry q 3) (backCarry q N 2)
        (hqB 2 (by decide)) (hcB 3 (by decide)) (hbB 2) e2 r2.1)
  have hb0 : backCarry q N 0=0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  have r0 := fringe_carries q N 0 hq (hi 0 (by decide))
  have r1 := fringe_carries q N 1 hq (hi 1 (by decide))
  have r2 := fringe_carries q N 2 hq (hi 2 (by decide))
  have e0 := nongrowing_equation q N 0 hq (hi 0 (by decide)) hZero
  have e1 := nongrowing_equation q N 1 hq (hi 1 (by decide)) hZero
  have e2 := nongrowing_equation q N 2 hq (hi 2 (by decide)) hZero
  simp only [h0,hb0,hc0,Nat.add_zero,Nat.zero_add] at e0 r0
  obtain ⟨q0,c1,b1⟩ := scalar_n0 (q 0) (carry q 1) (backCarry q N 1)
    (hqB 0 (by decide)) (hcB 1 (by decide)) (hbB 1) e0 r0.1 r0.2
  simp only [h1,c1,b1,Nat.add_zero,Nat.zero_add] at e1 r1
  obtain ⟨q1,c2,b2⟩ := scalar_n1 (q 1) (carry q 2) (backCarry q N 2)
    (hqB 1 (by decide)) (hcB 2 (by decide)) (hbB 2) e1 r1.1 r1.2
  simp only [h2,c2,b2,Nat.add_zero,Nat.zero_add] at e2 r2
  obtain ⟨q2,c3,b3⟩ := scalar_n2 (q 2) (carry q 3) (backCarry q N 3)
    (hqB 2 (by decide)) (hcB 3 (by decide)) (hbB 3) e2 r2.1 r2.2
  exact ⟨hZero,⟨by omega,q0,q1,q2⟩,c1,c2,c3,b1,b2,b3⟩

/-- No finite admissible pair word reaches [3,12,5] after two steps. -/
theorem no_two_step_prefix_three_twelve_five (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) :
    ¬ Prefix (iterPairs q N 2).2 (iterPairs q N 2).1 3 12 5 := by
  intro hWord
  have hNext := NormalizationBridge.admissible_next q N hq
  have hInverse := prefix_three_twelve_five_inverse
    (nextColumns q N) (nextWidth q N) hNext hWord
  exact no_output_prefix_one_sixteen_two q N hq hInverse.2.1

private theorem numeric_two_step_no_three_twelve_five
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n 2) d L) :
    ¬ Prefix (columnSum d L) L 3 12 5 := by
  obtain ⟨e,W,he⟩ := canonical_exists n hn
  let q := columnSum e W
  have hq : Admissible W q :=
    NormalizationBridge.canonical_admissible n e W he
  obtain ⟨f,hf,hRep⟩ := iterPairs_representation n e q W 2 he (fun _ _ => rfl)
  intro hWord
  exact no_two_step_prefix_three_twelve_five q W hq
    ((represented_prefix_iff (orbit n 2) f d (iterPairs q W 2).2
      (iterPairs q W 2).1 L 3 12 5 hf hd hRep).mpr hWord)

/-- At every age t>=2, the supplied canonical row of a positive-seed
orbit excludes [3,12,5]; its width and digit witness are not reselected. -/
theorem numeric_after_two_no_three_twelve_five
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ Prefix (columnSum d L) L 3 12 5 := by
  have hClock : t-2+2=t := by omega
  have hOrbit := LychrelCertificates.orbit_add n (t-2) 2
  rw [hClock] at hOrbit
  have hCanonical : Canonical (orbit (orbit n (t-2)) 2) d L := by
    rw [← hOrbit]
    exact hd
  exact numeric_two_step_no_three_twelve_five
    (orbit n (t-2)) (orbit_positive n hn _) d L hCanonical

#print axioms overflow_outer_one_second_le_ten
#print axioms no_output_prefix_one_sixteen_two
#print axioms prefix_three_twelve_five_inverse
#print axioms no_two_step_prefix_three_twelve_five
#print axioms numeric_after_two_no_three_twelve_five
end P196.Direct196Nongrowth.ThreeTwelveFiveObstruction
