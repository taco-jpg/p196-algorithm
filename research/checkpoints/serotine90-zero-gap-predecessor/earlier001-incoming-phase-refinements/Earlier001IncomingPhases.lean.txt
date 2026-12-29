import P196.Direct196Nongrowth.GrowingMatchedOffset
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Incoming-phase refinements connected to the four earlier001 U prefixes.
The existing full14 matched-offset theorem is invoked directly at offset2.
No inverse enumeration, rank computation, or occurrence assertion is used.
The positive-age [1,3,13] obstruction excludes only the nongrowing incoming
phase of [2,7,7]; the four complete earlier001 U branches are not eliminated.
The exact supplied predecessor and current canonical rows are retained.
-/ 
namespace P196.Direct196Nongrowth.Earlier001IncomingPhases

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem scalar_outer (a c b k : Nat)
    (ha : a ≤ 18) (hc : c ≤ 1) (hb : b ≤ 1)
    (hk : k = 1 ∨ k = 2) (ha0 : 0 < a)
    (ho : k + 10*c = a + 1) (hr : 1 = (a+b)/10) :
    a = k+9 ∧ c = 1 := by
  rcases hk with hk | hk <;> omega

private theorem scalar_third_bound (x d b r : Nat)
    (hd : d ≤ 9) (hb : b ≤ 1) (hr : r ≤ 1)
    (he : x + 10*b = d + (2+9*b) + r) : x ≤ 12 := by
  omega

private theorem scalar_seven_zero (a c b : Nat)
    (ha : a ≤ 18) (hc : c ≤ 1) (hb : b ≤ 1)
    (hl : c = a/10) (hr : 0 = (a+b)/10)
    (he : 7 + 10*c = 2*a+b) :
    a = 3 ∧ c = 0 ∧ b = 1 := by
  omega

private theorem scalar_seven_one (a c b : Nat)
    (ha : a ≤ 18) (hc : c ≤ 1) (hb : b ≤ 1)
    (hl : c = a/10) (hr : 1 = (a+b)/10)
    (he : 7 + 10*(c+1) = 2*a+b) :
    a = 13 ∧ c = 1 ∧ b = 1 := by
  omega

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hn : b ≠ 0) :
    b = 1 := by omega

private theorem high_tail (z : Nat) (hz : z = 14 ∨ z = 17) :
    2 ≠ z ∧ 4 ≠ z ∧ 12 < z := by
  rcases hz with hz | hz <;> omega

private theorem one_clock (t : Nat) (ht : 1 ≤ t) :
    t-1+1 = t := by omega

private theorem two_clock (t : Nat) (ht : 2 ≤ t) :
    1 ≤ t ∧ 1 ≤ t-1 := by omega

private theorem canonical_step_map
    (n t : Nat) (ht : 1 ≤ t) (a u : Nat → Nat) (N L : Nat)
    (ha : Canonical (orbit n (t-1)) a N)
    (hu : Canonical (orbit n t) u L) :
    nextWidth (columnSum a N) N = L ∧
    ∀ i, i < L →
      nextColumns (columnSum a N) N i = columnSum u L i := by
  let q := columnSum a N
  obtain ⟨e, he, hm⟩ := representation_next (orbit n (t-1)) a q N ha
    (fun _ _ => rfl)
  have he' : Canonical (orbit (orbit n (t-1)) 1) e (nextWidth q N) := he
  have hTime : orbit (orbit n (t-1)) 1 = orbit n t := by
    rw [← LychrelCertificates.orbit_add, one_clock t ht]
  rw [hTime] at he'
  obtain ⟨hWidth, hSame⟩ := canonical_columns_agree
    (orbit n t) e u (nextWidth q N) L he' hu
  refine ⟨hWidth, ?_⟩
  intro i hi
  have hi' : i < nextWidth q N := by simpa only [hWidth] using hi
  exact (hm i hi').symm.trans (hSame i hi')

theorem physical_small_head_plus_two_third_le_twelve
    (q : Nat → Nat) (N k : Nat)
    (hq : Admissible N q) (hN : 3 ≤ N)
    (hGrow : carry q N = 1) (hk : k = 1 ∨ k = 2)
    (h0 : nextColumns q N 0 = k)
    (h1 : nextColumns q N 1 = k+2) :
    nextColumns q N 2 ≤ 12 := by
  have hOne : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 3) hN
  have hTwo : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 3) hN
  have hOuter := next_column_overflow_outer q N hq.1 hGrow
  have hLow1 := carry_bounded q N hq.2.2.1 1 (Nat.le_of_lt hOne)
  have hBack1 := carry_bounded q N hq.2.2.1 (N-1) (Nat.sub_le _ _)
  have hRef := (folded_carry_transition q N 0 hq.1 hq.2.2.2.1).2
  have hRef0 : 1 = (q 0 + carry q (N-1))/10 := by
    simpa only [Nat.sub_zero, hGrow] using hRef
  have hOuter0 : k + 10*carry q 1 = q 0+1 := by
    simpa only [h0] using hOuter
  obtain ⟨hBase, hLow⟩ := scalar_outer
    (q 0) (carry q 1) (carry q (N-1)) k
    (hq.2.2.1 0 hq.1) hLow1 hBack1 hk hq.2.1 hOuter0 hRef0
  have hMatched := GrowingMatchedOffset.physical_matched_growing_offset
    q N 1 k 2 1 hq ⟨by decide, hOne⟩ hGrow
    (by simpa only [Nat.reduceSub, Nat.reduceMul] using hBase)
    hLow
    (by simpa only [backCarry, Nat.reduceSub, Nat.sub_zero] using hGrow)
    h1 ⟨by decide, by decide⟩
  have hBalance := growth_identity q N 2 hq hGrow (by decide) hTwo
  change nextColumns q N 2 + 10*backCarry q N 1 =
    output q 2 + q 1 + backCarry q N 2 at hBalance
  rw [hMatched.1] at hBalance
  exact scalar_third_bound
    (nextColumns q N 2) (output q 2) (backCarry q N 1) (backCarry q N 2)
    (output_bounded q 2) (backCarry_bounded q N 1 hq.2.2.1)
    (backCarry_bounded q N 2 hq.2.2.1) hBalance


theorem no_output_prefix_one_three_thirteen
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) :
    ¬ Prefix (nextColumns q N) (nextWidth q N) 1 3 13 := by
  intro hp
  have hN := input_width_ge_four q N 1 3 13 hq hp (by decide) (by decide)
  have hBit := carry_bounded q N hq.2.2.1 N (Nat.le_refl _)
  by_cases hZero : carry q N = 0
  · have hOuter := no_overflow_outer_ge_two q N hq hZero
    have hBad : 2 ≤ 1 := by simpa only [hp.2.1] using hOuter
    exact (by decide : ¬ 2 ≤ 1) hBad
  · have hGrow := bit_one (carry q N) hBit hZero
    have hBound := physical_small_head_plus_two_third_le_twelve q N 1 hq
      (Nat.le_trans (by decide : 3 ≤ 4) hN) hGrow (Or.inl rfl)
      hp.2.1 hp.2.2.1
    have hBad : 13 ≤ 12 := by simpa only [hp.2.2.2] using hBound
    exact (by decide : ¬ 13 ≤ 12) hBad


theorem nongrowing_two_seven_seven_inverse
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q)
    (hZero : carry q N = 0)
    (hp : Prefix (nextColumns q N) (nextWidth q N) 2 7 7) :
    Prefix q N 1 3 13 := by
  have hN : 3 ≤ N := by
    simpa only [nextWidth, hZero, if_true] using hp.1
  have hOne : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 3) hN
  have hTwo : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 3) hN
  have hFirst := even_no_overflow_inverse q N 0 1 hq hq.1 hZero
    rfl (by simpa only [Nat.sub_zero] using hZero) hp.2.1
  have hC1 : carry q 1 = 0 := hFirst.2.1
  have hB1 : carry q (N-1) = 0 := by
    simpa only [Nat.sub_zero] using hFirst.2.2
  have hLow1 : carry q 2 = q 1 / 10 := by
    have he : carry q 2 = (q 1 + carry q 1)/10 := rfl
    simpa only [hC1, Nat.add_zero] using he
  have hRef1 : 0 = (q 1 + carry q (N-2))/10 := by
    simpa only [hB1, Nat.reduceAdd] using back_equation q N 1 hq hOne
  have hEq1 : 7 + 10*carry q 2 = 2*q 1 + carry q (N-2) := by
    simpa only [hp.2.2.1, hC1, hB1, Nat.sub_sub, Nat.reduceAdd,
      Nat.add_zero, Nat.zero_add] using
      next_column_no_overflow q N 1 hOne hq.2.2.2.1 hZero
  obtain ⟨hQ1, hC2, hB2⟩ := scalar_seven_zero
    (q 1) (carry q 2) (carry q (N-2))
    (hq.2.2.1 1 hOne) (carry_bounded q N hq.2.2.1 2 (Nat.le_of_lt hTwo))
    (carry_bounded q N hq.2.2.1 (N-2) (Nat.sub_le _ _))
    hLow1 hRef1 hEq1
  have hLow2 : carry q 3 = q 2 / 10 := by
    have he : carry q 3 = (q 2 + carry q 2)/10 := rfl
    simpa only [hC2, Nat.add_zero] using he
  have hRef2 : 1 = (q 2 + carry q (N-3))/10 := by
    simpa only [hB2, Nat.reduceAdd] using back_equation q N 2 hq hTwo
  have hEq2 : 7 + 10*(carry q 3+1) = 2*q 2 + carry q (N-3) := by
    simpa only [hp.2.2.2, hC2, hB2, Nat.sub_sub, Nat.reduceAdd,
      Nat.add_zero, Nat.zero_add] using
      next_column_no_overflow q N 2 hTwo hq.2.2.2.1 hZero
  have hThird := scalar_seven_one
    (q 2) (carry q 3) (carry q (N-3))
    (hq.2.2.1 2 hTwo) (carry_bounded q N hq.2.2.1 3 hN)
    (carry_bounded q N hq.2.2.1 (N-3) (Nat.sub_le _ _))
    hLow2 hRef2 hEq2
  exact ⟨hN, hFirst.1, hQ1, hThird.1⟩


theorem numeric_after_one_no_one_three_thirteen
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (u : Nat → Nat) (L : Nat) (hu : Canonical (orbit n t) u L) :
    ¬ Prefix (columnSum u L) L 1 3 13 := by
  obtain ⟨a, N, ha⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  obtain ⟨hWidth, hMap⟩ := canonical_step_map n t ht a u N L ha hu
  have hTransport := prefix_transport
    (nextColumns (columnSum a N) N) (columnSum u L)
    (nextWidth (columnSum a N) N) L 1 3 13 hWidth
    (fun i hi => hMap i (by simpa only [hWidth] using hi))
  intro hp
  exact no_output_prefix_one_three_thirteen (columnSum a N) N
    (NormalizationBridge.canonical_admissible _ _ _ ha) (hTransport.mpr hp)


theorem canonical_two_seven_seven_incoming_growth
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (a u : Nat → Nat) (N L : Nat)
    (ha : Canonical (orbit n (t-1)) a N)
    (hu : Canonical (orbit n t) u L)
    (hWord : Prefix (columnSum u L) L 2 7 7) :
    carry (columnSum a N) N = 1 ∧ L = N+1 ∧
    nextWidth (columnSum a N) N = L ∧
    ∀ i, i < L →
      nextColumns (columnSum a N) N i = columnSum u L i := by
  let q := columnSum a N
  have hq : Admissible N q := NormalizationBridge.canonical_admissible _ _ _ ha
  have hClock := two_clock t ht
  obtain ⟨hWidth, hMap⟩ := canonical_step_map n t hClock.1 a u N L ha hu
  have hTransport := prefix_transport (nextColumns q N) (columnSum u L)
    (nextWidth q N) L 2 7 7 hWidth
    (fun i hi => hMap i (by simpa only [hWidth] using hi))
  have hNonzero : carry q N ≠ 0 := by
    intro hZero
    have hPrev := nongrowing_two_seven_seven_inverse q N hq hZero
      (hTransport.mpr hWord)
    exact numeric_after_one_no_one_three_thirteen n (t-1) hn hClock.2 a N ha hPrev
  have hGrow := bit_one (carry q N)
    (carry_bounded q N hq.2.2.1 N (Nat.le_refl _)) hNonzero
  have hSize : N+1 = L := by
    simpa only [nextWidth, hGrow, Nat.one_ne_zero, if_false] using hWidth
  exact ⟨hGrow, hSize.symm, hWidth, hMap⟩


theorem canonical_two_four_high_incoming_nongrowth
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (a u : Nat → Nat) (N L : Nat)
    (ha : Canonical (orbit n (t-1)) a N)
    (hu : Canonical (orbit n t) u L)
    (z : Nat) (hz : z = 14 ∨ z = 17)
    (hWord : Prefix (columnSum u L) L 2 4 z) :
    carry (columnSum a N) N = 0 ∧ L = N ∧
    nextWidth (columnSum a N) N = L ∧
    ∀ i, i < L →
      nextColumns (columnSum a N) N i = columnSum u L i := by
  have _positiveSeed : 0 < n := hn
  let q := columnSum a N
  have hq : Admissible N q := NormalizationBridge.canonical_admissible _ _ _ ha
  obtain ⟨hWidth, hMap⟩ := canonical_step_map n t ht a u N L ha hu
  have hTransport := prefix_transport (nextColumns q N) (columnSum u L)
    (nextWidth q N) L 2 4 z hWidth
    (fun i hi => hMap i (by simpa only [hWidth] using hi))
  have hRaw := hTransport.mpr hWord
  have hTail := high_tail z hz
  have hN := input_width_ge_four q N 2 4 z hq hRaw hTail.1 hTail.2.1
  have hZero : carry q N = 0 := by
    by_cases hZero : carry q N = 0
    · exact hZero
    · have hGrow := bit_one (carry q N)
        (carry_bounded q N hq.2.2.1 N (Nat.le_refl _)) hZero
      have hBound := physical_small_head_plus_two_third_le_twelve q N 2 hq
        (Nat.le_trans (by decide : 3 ≤ 4) hN) hGrow (Or.inr rfl)
        hRaw.2.1 hRaw.2.2.1
      have hZ : z ≤ 12 := by simpa only [hRaw.2.2.2] using hBound
      exact False.elim ((Nat.not_lt_of_ge hZ) hTail.2.2)
  have hSize : N = L := by
    simpa only [nextWidth, hZero, if_true] using hWidth
  exact ⟨hZero, hSize.symm, hWidth, hMap⟩

#print axioms physical_small_head_plus_two_third_le_twelve
#print axioms no_output_prefix_one_three_thirteen
#print axioms nongrowing_two_seven_seven_inverse
#print axioms numeric_after_one_no_one_three_thirteen
#print axioms canonical_two_seven_seven_incoming_growth
#print axioms canonical_two_four_high_incoming_nongrowth

end P196.Direct196Nongrowth.Earlier001IncomingPhases
