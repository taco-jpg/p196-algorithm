import P196.Direct196Nongrowth.KFourPositiveContinuationCore

/-! Pull the existing E1=1 first B-nine departure back through the SAME
growing X edge and the two retained nongrowing Z/Y edges. This is an
interior restriction, not a claim that any initial Z/Y arm is impossible.
SOURCE_ONLY_UNCOMPILED. -/
namespace Direct196Nongrowth.KFourUnitFourPositiveInteriorCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore

set_option autoImplicit false
set_option Elab.async false

structure IncomingNineCut (A : Nat → Nat) (V i : Nat) : Prop where
  low : carry A i = 1
  back : backCarry A V i = 0
  previous : A (i - 1) = 9

private theorem backward (A : Nat → Nat) (V i : Nat)
    (ha : Admissible V A) (hi : i < V) :
    backCarry A V i = (A i + backCarry A V (i + 1)) / 10 := by
  have h := (folded_carry_transition A V i hi ha.2.2.2.1).2
  have idx : V - (i + 1) = V - 1 - i := by omega
  simpa only [backCarry, idx] using h

private theorem previous_back (A : Nat → Nat) (V i : Nat)
    (ha : Admissible V A) (hi0 : 0 < i) (hi : i < V)
    (hs : IncomingNineCut A V i) : backCarry A V (i - 1) = 0 := by
  have h := backward A V (i - 1) ha (by omega)
  have idx : i - 1 + 1 = i := by omega
  simpa only [idx, hs.previous, hs.back, Nat.reduceAdd, Nat.reduceDiv] using h

private theorem growing_balance (A B : Nat → Nat) (V i : Nat)
    (ha : Admissible V A) (hg : carry A V = 1)
    (hmap : ∀ k, k < V + 1 → nextColumns A V k = B k)
    (hi0 : 0 < i) (hi : i < V) :
    B i + 10 * (carry A (i + 1) + backCarry A V (i - 1)) =
      A i + A (i - 1) + carry A i + backCarry A V i := by
  have h := next_column_overflow_interior A V i hi0 hi ha.2.2.2.1 hg
  have idx : V - (i - 1) = V - i + 1 := by omega
  simpa only [hmap i (by omega), backCarry, idx] using h

/-- An arbitrary B-nine cell preserves the incoming low-one/back-zero
state and forces the SAME X coefficient to be nine. -/
theorem incoming_nine_continue (A B : Nat → Nat) (V i : Nat)
    (ha : Admissible V A) (hg : carry A V = 1)
    (hmap : ∀ k, k < V + 1 → nextColumns A V k = B k)
    (hi0 : 0 < i) (hi : i < V) (hs : IncomingNineCut A V i)
    (hB : B i = 9) : IncomingNineCut A V (i + 1) ∧ A i = 9 := by
  have hb := backward A V i ha hi
  rw [hs.back] at hb
  have ha9 : A i ≤ 9 := by omega
  have hprev := previous_back A V i ha hi0 hi hs
  have hbal := growing_balance A B V i ha hg hmap hi0 hi
  rw [hB, hprev, hs.previous, hs.low, hs.back] at hbal
  have hn : carry A (i + 1) = (A i + 1) / 10 := by
    change (A i + carry A i) / 10 = (A i + 1) / 10
    rw [hs.low]
  have hA : A i = 9 := by
    by_cases heq : A i = 9
    · exact heq
    · have hn0 : carry A (i + 1) = 0 := by
        rw [hn]
        exact Nat.div_eq_of_lt (by omega)
      omega
  have hlow : carry A (i + 1) = 1 := by
    simpa only [hA, Nat.reduceAdd, Nat.reduceDiv] using hn
  have hbit := backCarry_bounded A V (i + 1) ha.2.2.1
  have hback : backCarry A V (i + 1) = 0 := by
    rw [hA] at hb
    omega
  refine ⟨⟨hlow, hback, ?_⟩, hA⟩
  simpa only [Nat.add_sub_cancel] using hA

/-- The pullback applies to every valid length, with all old physical
cuts retained. It is not a bounded-width enumeration. -/
theorem incoming_nine_walk (A B : Nat → Nat) (V a n : Nat)
    (ha : Admissible V A) (hg : carry A V = 1)
    (hmap : ∀ k, k < V + 1 → nextColumns A V k = B k)
    (ha0 : 0 < a) (hs : IncomingNineCut A V a)
    (hroom : a + n ≤ V) (hband : ∀ i, a ≤ i → i < a + n → B i = 9) :
    IncomingNineCut A V (a + n) ∧
      (∀ i, a ≤ i → i < a + n → A i = 9 ∧ IncomingNineCut A V i) := by
  revert hroom hband
  induction n with
  | zero =>
      intro hroom hband
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero] using hs
      · intro i hi hi'; omega
  | succ n ih =>
      intro hroom hband
      obtain ⟨hcut, hprior⟩ := ih (by omega) (by
        intro i hi hi'; exact hband i hi (by omega))
      obtain ⟨hnext, hA⟩ := incoming_nine_continue A B V (a + n) ha hg hmap
        (by omega) (by omega) hcut (hband (a + n) (by omega) (by omega))
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc] using hnext
      · intro i hi hi'
        by_cases hlt : i < a + n
        · exact hprior i hi hlt
        · have heq : i = a + n := by omega
          simpa only [heq] using (show A (a + n) = 9 ∧
            IncomingNineCut A V (a + n) from ⟨hA, hcut⟩)

private theorem incoming_exit (A B : Nat → Nat) (V i : Nat)
    (ha : Admissible V A) (hg : carry A V = 1)
    (hmap : ∀ k, k < V + 1 → nextColumns A V k = B k)
    (hi0 : 0 < i) (hi : i < V) (hs : IncomingNineCut A V i)
    (hlo : 14 ≤ B i) (hhi : B i ≤ 18) :
    4 ≤ A i ∧ A i ≤ 8 ∧ carry A (i + 1) = 0 ∧ B i = A i + 10 := by
  have hb := backward A V i ha hi
  rw [hs.back] at hb
  have ha9 : A i ≤ 9 := by omega
  have hprev := previous_back A V i ha hi0 hi hs
  have hbal := growing_balance A B V i ha hg hmap hi0 hi
  rw [hprev, hs.previous, hs.low, hs.back] at hbal
  have hn : carry A (i + 1) = (A i + 1) / 10 := by
    change (A i + carry A i) / 10 = (A i + 1) / 10
    rw [hs.low]
  have ha8 : A i ≤ 8 := by
    by_cases heq : A i = 9
    · have hn1 : carry A (i + 1) = 1 := by
        simpa only [heq, Nat.reduceAdd, Nat.reduceDiv] using hn
      omega
    · omega
  have hn0 : carry A (i + 1) = 0 := by
    rw [hn]
    exact Nat.div_eq_of_lt (by omega)
  exact ⟨by omega, ha8, hn0, by omega⟩

/-- The genuine first B departure, already located before a later E
high cell, forces an X drop into 4..8 and the exact emitted coefficient.
Both reflected exit bits remain free subject to the old physical joins. -/
theorem first_departure_incoming_drop (A B G E : Nat → Nat) (V U j : Nat)
    (ha : Admissible V A) (hg : carry A V = 1) (hwidth : U = V + 1)
    (hmap : ∀ k, k < U → nextColumns A V k = B k)
    (hA2 : A 2 = 9) (hl3 : carry A 3 = 1) (hb3 : backCarry A V 3 = 0)
    (hj : 3 ≤ j) (hleft : 2 * j + 2 ≤ U)
    (hband : ∀ i, 2 ≤ i → i < j → B i = 9)
    (hexit : NineExit B G E U j) :
    (∀ i, 3 ≤ i → i < j → A i = 9 ∧ IncomingNineCut A V i) ∧
    IncomingNineCut A V j ∧
    4 ≤ A j ∧ A j ≤ 8 ∧ carry A (j + 1) = 0 ∧
    B j = A j + 10 ∧
    E j + 9 = 2 * A j + backCarry B U (j + 1) ∧
    E j = 2 * A j + backCarry B U (j + 1) - 9 := by
  have hmap' : ∀ k, k < V + 1 → nextColumns A V k = B k := by
    intro k hk
    exact hmap k (by omega)
  have hstart : IncomingNineCut A V 3 := ⟨hl3, hb3, by
    simpa only [Nat.reduceSub] using hA2⟩
  have idx : 3 + (j - 3) = j := by omega
  obtain ⟨hcut, hprior⟩ := incoming_nine_walk A B V 3 (j - 3) ha hg hmap'
    (by omega) hstart (by omega) (by
      intro i hi hi'; exact hband i (by omega) (by omega))
  rw [idx] at hcut hprior
  obtain ⟨ha4, ha8, hn, hB⟩ := incoming_exit A B V j ha hg hmap'
    (by omega) (by omega) hcut hexit.source_lower hexit.source_upper
  have hG := hexit.source_balance
  have hE := hexit.middle_balance
  exact ⟨hprior, hcut, ha4, ha8, hn, hB, by omega, by omega⟩

/-- Exact arbitrary-index coupling through the SAME two nongrowing
incoming edges. In the B-nine interval its left coefficient is nine;
at the first departure it is the actual X drop in 4..8. -/
theorem two_nongrowing_port_balance (Z Y A : Nat → Nat) (V i : Nat)
    (hz : Admissible V Z) (hy : Admissible V Y)
    (hz0 : carry Z V = 0) (hy0 : carry Y V = 0)
    (hZY : ∀ k, k < V → nextColumns Z V k = Y k)
    (hYA : ∀ k, k < V → nextColumns Y V k = A k) (hi : i < V) :
    A i + 10 * (carry Y (i + 1) + backCarry Y V i) +
      20 * (carry Z (i + 1) + backCarry Z V i) =
      4 * Z i + carry Y i + backCarry Y V (i + 1) +
        2 * carry Z i + 2 * backCarry Z V (i + 1) := by
  have hZ := next_column_no_overflow Z V i hi hz.2.2.2.1 hz0
  have hY := next_column_no_overflow Y V i hi hy.2.2.2.1 hy0
  have idx : V - (i + 1) = V - 1 - i := by omega
  have zbal : Y i + 10 * (carry Z (i + 1) + backCarry Z V i) =
      2 * Z i + carry Z i + backCarry Z V (i + 1) := by
    simpa only [hZY i hi, backCarry, idx] using hZ
  have ybal : A i + 10 * (carry Y (i + 1) + backCarry Y V i) =
      2 * Y i + carry Y i + backCarry Y V (i + 1) := by
    simpa only [hYA i hi, backCarry, idx] using hY
  omega

#print axioms incoming_nine_continue
#print axioms incoming_nine_walk
#print axioms first_departure_incoming_drop
#print axioms two_nongrowing_port_balance

end Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
