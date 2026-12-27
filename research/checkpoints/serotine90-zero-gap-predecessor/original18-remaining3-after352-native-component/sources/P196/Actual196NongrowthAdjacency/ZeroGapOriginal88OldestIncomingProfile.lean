import P196.Actual196NongrowthAdjacency.ZeroGapOriginal88UnguardedReturn

/-!
SOURCE_ONLY_UNCOMPILED.
The same unguarded original18 return is retained. Its finite age theorem
supplies a genuine predecessor of the exact returned oldest row at time t-22.
The head bits a and b remain free; no branch is selected.
The private canonical predecessor helper is copied literally from
ZeroGapActualSource35FourteenParentFifthExclusion (source162c0e54).
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open ZeroGapGrowingNineCorridorFirstDeparture
open ZeroGapGrowingNineMirrorTailForcesHighCut

set_option autoImplicit false
set_option Elab.async false

private theorem canonical_step_pair_predecessor
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) :
    ∃ a V, Canonical n a V ∧
      Admissible V (columnSum a V) ∧
      nextWidth (columnSum a V) V = L ∧
      (∀ i, i < L → columnSum d L i =
        nextColumns (columnSum a V) V i) := by
  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists n hn
  have hv : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible n a V ha
  obtain ⟨e, he, hrep⟩ := FoldedDecimal.representation_next
    n a (columnSum a V) V ha (fun _ _ => rfl)
  have hW : nextWidth (columnSum a V) V = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (step n) e (nextWidth (columnSum a V) V) he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)
  rw [hW] at he hrep
  have hsame : ∀ i, i < L → columnSum d L i = columnSum e L i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (step n) (step n) d e L hd he).mp rfl
  have hjoin : ∀ i, i < L → columnSum d L i =
      nextColumns (columnSum a V) V i := by
    intro i hi
    exact (hsame i hi).trans (hrep i hi)
  exact ⟨a, V, ha, hv, hW, hjoin⟩

theorem original88_retained_oldest_actual_predecessor
    (t K e13 f13 u17c v17c w17c H17c : Nat)
    (x13 p14c q15c r16c a17c : Nat → Nat)
    (hK : 28 ≤ K)
    (hRows : DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c)
    (he : e13 ≤ 1)
    (hPrefix : wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13])
    (hwOne : w17c = 1) :
    (DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c u17c v17c w17c H17c ∧ columnSum p14c ((K-1)-1) 4 = 1 + 4 * e13 ∧ carry ( columnSum p14c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum p14c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = e13 ∧ columnSum q15c ((K-1)-1) 4 = 2 * e13 ∧ carry ( columnSum q15c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum q15c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = 0 ∧ columnSum r16c ((K-1)-1) 4 = e13 ∧ carry ( columnSum r16c ((K-1)-1) ) 5 = 0 ∧ carry ( columnSum r16c ((K-1)-1) ) ( ((K-1)-1) - 5 ) = 0 ∧ columnSum a17c ( ((K-1)-1) - 1 ) 4 = 9 + e13 ∧ carry ( columnSum a17c ( ((K-1)-1) - 1 ) ) 5 = 1 ∧ ( e13 = 0 → carry ( columnSum a17c ( ((K-1)-1) - 1 ) ) ( ( ((K-1)-1) - 1 ) - 5 ) = 1 ) ∧
    (u17c = 0 →
      ∃ d : Nat → Nat,
        Canonical (orbit 196 (t-18)) d (((K-1)-1)-1) ∧
        Admissible (((K-1)-1)-1) (columnSum d (((K-1)-1)-1)) ∧
        carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
        nextWidth (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
        (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) i =
          columnSum a17c (((K-1)-1)-1) i) ∧
        [columnSum d (((K-1)-1)-1) 0, columnSum d (((K-1)-1)-1) 1,
          columnSum d (((K-1)-1)-1) 2, columnSum d (((K-1)-1)-1) 3] = [5,2,7,9] ∧
        [carry (columnSum d (((K-1)-1)-1)) 0, carry (columnSum d (((K-1)-1)-1)) 1,
          carry (columnSum d (((K-1)-1)-1)) 2, carry (columnSum d (((K-1)-1)-1)) 3,
          carry (columnSum d (((K-1)-1)-1)) 4] = [0,0,0,0,0] ∧
        [carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0,0,0,1,1] ∧
        e13 = 0 ∧
        columnSum a17c (((K-1)-1)-1) 4 = 9 ∧
        columnSum x13 ((K-1)-1) 4 = 2 ∧
        columnSum d (((K-1)-1)-1) 4 = 9 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1) ∧
    (u17c = 0 →
      ∃ d : Nat → Nat,
        Canonical (orbit 196 (t-18)) d (((K-1)-1)-1) ∧
        Admissible (((K-1)-1)-1) (columnSum d (((K-1)-1)-1)) ∧
        carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
        nextWidth (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
        (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) i =
          columnSum a17c (((K-1)-1)-1) i) ∧
        [columnSum d (((K-1)-1)-1) 0, columnSum d (((K-1)-1)-1) 1,
          columnSum d (((K-1)-1)-1) 2, columnSum d (((K-1)-1)-1) 3] = [5,2,7,9] ∧
        [carry (columnSum d (((K-1)-1)-1)) 0, carry (columnSum d (((K-1)-1)-1)) 1,
          carry (columnSum d (((K-1)-1)-1)) 2, carry (columnSum d (((K-1)-1)-1)) 3,
          carry (columnSum d (((K-1)-1)-1)) 4] = [0,0,0,0,0] ∧
        [carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0,0,0,1,1] ∧
        e13 = 0 ∧
        columnSum a17c (((K-1)-1)-1) 4 = 9 ∧
        columnSum x13 ((K-1)-1) 4 = 2 ∧
        columnSum d (((K-1)-1)-1) 4 = 9 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1 ∧
        (f13 ≤ 1 ∧
         columnSum r16c ((K-1)-1) 5 = 1 + f13 ∧
         carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-6) = 0 ∧
         carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-6) = 0 ∧
         carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-6) = f13 ∧
         columnSum q15c ((K-1)-1) 5 = 2 + 2*f13 ∧
         columnSum p14c ((K-1)-1) 5 = 4 + 4*f13 ∧
         columnSum a17c (((K-1)-1)-1) 5 = 10 + f13 ∧
         carry (columnSum r16c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum q15c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum p14c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum a17c (((K-1)-1)-1)) 6 = 1 ∧
         columnSum d (((K-1)-1)-1) 5 = 15 ∧
         carry (columnSum d (((K-1)-1)-1)) 6 = 1 ∧
         carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = f13 ∧
         (∃ (p : Nat → Nat) (e f : Nat),
      Canonical (orbit 196 ((t-18)-1)) p (((K-1)-1)-1) ∧
      Admissible (((K-1)-1)-1) (columnSum p (((K-1)-1)-1)) ∧
      12 ≤ (((K-1)-1)-1) ∧ 18 ≤ (t-18) ∧
      carry (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
      nextWidth (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) i = columnSum d (((K-1)-1)-1) i) ∧
      [columnSum p (((K-1)-1)-1) 0, columnSum p (((K-1)-1)-1) 1, columnSum p (((K-1)-1)-1) 2, columnSum p (((K-1)-1)-1) 3] =
        [2, 11, 3, 4] ∧
      [carry (columnSum p (((K-1)-1)-1)) 0, carry (columnSum p (((K-1)-1)-1)) 1,
        carry (columnSum p (((K-1)-1)-1)) 2, carry (columnSum p (((K-1)-1)-1)) 3, carry (columnSum p (((K-1)-1)-1)) 4] =
        [0, 0, 1, 0, 0] ∧
      [carry (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0, 1, 0, 0, 1] ∧
      e ≤ 1 ∧ f ≤ 1 ∧
      columnSum p (((K-1)-1)-1) 4 = 9+e ∧
      carry (columnSum p (((K-1)-1)-1)) 5 = e ∧
      carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = f ∧
      ((e = 0 ∧ f = 1 ∧ columnSum d (((K-1)-1)-1) 4 = 9) ∨
       (e = 1 ∧ columnSum d (((K-1)-1)-1) 4 = f)) ∧
      e = 0 ∧ f = 1 ∧ columnSum d (((K-1)-1)-1) 4 = 9 ∧
    ∃ (q v : Nat → Nat) (V a b c h : Nat),
      8 ≤ (((K-1)-1)-1) ∧ 9 ≤ ((t-18)-1) ∧
      Canonical (orbit 196 ((t-18)-2)) q (((K-1)-1)-1) ∧
      Canonical (orbit 196 ((t-18)-3)) v V ∧
      Admissible (((K-1)-1)-1) (columnSum q (((K-1)-1)-1)) ∧ Admissible V (columnSum v V) ∧
      V+1 = (((K-1)-1)-1) ∧
      nextWidth (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
      nextWidth (columnSum v V) V = (((K-1)-1)-1) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1) i = columnSum p (((K-1)-1)-1) i) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum v V) V i = columnSum q (((K-1)-1)-1) i) ∧
      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q (((K-1)-1)-1)) V (((K-1)-1)-1) ∧
      [columnSum q (((K-1)-1)-1) 0, columnSum q (((K-1)-1)-1) 1, columnSum q (((K-1)-1)-1) 2, columnSum q (((K-1)-1)-1) 3] = [1, 5, 11, 11] ∧
      [carry (columnSum q (((K-1)-1)-1)) 0, carry (columnSum q (((K-1)-1)-1)) 1, carry (columnSum q (((K-1)-1)-1)) 2,
        carry (columnSum q (((K-1)-1)-1)) 3, carry (columnSum q (((K-1)-1)-1)) 4] = [0, 0, 0, 1, 1] ∧
      [carry (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-1), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-2),
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-3), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0, 0, 1, 1, 1] ∧
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =
        [10, 4+9*a, 7+9*b, 4+9*c] ∧
      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,
        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧
      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),
        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧
      9 ≤ (((K-1)-1)-1) ∧ 11 ≤ ((t-18)-1) ∧
      columnSum q (((K-1)-1)-1) 4 = 14 ∧
      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧
      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V-4) = 1 ∧
      carry (columnSum v V) (V-5) = 1 ∧
      carry (columnSum q (((K-1)-1)-1)) 5 = 1 ∧
      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = e ∧
        columnSum p (((K-1)-1)-1) 4 = 9+e ∧ carry (columnSum p (((K-1)-1)-1)) 5 = e) ∧
      12 ≤ (((K-1)-1)-1) ∧ 17 ≤ ((t-18)-1) ∧
      carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 0 ∧
      columnSum p (((K-1)-1)-1) 4 = 9 ∧ carry (columnSum p (((K-1)-1)-1)) 5 = 0 ∧
      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧
        NineCorridorState (columnSum v V) (columnSum q (((K-1)-1)-1)) (columnSum p (((K-1)-1)-1)) V (((K-1)-1)-1) i ∧
        (∀ j, 5 ≤ j → j < i →
          NineCorridorColumn (columnSum v V) (columnSum q (((K-1)-1)-1))
            (columnSum p (((K-1)-1)-1)) (columnSum d (((K-1)-1)-1)) V (((K-1)-1)-1) j) ∧
        FirstDepartureProfile (columnSum v V) (columnSum q (((K-1)-1)-1))
          (columnSum p (((K-1)-1)-1)) (columnSum d (((K-1)-1)-1)) V (((K-1)-1)-1) i ∧
        i+4 < V ∧ 2*i < V ∧
        i = 5 ∧ columnSum v V 5 = 18 ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 0 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        carry (columnSum q (((K-1)-1)-1)) 6 = 0 ∧
        carry (columnSum p (((K-1)-1)-1)) 6 = 1 ∧
        8 ≤ columnSum q (((K-1)-1)-1) 6 ∧
        columnSum q (((K-1)-1)-1) 6 ≤ 9 ∧
        carry (columnSum q (((K-1)-1)-1)) 7 = 0 ∧
        columnSum p (((K-1)-1)-1) 6 = 2 * columnSum q (((K-1)-1)-1) 6 + carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        16 ≤ columnSum p (((K-1)-1)-1) 6 ∧
        columnSum p (((K-1)-1)-1) 6 ≤ 18 ∧
        carry (columnSum p (((K-1)-1)-1)) 7 = 1 ∧
        columnSum d (((K-1)-1)-1) 6 + 19 = 2 * columnSum p (((K-1)-1)-1) 6 + carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        13 ≤ columnSum d (((K-1)-1)-1) 6 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        f13 = 1 ∧
        2 ≤ columnSum r16c ((K-1)-1) 6 ∧
        columnSum r16c ((K-1)-1) 6 ≤ 4 ∧
        carry (columnSum r16c ((K-1)-1)) 7 = 0 ∧
        columnSum q15c ((K-1)-1) 6 = 2 * columnSum r16c ((K-1)-1) 6 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) ∧
        columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ≤ 9 ∧
        carry (columnSum q15c ((K-1)-1)) 7 = 0 ∧
        columnSum p14c ((K-1)-1) 6 = 2 * columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ∧
        9 ≤ columnSum p14c ((K-1)-1) 6 ∧
        carry (columnSum d (((K-1)-1)-1)) 7 = 1 ∧
        columnSum a17c (((K-1)-1)-1) 6 + 19 = 2 * columnSum d (((K-1)-1)-1) 6 + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        columnSum r16c ((K-1)-1) 6 = (columnSum a17c (((K-1)-1)-1) 6 + 1) % 10 + 1 + carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) ∧
        9 ≤ columnSum a17c (((K-1)-1)-1) 6 ∧
        columnSum a17c (((K-1)-1)-1) 6 ≤ 11 ∧
        carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        columnSum r16c ((K-1)-1) 6 + 7 = columnSum a17c (((K-1)-1)-1) 6 ∧
        carry (columnSum a17c (((K-1)-1)-1)) 7 = 1 ∧
        (columnSum d (((K-1)-1)-1) 6 = 14 ∨ columnSum d (((K-1)-1)-1) 6 = 15) ∧
        columnSum q (((K-1)-1)-1) 6 = 8 ∧
        columnSum p (((K-1)-1)-1) 6 = columnSum d (((K-1)-1)-1) 6 + 2 ∧
        (columnSum p (((K-1)-1)-1) 6 = 16 ∨ columnSum p (((K-1)-1)-1) 6 = 17) ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = columnSum d (((K-1)-1)-1) 6 - 14 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 15 - columnSum d (((K-1)-1)-1) 6 ∧
        (columnSum d (((K-1)-1)-1) 6 = 15 → carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0) ∧
        (columnSum a17c (((K-1)-1)-1) 6 = 9 → carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1) ∧
        columnSum v V 6 = 9 ∧
        carry (columnSum v V) 6 = 1 ∧
        carry (columnSum v V) 7 = 1 ∧
        carry (columnSum v V) (V-6) = 0 ∧
        carry (columnSum v V) (V-7) = 0 ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1 ∧
        columnSum d (((K-1)-1)-1) 6 = 15 ∧
        columnSum p (((K-1)-1)-1) 6 = 17 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 ∧
        columnSum a17c (((K-1)-1)-1) 6 = 11 ∧
        columnSum r16c ((K-1)-1) 6 = 4)))) ∧
    (DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c
      u17c v17c w17c H17c ∧
    e13 ≤ 1 ∧
    wordPrefix (columnSum x13 ((K-1)-1)) 6 =
      [10,4,4,12,2+9*e13,8+9*f13] ∧
    w17c = 1 ∧
    Canonical (orbit 196 ((t-14)+1)) x13 ((K-1)-1) ∧
    4 ≤ (K-1)-1 ∧
    wordPrefix (columnSum x13 ((K-1)-1)) 4 = [10,4,4,12] ∧
    (97 ≤ (t-14)+1 → 110 ≤ t) ∧
    97 ≤ (t-14)+1 ∧
    110 ≤ t) ∧
    ((DonorNongrowingRows t ((K-1)-1) x13 p14c q15c r16c a17c u17c v17c w17c H17c ∧
      (u17c=1 → v17c=1) ∧ u17c≤v17c) ∧ u17c=0) ∧
    (∃ d : Nat → Nat,
        Canonical (orbit 196 (t-18)) d (((K-1)-1)-1) ∧
        Admissible (((K-1)-1)-1) (columnSum d (((K-1)-1)-1)) ∧
        carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
        nextWidth (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
        (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1) i =
          columnSum a17c (((K-1)-1)-1) i) ∧
        [columnSum d (((K-1)-1)-1) 0, columnSum d (((K-1)-1)-1) 1,
          columnSum d (((K-1)-1)-1) 2, columnSum d (((K-1)-1)-1) 3] = [5,2,7,9] ∧
        [carry (columnSum d (((K-1)-1)-1)) 0, carry (columnSum d (((K-1)-1)-1)) 1,
          carry (columnSum d (((K-1)-1)-1)) 2, carry (columnSum d (((K-1)-1)-1)) 3,
          carry (columnSum d (((K-1)-1)-1)) 4] = [0,0,0,0,0] ∧
        [carry (columnSum d (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
          carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0,0,0,1,1] ∧
        e13 = 0 ∧
        columnSum a17c (((K-1)-1)-1) 4 = 9 ∧
        columnSum x13 ((K-1)-1) 4 = 2 ∧
        columnSum d (((K-1)-1)-1) 4 = 9 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 1 ∧
        (f13 ≤ 1 ∧
         columnSum r16c ((K-1)-1) 5 = 1 + f13 ∧
         carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-6) = 0 ∧
         carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-6) = 0 ∧
         carry (columnSum p14c ((K-1)-1)) (((K-1)-1)-6) = f13 ∧
         columnSum q15c ((K-1)-1) 5 = 2 + 2*f13 ∧
         columnSum p14c ((K-1)-1) 5 = 4 + 4*f13 ∧
         columnSum a17c (((K-1)-1)-1) 5 = 10 + f13 ∧
         carry (columnSum r16c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum q15c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum p14c ((K-1)-1)) 6 = 0 ∧
         carry (columnSum a17c (((K-1)-1)-1)) 6 = 1 ∧
         columnSum d (((K-1)-1)-1) 5 = 15 ∧
         carry (columnSum d (((K-1)-1)-1)) 6 = 1 ∧
         carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = f13 ∧
         (∃ (p : Nat → Nat) (e f : Nat),
      Canonical (orbit 196 ((t-18)-1)) p (((K-1)-1)-1) ∧
      Admissible (((K-1)-1)-1) (columnSum p (((K-1)-1)-1)) ∧
      12 ≤ (((K-1)-1)-1) ∧ 18 ≤ (t-18) ∧
      carry (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) = 0 ∧
      nextWidth (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1) i = columnSum d (((K-1)-1)-1) i) ∧
      [columnSum p (((K-1)-1)-1) 0, columnSum p (((K-1)-1)-1) 1, columnSum p (((K-1)-1)-1) 2, columnSum p (((K-1)-1)-1) 3] =
        [2, 11, 3, 4] ∧
      [carry (columnSum p (((K-1)-1)-1)) 0, carry (columnSum p (((K-1)-1)-1)) 1,
        carry (columnSum p (((K-1)-1)-1)) 2, carry (columnSum p (((K-1)-1)-1)) 3, carry (columnSum p (((K-1)-1)-1)) 4] =
        [0, 0, 1, 0, 0] ∧
      [carry (columnSum p (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-1),
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-2), carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-3),
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0, 1, 0, 0, 1] ∧
      e ≤ 1 ∧ f ≤ 1 ∧
      columnSum p (((K-1)-1)-1) 4 = 9+e ∧
      carry (columnSum p (((K-1)-1)-1)) 5 = e ∧
      carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = f ∧
      ((e = 0 ∧ f = 1 ∧ columnSum d (((K-1)-1)-1) 4 = 9) ∨
       (e = 1 ∧ columnSum d (((K-1)-1)-1) 4 = f)) ∧
      e = 0 ∧ f = 1 ∧ columnSum d (((K-1)-1)-1) 4 = 9 ∧
    ∃ (q v : Nat → Nat) (V a b c h : Nat),
      8 ≤ (((K-1)-1)-1) ∧ 9 ≤ ((t-18)-1) ∧
      Canonical (orbit 196 ((t-18)-2)) q (((K-1)-1)-1) ∧
      Canonical (orbit 196 ((t-18)-3)) v V ∧
      Admissible (((K-1)-1)-1) (columnSum q (((K-1)-1)-1)) ∧ Admissible V (columnSum v V) ∧
      V+1 = (((K-1)-1)-1) ∧
      nextWidth (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1) = (((K-1)-1)-1) ∧
      nextWidth (columnSum v V) V = (((K-1)-1)-1) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1) i = columnSum p (((K-1)-1)-1) i) ∧
      (∀ i, i < (((K-1)-1)-1) → nextColumns (columnSum v V) V i = columnSum q (((K-1)-1)-1) i) ∧
      TwoElevenIncomingClockProfile (columnSum v V) (columnSum q (((K-1)-1)-1)) V (((K-1)-1)-1) ∧
      [columnSum q (((K-1)-1)-1) 0, columnSum q (((K-1)-1)-1) 1, columnSum q (((K-1)-1)-1) 2, columnSum q (((K-1)-1)-1) 3] = [1, 5, 11, 11] ∧
      [carry (columnSum q (((K-1)-1)-1)) 0, carry (columnSum q (((K-1)-1)-1)) 1, carry (columnSum q (((K-1)-1)-1)) 2,
        carry (columnSum q (((K-1)-1)-1)) 3, carry (columnSum q (((K-1)-1)-1)) 4] = [0, 0, 0, 1, 1] ∧
      [carry (columnSum q (((K-1)-1)-1)) (((K-1)-1)-1), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-1), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-2),
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-3), carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-4)] = [0, 0, 1, 1, 1] ∧
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1 ∧
      [columnSum v V 0, columnSum v V 1, columnSum v V 2, columnSum v V 3] =
        [10, 4+9*a, 7+9*b, 4+9*c] ∧
      [carry (columnSum v V) 0, carry (columnSum v V) 1, carry (columnSum v V) 2,
        carry (columnSum v V) 3, carry (columnSum v V) 4] = [0, 1, a, b, c] ∧
      [carry (columnSum v V) V, carry (columnSum v V) (V-1), carry (columnSum v V) (V-2),
        carry (columnSum v V) (V-3), carry (columnSum v V) (V-4)] = [1, a, b, c, h] ∧
      9 ≤ (((K-1)-1)-1) ∧ 11 ≤ ((t-18)-1) ∧
      columnSum q (((K-1)-1)-1) 4 = 14 ∧
      columnSum v V 3 = 4 ∧ columnSum v V 4 = 9 ∧
      carry (columnSum v V) 4 = 0 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V-4) = 1 ∧
      carry (columnSum v V) (V-5) = 1 ∧
      carry (columnSum q (((K-1)-1)-1)) 5 = 1 ∧
      (∃ e : Nat, e ≤ 1 ∧ carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = e ∧
        columnSum p (((K-1)-1)-1) 4 = 9+e ∧ carry (columnSum p (((K-1)-1)-1)) 5 = e) ∧
      12 ≤ (((K-1)-1)-1) ∧ 17 ≤ ((t-18)-1) ∧
      carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-5) = 0 ∧
      columnSum p (((K-1)-1)-1) 4 = 9 ∧ carry (columnSum p (((K-1)-1)-1)) 5 = 0 ∧
      ∃ i : Nat, 5 ≤ i ∧ i < V ∧ columnSum v V i ≠ 9 ∧
        NineCorridorState (columnSum v V) (columnSum q (((K-1)-1)-1)) (columnSum p (((K-1)-1)-1)) V (((K-1)-1)-1) i ∧
        (∀ j, 5 ≤ j → j < i →
          NineCorridorColumn (columnSum v V) (columnSum q (((K-1)-1)-1))
            (columnSum p (((K-1)-1)-1)) (columnSum d (((K-1)-1)-1)) V (((K-1)-1)-1) j) ∧
        FirstDepartureProfile (columnSum v V) (columnSum q (((K-1)-1)-1))
          (columnSum p (((K-1)-1)-1)) (columnSum d (((K-1)-1)-1)) V (((K-1)-1)-1) i ∧
        i+4 < V ∧ 2*i < V ∧
        i = 5 ∧ columnSum v V 5 = 18 ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 0 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        carry (columnSum q (((K-1)-1)-1)) 6 = 0 ∧
        carry (columnSum p (((K-1)-1)-1)) 6 = 1 ∧
        8 ≤ columnSum q (((K-1)-1)-1) 6 ∧
        columnSum q (((K-1)-1)-1) 6 ≤ 9 ∧
        carry (columnSum q (((K-1)-1)-1)) 7 = 0 ∧
        columnSum p (((K-1)-1)-1) 6 = 2 * columnSum q (((K-1)-1)-1) 6 + carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        16 ≤ columnSum p (((K-1)-1)-1) 6 ∧
        columnSum p (((K-1)-1)-1) 6 ≤ 18 ∧
        carry (columnSum p (((K-1)-1)-1)) 7 = 1 ∧
        columnSum d (((K-1)-1)-1) 6 + 19 = 2 * columnSum p (((K-1)-1)-1) 6 + carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        13 ≤ columnSum d (((K-1)-1)-1) 6 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        f13 = 1 ∧
        2 ≤ columnSum r16c ((K-1)-1) 6 ∧
        columnSum r16c ((K-1)-1) 6 ≤ 4 ∧
        carry (columnSum r16c ((K-1)-1)) 7 = 0 ∧
        columnSum q15c ((K-1)-1) 6 = 2 * columnSum r16c ((K-1)-1) 6 + carry (columnSum r16c ((K-1)-1)) (((K-1)-1)-7) ∧
        columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ≤ 9 ∧
        carry (columnSum q15c ((K-1)-1)) 7 = 0 ∧
        columnSum p14c ((K-1)-1) 6 = 2 * columnSum q15c ((K-1)-1) 6 + carry (columnSum q15c ((K-1)-1)) (((K-1)-1)-7) ∧
        9 ≤ columnSum p14c ((K-1)-1) 6 ∧
        carry (columnSum d (((K-1)-1)-1)) 7 = 1 ∧
        columnSum a17c (((K-1)-1)-1) 6 + 19 = 2 * columnSum d (((K-1)-1)-1) 6 + carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) ∧
        columnSum r16c ((K-1)-1) 6 = (columnSum a17c (((K-1)-1)-1) 6 + 1) % 10 + 1 + carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) ∧
        9 ≤ columnSum a17c (((K-1)-1)-1) 6 ∧
        columnSum a17c (((K-1)-1)-1) 6 ≤ 11 ∧
        carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-6) = 1 ∧
        columnSum r16c ((K-1)-1) 6 + 7 = columnSum a17c (((K-1)-1)-1) 6 ∧
        carry (columnSum a17c (((K-1)-1)-1)) 7 = 1 ∧
        (columnSum d (((K-1)-1)-1) 6 = 14 ∨ columnSum d (((K-1)-1)-1) 6 = 15) ∧
        columnSum q (((K-1)-1)-1) 6 = 8 ∧
        columnSum p (((K-1)-1)-1) 6 = columnSum d (((K-1)-1)-1) 6 + 2 ∧
        (columnSum p (((K-1)-1)-1) 6 = 16 ∨ columnSum p (((K-1)-1)-1) 6 = 17) ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = columnSum d (((K-1)-1)-1) 6 - 14 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 15 - columnSum d (((K-1)-1)-1) 6 ∧
        (columnSum d (((K-1)-1)-1) 6 = 15 → carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0) ∧
        (columnSum a17c (((K-1)-1)-1) 6 = 9 → carry (columnSum a17c (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1) ∧
        columnSum v V 6 = 9 ∧
        carry (columnSum v V) 6 = 1 ∧
        carry (columnSum v V) 7 = 1 ∧
        carry (columnSum v V) (V-6) = 0 ∧
        carry (columnSum v V) (V-7) = 0 ∧
        carry (columnSum q (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 1 ∧
        columnSum d (((K-1)-1)-1) 6 = 15 ∧
        columnSum p (((K-1)-1)-1) 6 = 17 ∧
        carry (columnSum p (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 ∧
        carry (columnSum d (((K-1)-1)-1)) ((((K-1)-1)-1)-7) = 0 ∧
        columnSum a17c (((K-1)-1)-1) 6 = 11 ∧
        columnSum r16c ((K-1)-1) 6 = 4 ∧
        110 ≤ t ∧
        24 ≤ V ∧
        [columnSum v V 0, columnSum v V 1, columnSum v V 2,
          columnSum v V 3, columnSum v V 4, columnSum v V 5, columnSum v V 6] =
        [10,4+9*a,7+9*b,4,9,18,9] ∧
        ∃ (u : Nat → Nat) (U : Nat),
          Canonical (orbit 196 (t-22)) u U ∧
          Admissible U (columnSum u U) ∧
          nextWidth (columnSum u U) U = V ∧
          (∀ j, j < V → nextColumns (columnSum u U) U j = columnSum v V j) ∧
          23 ≤ U))) := by
  have hAll :=
    ZeroGapOriginal88UnguardedReturn.original88_retained_profile_first_bit_zero
      t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne
  obtain ⟨hPrior, hAge, hFirst, hSelected⟩ := hAll
  have hLate : 110 ≤ t := hAge.2.2.2.2.2.2.2.2.2
  obtain ⟨d, hRetained001, hRetained002, hRetained003, hRetained004, hRetained005, hRetained006, hRetained007, hRetained008, hRetained009, hRetained010, hRetained011, hRetained012, hRetained013, hRetained014, hRetained015, hRetained016, hRetained017, hRetained018, hRetained019, hRetained020, hRetained021, hRetained022, hRetained023, hRetained024, hRetained025, hRetained026, hRetained027, hRetained028, p, e, f, hRetained032, hRetained033, hRetained034, hRetained035, hRetained036, hRetained037, hRetained038, hRetained039, hRetained040, hRetained041, hRetained042, hRetained043, hRetained044, hRetained045, hRetained046, hRetained047, hRetained048, hRetained049, hRetained050, q, v, V, a, b, c, h, hRetained058, hRetained059, hRetained060, hRetained061, hRetained062, hRetained063, hRetained064, hRetained065, hRetained066, hRetained067, hRetained068, hRetained069, hRetained070, hRetained071, hRetained072, hRetained073, hRetained074, hRetained075, hRetained076, hRetained077, hRetained078, hRetained079, hRetained080, hRetained081, hRetained082, hRetained083, hRetained084, hRetained085, hRetained086, hRetained087, hRetained088, hRetained089, hRetained090, hRetained091, hRetained092, hRetained093, hRetained094, hRetained095, i, hRetained097, hRetained098, hRetained099, hRetained100, hRetained101, hRetained102, hRetained103, hRetained104, hRetained105, hRetained106, hRetained107, hRetained108, hRetained109, hRetained110, hRetained111, hRetained112, hRetained113, hRetained114, hRetained115, hRetained116, hRetained117, hRetained118, hRetained119, hRetained120, hRetained121, hRetained122, hRetained123, hRetained124, hRetained125, hRetained126, hRetained127, hRetained128, hRetained129, hRetained130, hRetained131, hRetained132, hRetained133, hRetained134, hRetained135, hRetained136, hRetained137, hRetained138, hRetained139, hRetained140, hRetained141, hRetained142, hRetained143, hRetained144, hRetained145, hRetained146, hRetained147, hRetained148, hRetained149, hRetained150, hRetained151, hRetained152, hRetained153, hRetained154, hRetained155, hRetained156, hRetained157⟩ := hSelected
  have hV24 : 24 ≤ V := by omega
  have hv0 : columnSum v V 0 = 10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hRetained077
  have hv1 : columnSum v V 1 = 4+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hRetained077
  have hv2 : columnSum v V 2 = 7+9*b :=
    congrArg (fun xs : List Nat => xs.getD 2 0) hRetained077
  have hvHead : [columnSum v V 0, columnSum v V 1, columnSum v V 2,
          columnSum v V 3, columnSum v V 4, columnSum v V 5, columnSum v V 6] =
        [10,4+9*a,7+9*b,4,9,18,9] := by
    simp only [hv0, hv1, hv2, hRetained083, hRetained084, hRetained106, hRetained146]
  have hTime : (t-22)+1 = (t-18)-3 := by omega
  have hStep : step (orbit 196 (t-22)) = orbit 196 ((t-18)-3) := by
    have h := (LychrelCertificates.orbit_add 196 (t-22) 1).symm
    simpa only [hTime] using h
  have hvStep : Canonical (step (orbit 196 (t-22))) v V := by
    rw [hStep]
    exact hRetained061
  obtain ⟨u, U, huCan, huAdm, huWidth, hvu⟩ :=
    canonical_step_pair_predecessor (orbit 196 (t-22)) v V
      (DecimalDigits.orbit_positive 196 (by decide) (t-22)) hvStep
  have huJoin : ∀ j, j < V → nextColumns (columnSum u U) U j = columnSum v V j := by
    intro j hj
    exact (hvu j hj).symm
  have hU23 : 23 ≤ U := by
    by_cases hNG : carry (columnSum u U) U = 0
    · have hUV : U = V := by
        simpa only [nextWidth, if_pos hNG] using huWidth
      omega
    · have hUV : U+1 = V := by
        simpa only [nextWidth, if_neg hNG] using huWidth
      omega
  exact ⟨hPrior, hAge, hFirst, d, hRetained001, hRetained002, hRetained003, hRetained004, hRetained005, hRetained006, hRetained007, hRetained008, hRetained009, hRetained010, hRetained011, hRetained012, hRetained013, hRetained014, hRetained015, hRetained016, hRetained017, hRetained018, hRetained019, hRetained020, hRetained021, hRetained022, hRetained023, hRetained024, hRetained025, hRetained026, hRetained027, hRetained028, p, e, f, hRetained032, hRetained033, hRetained034, hRetained035, hRetained036, hRetained037, hRetained038, hRetained039, hRetained040, hRetained041, hRetained042, hRetained043, hRetained044, hRetained045, hRetained046, hRetained047, hRetained048, hRetained049, hRetained050, q, v, V, a, b, c, h, hRetained058, hRetained059, hRetained060, hRetained061, hRetained062, hRetained063, hRetained064, hRetained065, hRetained066, hRetained067, hRetained068, hRetained069, hRetained070, hRetained071, hRetained072, hRetained073, hRetained074, hRetained075, hRetained076, hRetained077, hRetained078, hRetained079, hRetained080, hRetained081, hRetained082, hRetained083, hRetained084, hRetained085, hRetained086, hRetained087, hRetained088, hRetained089, hRetained090, hRetained091, hRetained092, hRetained093, hRetained094, hRetained095, i, hRetained097, hRetained098, hRetained099, hRetained100, hRetained101, hRetained102, hRetained103, hRetained104, hRetained105, hRetained106, hRetained107, hRetained108, hRetained109, hRetained110, hRetained111, hRetained112, hRetained113, hRetained114, hRetained115, hRetained116, hRetained117, hRetained118, hRetained119, hRetained120, hRetained121, hRetained122, hRetained123, hRetained124, hRetained125, hRetained126, hRetained127, hRetained128, hRetained129, hRetained130, hRetained131, hRetained132, hRetained133, hRetained134, hRetained135, hRetained136, hRetained137, hRetained138, hRetained139, hRetained140, hRetained141, hRetained142, hRetained143, hRetained144, hRetained145, hRetained146, hRetained147, hRetained148, hRetained149, hRetained150, hRetained151, hRetained152, hRetained153, hRetained154, hRetained155, hRetained156, hRetained157, hLate, hV24, hvHead, u, U, huCan, huAdm, huWidth, huJoin, hU23⟩

#print axioms original88_retained_oldest_actual_predecessor

end P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile
