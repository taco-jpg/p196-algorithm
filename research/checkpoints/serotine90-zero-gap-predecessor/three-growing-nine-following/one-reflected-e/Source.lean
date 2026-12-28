import P196.Direct196Nongrowth.ThreeGrowingNineOneFollowingCorridorSeed

/-!
SOURCE_ONLY_UNCOMPILED.

Strengthen the same full26 one-output branch with reflected e-carry
information. The source imports the pending corridor-seed consumer
and reuses its exact two cases and low-carry triple; it does not import
the pending full165 corridor or assume its downstream digit bounds.

The e -> d growing equation forces backCarry e (L+2) (i+1)=0.
At the next e column it gives a digit-plus-one-bit formula for d(i+2).
The original room i+1<L already places i+2 inside e's width L+2.
No stronger i+2<L assumption is used or concluded. The result gives
d(i+2)<=10, not the separate downstream interval 4..7.

All arithmetic tactics occur in private helpers over opaque Nat
parameters. No accepted object is rebuilt and no native run is claimed.
-/
namespace P196.Direct196Nongrowth.ThreeGrowingNineOneFollowingReflectedE

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_reflected_previous (N j : Nat)
    (hj0 : 0<j) (hj : j<N) : N-j+1=N-(j-1) := by
  omega

private theorem scalar_e_room (L i : Nat) (hRoom : i+1<L) :
    i+1<L+2 ∧ (i+1)+1<L+2 := by
  omega

private theorem growing_balance (q : Nat → Nat) (N j : Nat)
    (hq : Admissible N q) (hj0 : 0<j) (hj : j<N)
    (hGrow : carry q N=1) :
    nextColumns q N j + 10*(carry q (j+1)+backCarry q N (j-1)) =
      q j + q (j-1) + carry q j + backCarry q N j := by
  have h := next_column_overflow_interior q N j hj0 hj hq.2.2.2.1 hGrow
  have hIndex := scalar_reflected_previous N j hj0 hj
  rw [hIndex] at h
  exact h

private theorem scalar_e_one (o low back next : Nat)
    (hOutput : o≤9) (hNext : next≤1)
    (hColumn : o+10*low=10)
    (hGrowing : 1+10*back=10+low+next) :
    low=1 ∧ back=1 ∧ next=0 := by
  omega

private theorem scalar_e_nine (o low back next : Nat)
    (hNext : next≤1)
    (hColumn : o+10*low=1)
    (hGrowing : 1+10*back=1+low+next) :
    low=0 ∧ back=0 ∧ next=0 := by
  omega

private theorem scalar_next_digit (value digit o low back : Nat)
    (hOutput : o≤9) (hBack : back≤1)
    (hColumn : o+10*low=digit)
    (hGrowing : value+10*low=digit+back) :
    value=o+back ∧ value≤10 := by
  omega

theorem three_growing_nine_one_following_reflected_e
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hDOne : d (i+1)=1) :
    ((f (i+1)=1 ∧ carry e (i+1)=1 ∧ backCarry e (L+2) i=1) ∨
      (f (i+1)=9 ∧ carry e (i+1)=0 ∧ backCarry e (L+2) i=0)) ∧
    e (i+1)=0 ∧ carry e (i+2)=0 ∧ backCarry e (L+2) (i+1)=0 ∧
    backOutput e (L+2) (i+1)=backCarry e (L+2) (i+2) ∧
    backCarry e (L+2) (i+2)≤1 ∧
    d (i+2)=output e (i+2)+backCarry e (L+2) (i+2) ∧
    d (i+2)≤10 := by
  have hSmall : d (i+1)≤1 := by
    simpa only [hDOne] using (Nat.le_refl 1)
  have hOriginal :=
    P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing.three_growing_nine_small_following
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hSmall
  have hSeed :=
    P196.Direct196Nongrowth.ThreeGrowingNineOneFollowingCorridorSeed.three_growing_nine_one_following_corridor_seed
      f a e d L i hf ha he hi hRoom hFG hAG hEG hFA hAE hED
      hFPrev hAPrev hEPrev hFLow hALow hELow hFi hDi hDOne
  have hENext : e (i+1)=0 := by
    rcases hSeed.1 with hOne | hNine
    · exact hOne.2.2.1
    · exact hNine.2.2.1
  have hELowAfter : carry e (i+2)=0 := hSeed.2.2.2
  have hEIndex := scalar_e_room L i hRoom
  have hEBackNextBound : backCarry e (L+2) (i+1)≤1 := by
    simpa only [backCarry] using
      (carry_bounded e (L+2) he.2.2.1
        ((L+2)-(i+1)) (Nat.sub_le (L+2) (i+1)))
  have hECurrent : output e i+10*carry e (i+1)=e i := by
    simpa only [hELow, Nat.add_zero] using (column_equation e i)
  have hGrowingNext :=
    growing_balance e (L+2) (i+1) he
      (Nat.zero_lt_succ i) hEIndex.1 hEG
  rw [hED (i+1) hEIndex.1] at hGrowingNext
  have hGrowingNextReduced :
      1+10*backCarry e (L+2) i =
        e i+carry e (i+1)+backCarry e (L+2) (i+1) := by
    simpa only [Nat.add_sub_cancel, Nat.add_assoc, hDOne, hENext,
      hELowAfter, Nat.zero_add] using hGrowingNext
  have hBackCases :
      (((f (i+1)=1 ∧ carry e (i+1)=1 ∧ backCarry e (L+2) i=1) ∨
        (f (i+1)=9 ∧ carry e (i+1)=0 ∧ backCarry e (L+2) i=0)) ∧
        backCarry e (L+2) (i+1)=0) := by
    rcases hSeed.1 with hOne | hNine
    · have hEi : e i=10 := (hOriginal.2.2.1 hOne.1).2.1
      rcases scalar_e_one (output e i) (carry e (i+1))
          (backCarry e (L+2) i) (backCarry e (L+2) (i+1))
          (output_bounded e i) hEBackNextBound
          (by simpa only [hEi] using hECurrent)
          (by simpa only [hEi] using hGrowingNextReduced) with
        ⟨hLow, hBack, hNext⟩
      exact ⟨Or.inl ⟨hOne.1, hLow, hBack⟩, hNext⟩
    · have hEi : e i=1 := (hOriginal.2.2.2 hNine.1).2.1
      rcases scalar_e_nine (output e i) (carry e (i+1))
          (backCarry e (L+2) i) (backCarry e (L+2) (i+1))
          hEBackNextBound
          (by simpa only [hEi] using hECurrent)
          (by simpa only [hEi] using hGrowingNextReduced) with
        ⟨hLow, hBack, hNext⟩
      exact ⟨Or.inr ⟨hNine.1, hLow, hBack⟩, hNext⟩
  have hEBackNext : backCarry e (L+2) (i+1)=0 := hBackCases.2
  have hEBackOutput :
      backOutput e (L+2) (i+1)=backCarry e (L+2) (i+2) := by
    simpa only [Nat.add_assoc, hENext, hEBackNext, Nat.mul_zero,
      Nat.add_zero, Nat.zero_add] using
      (back_column_equation e (L+2) (i+1) he.2.2.2.1 hEIndex.1)
  have hEBackAfterBound : backCarry e (L+2) (i+2)≤1 := by
    simpa only [backCarry] using
      (carry_bounded e (L+2) he.2.2.1
        ((L+2)-(i+2)) (Nat.sub_le (L+2) (i+2)))
  have hGrowingAfter :=
    growing_balance e (L+2) ((i+1)+1) he
      (Nat.zero_lt_succ (i+1)) hEIndex.2 hEG
  rw [hED ((i+1)+1) hEIndex.2] at hGrowingAfter
  have hGrowingAfterReduced :
      d (i+2)+10*carry e (i+3) =
        e (i+2)+backCarry e (L+2) (i+2) := by
    simpa only [Nat.add_sub_cancel, Nat.add_assoc, hENext,
      hELowAfter, hEBackNext, Nat.add_zero, Nat.zero_add] using hGrowingAfter
  have hEAfter :
      output e (i+2)+10*carry e (i+3)=e (i+2) := by
    simpa only [Nat.add_assoc, hELowAfter, Nat.add_zero] using
      (column_equation e (i+2))
  have hNextDigit :=
    scalar_next_digit (d (i+2)) (e (i+2)) (output e (i+2))
      (carry e (i+3)) (backCarry e (L+2) (i+2))
      (output_bounded e (i+2)) hEBackAfterBound hEAfter hGrowingAfterReduced
  exact ⟨hBackCases.1, hENext, hELowAfter, hEBackNext, hEBackOutput,
    hEBackAfterBound, hNextDigit.1, hNextDigit.2⟩

#print axioms three_growing_nine_one_following_reflected_e

end P196.Direct196Nongrowth.ThreeGrowingNineOneFollowingReflectedE
