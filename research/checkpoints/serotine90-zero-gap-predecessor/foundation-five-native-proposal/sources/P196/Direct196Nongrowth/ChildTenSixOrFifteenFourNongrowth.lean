import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
An admissible row whose first three output columns are 10, either 6 or 15,
and 4 cannot grow. The exact boundary N=3 remains in the interface.
Only the foundation's carry recurrences and overflow equations are used.
-/
namespace P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth

open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem child_room_indices (N : Nat) (hN : 3≤N) :
    1<N ∧ 2<N ∧ N-1+1=N ∧ N-2+1=N-1 ∧ N-1-1=N-2 := by
  omega

private theorem child_nonzero_bit (c : Nat) (hc : c≤1) (hZero : c≠0) :
    c=1 := by
  omega

private theorem child_outer_phase (x c : Nat) (hx : x≤18)
    (he : 10+10*c=x+1) : x=9 ∧ c=0 := by
  omega

private theorem child_first_back (b : Nat) (hb : b≤1)
    (he : 1=(9+b)/10) : b=1 := by
  omega

private theorem child_middle_phase (u x c b : Nat)
    (hu : u=6 ∨ u=15) (hc : c=x/10) (hb : b≤1)
    (hr : 1=(x+b)/10)
    (he : u+10*(c+1)=x+9+0+1) :
    u=6 ∧ x=16 ∧ c=1 := by
  omega

private theorem child_third_impossible (x c b : Nat)
    (hc : c=(x+1)/10)
    (he : 4+10*(c+1)=x+16+1+b) : False := by
  omega

theorem child_ten_six_or_fifteen_four_nongrowth
    (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) (hN : 3≤N)
    (h0 : nextColumns q N 0=10)
    (h1 : nextColumns q N 1=6 ∨ nextColumns q N 1=15)
    (h2 : nextColumns q N 2=4) :
    carry q N=0 := by
  by_cases hZero : carry q N=0
  · exact hZero
  have hGrow := child_nonzero_bit (carry q N)
    (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero
  obtain ⟨hRoomOne,hRoomTwo,hIndexOne,hIndexTwo,hReflectOne⟩ :=
    child_room_indices N hN
  have hOuter := next_column_overflow_outer q N hq.1 hGrow
  rw [h0] at hOuter
  obtain ⟨hQZero,hLowOne⟩ := child_outer_phase (q 0) (carry q 1)
    (hq.2.2.1 0 hq.1) hOuter
  have hReflectedZero :=
    (folded_carry_transition q N 0 hq.1 hq.2.2.2.1).2
  have hBackZeroEq : 1=(9+backCarry q N 1)/10 := by
    simpa only [backCarry,Nat.sub_zero,hGrow,hQZero] using hReflectedZero
  have hBackOne := child_first_back (backCarry q N 1)
    (backCarry_bounded q N 1 hq.2.2.1) hBackZeroEq
  have hLowTwoEq : carry q 2=q 1/10 := by
    change (q 1+carry q 1)/10=q 1/10
    rw [hLowOne,Nat.add_zero]
  have hBackOneEq : backCarry q N 1=(q 1+backCarry q N 2)/10 := by
    simpa only [backCarry,hReflectOne] using
      (folded_carry_transition q N 1 hRoomOne hq.2.2.2.1).2
  rw [hBackOne] at hBackOneEq
  have hInteriorOne := next_column_overflow_interior q N 1
    (by decide) hRoomOne hq.2.2.2.1 hGrow
  change nextColumns q N 1+10*(carry q 2+carry q (N-1+1)) =
    q 1+q 0+carry q 1+backCarry q N 1 at hInteriorOne
  rw [hIndexOne,hGrow,hQZero,hLowOne,hBackOne] at hInteriorOne
  obtain ⟨_,hQOne,hLowTwo⟩ :=
    child_middle_phase (nextColumns q N 1) (q 1) (carry q 2)
      (backCarry q N 2) h1 hLowTwoEq
      (backCarry_bounded q N 2 hq.2.2.1) hBackOneEq hInteriorOne
  have hInteriorTwo := next_column_overflow_interior q N 2
    (by decide) hRoomTwo hq.2.2.2.1 hGrow
  change nextColumns q N 2+10*(carry q 3+carry q (N-2+1)) =
    q 2+q 1+carry q 2+backCarry q N 2 at hInteriorTwo
  rw [hIndexTwo] at hInteriorTwo
  change nextColumns q N 2+10*(carry q 3+backCarry q N 1) =
    q 2+q 1+carry q 2+backCarry q N 2 at hInteriorTwo
  rw [h2,hBackOne,hQOne,hLowTwo] at hInteriorTwo
  have hLowThreeEq : carry q 3=(q 2+1)/10 := by
    change (q 2+carry q 2)/10=(q 2+1)/10
    rw [hLowTwo]
  exact False.elim
    (child_third_impossible (q 2) (carry q 3) (backCarry q N 2)
      hLowThreeEq hInteriorTwo)

#print axioms child_ten_six_or_fifteen_four_nongrowth
end P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth
