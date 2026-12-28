import P196.Direct196Nongrowth.Foundation

/-!
SOURCE_ONLY_UNCOMPILED.
A growing admissible row whose first output columns are 1 和 7 has two
correlated outer-fringe phases when its reflected carry at 2 is zero.
The exact two-column boundary N=2 remains in the interface.
Only Foundation equations are used; no classifier, new guard or native run.
-/
namespace P196.Direct196Nongrowth.GrowingOneSevenFringe

open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem fringe_one_room (N : Nat) (hN : 2≤N) : 1<N := by
  omega

private theorem fringe_outer_index (N : Nat) (hN : 2≤N) : N-1+1=N := by
  omega

private theorem fringe_outer_scalar (a c : Nat)
    (ha : 0<a) (hc : c≤1) (he : 1+10*c=a+1) :
    a=10 ∧ c=1 := by
  omega

private theorem fringe_reflected_first (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) (hi : 1<N)
    (hBack2 : backCarry q N 2=0) :
    backCarry q N 1=q 1/10 := by
  have he := (folded_carry_transition q N 1 hi hq.2.2.2.1).2
  have hind : N-1-1=N-2 := by omega
  have hZero : carry q (N-2)=0 := hBack2
  simpa only [backCarry,hind,hZero,Nat.add_zero] using he

private theorem fringe_second_scalar (a c b : Nat)
    (ha : a≤18) (hr : b=a/10)
    (he : 7+10*(c+1)=a+10+1+b) :
    (a=6 ∧ c=0 ∧ b=0) ∨ (a=15 ∧ c=1 ∧ b=1) := by
  omega

theorem growing_one_seven_fringe
    (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) (hN : 2≤N)
    (hGrow : carry q N=1)
    (h0 : nextColumns q N 0=1)
    (h1 : nextColumns q N 1=7)
    (hBack2 : backCarry q N 2=0) :
    q 0=10 ∧ carry q 1=1 ∧
      ((q 1=6 ∧ carry q 2=0 ∧ backCarry q N 1=0) ∨
       (q 1=15 ∧ carry q 2=1 ∧ backCarry q N 1=1)) := by
  have hi := fringe_one_room N hN
  have hOuter := next_column_overflow_outer q N hq.1 hGrow
  rw [h0] at hOuter
  obtain ⟨hQZero,hLowOne⟩ := fringe_outer_scalar (q 0) (carry q 1)
    hq.2.1 (carry_bounded q N hq.2.2.1 1 (Nat.le_of_lt hi)) hOuter
  have hInterior := next_column_overflow_interior q N 1
    (by decide) hi hq.2.2.2.1 hGrow
  change nextColumns q N 1+10*(carry q 2+carry q (N-1+1)) =
    q 1+q 0+carry q 1+backCarry q N 1 at hInterior
  rw [fringe_outer_index N hN,hGrow,h1,hQZero,hLowOne] at hInterior
  have hBackOne := fringe_reflected_first q N hq hi hBack2
  exact ⟨hQZero,hLowOne,
    fringe_second_scalar (q 1) (carry q 2) (backCarry q N 1)
      (hq.2.2.1 1 hi) hBackOne hInterior⟩

#print axioms growing_one_seven_fringe
end P196.Direct196Nongrowth.GrowingOneSevenFringe
