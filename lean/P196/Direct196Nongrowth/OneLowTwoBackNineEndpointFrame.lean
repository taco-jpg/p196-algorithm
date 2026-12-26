import P196.Direct196Nongrowth.OneLowTwoBackNineCorridor

/-! The original leading digit excludes the reflected endpoint of an existing frame.
This is an actual-row boundary lemma, not a scalar census or a recurrence assertion. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackNineEndpointFrame
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem first_digit_successor_low_one
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hL0 : 0<L) (hU0 : carry u L=0) (hFirst : u 0=1) :
    carry (nextColumns u L) 1=0 := by
  let T := nextColumns u L
  have hLow : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [hFirst]
  have hBack : carry u (L-1)≤1 :=
    carry_bounded u L hu.2.2.1 (L-1) (Nat.sub_le _ _)
  have hColumn := next_column_no_overflow u L 0 hL0 hu.2.2.2.1 hU0
  change T 0+10*(carry u 1+carry u L)=
    2*u 0+0+carry u (L-1) at hColumn
  rw [hLow,hU0,hFirst] at hColumn
  have hUpper : T 0<10 := by omega
  change (T 0+0)/10=0
  exact Nat.div_eq_of_lt (by omega)

theorem same_frame_is_interior
    (e u : Nat → Nat) (E L i base : Nat)
    (hu : Admissible L u) (hEL : L=E+1)
    (hU0 : carry u L=0) (hFirst : u 0=1)
    (hi : i≤E) (hFrame : Frame e u E L i base) :
    i<E := by
  have hOne : carry (nextColumns u L) 1=0 :=
    first_digit_successor_low_one u L hu (by omega) hU0 hFirst
  have hNot : i≠E := by
    intro hEqual
    obtain ⟨_,_,_,_,_,hBack,_,_⟩ := hFrame
    have hIndex : L-i=1 := by omega
    have hBad : carry (nextColumns u L) 1=1 := by
      rw [hIndex] at hBack
      exact hBack
    exact (by decide : (0 : Nat)≠1) (hOne.symm.trans hBad)
  omega

end P196.Direct196Nongrowth.OneLowTwoBackNineEndpointFrame
