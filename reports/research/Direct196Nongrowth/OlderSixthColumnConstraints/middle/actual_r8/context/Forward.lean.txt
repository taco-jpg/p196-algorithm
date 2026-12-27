import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open DecimalDigits FoldedDecimal

namespace P196.Direct196Nongrowth.NongrowingSixThirteenPrefix

private theorem low_four_of_sixteen
    (h : Nat → Nat) (W : Nat) (hh : Admissible W h)
    (hW : 6≤W) (hThird : h 3=16) :
    carry h 4=1 := by
  have hBound : carry h 3≤1 :=
    carry_bounded h W hh.2.2.1 3 (by omega)
  change (h 3+carry h 3)/10=1
  rw [hThird]
  omega

private theorem reflected_next_carry
    (h : Nat → Nat) (W : Nat) (hh : Admissible W h)
    (hW : 6≤W) :
    carry h (W-5)=(h 5+carry h (W-6))/10 := by
  have hIndex : W-1-5=W-6 := by omega
  have hSucc : W-6+1=W-5 := by omega
  have hSym := hh.2.2.2.1 5 (by omega)
  rw [hIndex] at hSym
  calc
    carry h (W-5)=carry h (W-6+1) :=
      congrArg (carry h) hSucc.symm
    _=(h (W-6)+carry h (W-6))/10 := rfl
    _=(h 5+carry h (W-6))/10 := by rw [←hSym]

theorem nongrowing_six_to_thirteen_forces_next_upper_nine
    (h : Nat → Nat) (W : Nat) (hh : Admissible W h)
    (hW : 6≤W) (hNG : carry h W=0)
    (hThird : h 3=16) (hFourth : h 4=6)
    (hNext : nextColumns h W 4=13) :
    h 5≤9 ∧ carry h (W-5)=0 ∧ carry h 4=1 := by
  have hLow := low_four_of_sixteen h W hh hW hThird
  have hBound : carry h (W-5)≤1 :=
    carry_bounded h W hh.2.2.1 (W-5) (Nat.sub_le _ _)
  have hIndex : W-1-4=W-5 := by omega
  have hEmit :=
    folded_emission_no_overflow h W 4 (by omega) hh.2.2.2.1 hNG
  rw [hFourth,hLow,hIndex,hNext] at hEmit
  have hBackZero : carry h (W-5)=0 := by omega
  have hBack := reflected_next_carry h W hh hW
  have hUpper : h 5≤9 := by omega
  exact ⟨hUpper,hBackZero,hLow⟩

theorem nongrowing_six_with_eighteen_forces_fourteen
    (h : Nat → Nat) (W : Nat) (hh : Admissible W h)
    (hW : 6≤W) (hNG : carry h W=0)
    (hThird : h 3=16) (hFourth : h 4=6)
    (hFifth : h 5=18) :
    nextColumns h W 4=14 := by
  have hLow := low_four_of_sixteen h W hh hW hThird
  have hInnerBound : carry h (W-6)≤1 :=
    carry_bounded h W hh.2.2.1 (W-6) (Nat.sub_le _ _)
  have hBack := reflected_next_carry h W hh hW
  rw [hFifth] at hBack
  have hBackOne : carry h (W-5)=1 := by omega
  have hIndex : W-1-4=W-5 := by omega
  have hEmit :=
    folded_emission_no_overflow h W 4 (by omega) hh.2.2.2.1 hNG
  rw [hFourth,hLow,hIndex,hBackOne] at hEmit
  exact hEmit

end P196.Direct196Nongrowth.NongrowingSixThirteenPrefix
