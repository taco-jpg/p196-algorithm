import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth

/-!
SOURCE_ONLY_UNCOMPILED.
The exact child prefix 10,(6 or 15),4,9 fixes three correlated predecessor
fringes. Nongrowth is derived by the imported prefix core, not assumed.
The boundary N=4 and all actual low/reflected carry correlations are retained.
-/
namespace P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNinePredecessor

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNongrowth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem fringe_rooms (N : Nat) (hN : 4≤N) :
    1<N ∧ 2<N ∧ 3<N := by
  omega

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

private theorem fringe_outer_phase (x c b : Nat)
    (hb : b≤1) (hc : c=x/10) (hr : 0=(x+b)/10)
    (he : 10+10*c=2*x+b) :
    x=5 ∧ c=0 ∧ b=0 := by
  omega

private theorem fringe_second_phase (u x c b : Nat)
    (hu : u=6 ∨ u=15) (hb : b≤1)
    (hc : c=x/10) (hr : 0=(x+b)/10)
    (he : u+10*c=2*x+b) :
    c=0 ∧ ((u=6 ∧ x=3 ∧ b=0) ∨
      (u=15 ∧ x=7 ∧ b=1)) := by
  omega

private theorem fringe_third_phase (x c s b : Nat)
    (hb : b≤1) (hc : c=x/10) (hr : s=(x+b)/10)
    (he : 4+10*(c+s)=2*x+b) :
    b=0 ∧ x=10*s+2 ∧ c=s := by
  omega

private theorem fringe_fourth_low_zero (x c b : Nat)
    (hb : b≤1) (hc : c=x/10) (hr : 0=(x+b)/10)
    (he : 9+10*c=2*x+b) :
    x=4 ∧ c=0 ∧ b=1 := by
  omega

private theorem fringe_fourth_low_one (x c b : Nat)
    (hb : b≤1) (hc : c=(x+1)/10) (hr : 0=(x+b)/10)
    (he : 9+10*c=2*x+1+b) :
    b=0 ∧ ((x=4 ∧ c=0) ∨ (x=9 ∧ c=1)) := by
  omega

theorem child_ten_six_or_fifteen_four_nine_predecessor
    (q : Nat→Nat) (N : Nat)
    (hq : Admissible N q) (hN : 4≤N)
    (h0 : nextColumns q N 0=10)
    (h1 : nextColumns q N 1=6 ∨ nextColumns q N 1=15)
    (h2 : nextColumns q N 2=4)
    (h3 : nextColumns q N 3=9) :
    carry q N=0 ∧ q 0=5 ∧ carry q 1=0 ∧ carry q 2=0 ∧
      backCarry q N 1=0 ∧ backCarry q N 3=0 ∧
      ((nextColumns q N 1=6 ∧ q 1=3 ∧ q 2=2 ∧ q 3=4 ∧
        carry q 3=0 ∧ carry q 4=0 ∧
        backCarry q N 2=0 ∧ backCarry q N 4=1) ∨
       (nextColumns q N 1=15 ∧ q 1=7 ∧ q 2=12 ∧ q 3=4 ∧
        carry q 3=1 ∧ carry q 4=0 ∧
        backCarry q N 2=1 ∧ backCarry q N 4=0) ∨
       (nextColumns q N 1=15 ∧ q 1=7 ∧ q 2=12 ∧ q 3=9 ∧
        carry q 3=1 ∧ carry q 4=1 ∧
        backCarry q N 2=1 ∧ backCarry q N 4=0)) := by
  have hN3 : 3≤N := Nat.le_trans (by decide : 3≤4) hN
  have hZero := child_ten_six_or_fifteen_four_nongrowth q N hq hN3 h0 h1 h2
  obtain ⟨hOne,hTwo,hThree⟩ := fringe_rooms N hN
  have hLowZero : carry q 0=0 := rfl
  have hBackZero : backCarry q N 0=0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
  obtain ⟨hCOne,hBZero⟩ := fringe_carry_equations q N 0 hq hq.1
  simp only [hLowZero,Nat.add_zero] at hCOne
  simp only [hBackZero] at hBZero
  have hEqZero := fringe_nongrowing_equation q N 0 hq hq.1 hZero
  simp only [h0,hLowZero,hBackZero,Nat.add_zero] at hEqZero
  obtain ⟨hQZero,hLowOne,hBackOne⟩ :=
    fringe_outer_phase (q 0) (carry q 1) (backCarry q N 1)
      (backCarry_bounded q N 1 hq.2.2.1) hCOne hBZero hEqZero
  obtain ⟨hCTwo,hBOne⟩ := fringe_carry_equations q N 1 hq hOne
  simp only [hLowOne,Nat.add_zero] at hCTwo
  simp only [hBackOne] at hBOne
  have hEqOne := fringe_nongrowing_equation q N 1 hq hOne hZero
  simp only [hLowOne,hBackOne,Nat.add_zero] at hEqOne
  obtain ⟨hLowTwo,hFirstPhases⟩ :=
    fringe_second_phase (nextColumns q N 1) (q 1) (carry q 2)
      (backCarry q N 2) h1 (backCarry_bounded q N 2 hq.2.2.1)
      hCTwo hBOne hEqOne
  obtain ⟨hCThree,hBTwo⟩ := fringe_carry_equations q N 2 hq hTwo
  simp only [hLowTwo,Nat.add_zero] at hCThree
  have hEqTwo := fringe_nongrowing_equation q N 2 hq hTwo hZero
  simp only [h2,hLowTwo,Nat.add_zero] at hEqTwo
  obtain ⟨hBackThree,hQTwoForm,hLowThreeForm⟩ :=
    fringe_third_phase (q 2) (carry q 3) (backCarry q N 2)
      (backCarry q N 3) (backCarry_bounded q N 3 hq.2.2.1)
      hCThree hBTwo hEqTwo
  obtain ⟨hCFour,hBThree⟩ := fringe_carry_equations q N 3 hq hThree
  simp only [hBackThree] at hBThree
  have hEqThree := fringe_nongrowing_equation q N 3 hq hThree hZero
  simp only [h3,hBackThree,Nat.add_zero] at hEqThree
  have hBackFourBound := backCarry_bounded q N 4 hq.2.2.1
  refine ⟨hZero,hQZero,hLowOne,hLowTwo,hBackOne,hBackThree,?_⟩
  rcases hFirstPhases with ⟨hChildOne,hQOne,hBackTwo⟩ |
    ⟨hChildOne,hQOne,hBackTwo⟩
  · have hQTwo : q 2=2 := by
      simpa only [hBackTwo,Nat.mul_zero,Nat.zero_add] using hQTwoForm
    have hLowThree : carry q 3=0 := hLowThreeForm.trans hBackTwo
    simp only [hLowThree,Nat.add_zero] at hCFour hEqThree
    obtain ⟨hQThree,hLowFour,hBackFour⟩ :=
      fringe_fourth_low_zero (q 3) (carry q 4) (backCarry q N 4)
        hBackFourBound hCFour hBThree hEqThree
    exact Or.inl ⟨hChildOne,hQOne,hQTwo,hQThree,
      hLowThree,hLowFour,hBackTwo,hBackFour⟩
  · have hQTwo : q 2=12 := by
      simpa only [hBackTwo,Nat.mul_one] using hQTwoForm
    have hLowThree : carry q 3=1 := hLowThreeForm.trans hBackTwo
    simp only [hLowThree] at hCFour hEqThree
    obtain ⟨hBackFour,hLastPhases⟩ :=
      fringe_fourth_low_one (q 3) (carry q 4) (backCarry q N 4)
        hBackFourBound hCFour hBThree hEqThree
    rcases hLastPhases with ⟨hQThree,hLowFour⟩ | ⟨hQThree,hLowFour⟩
    · exact Or.inr (Or.inl ⟨hChildOne,hQOne,hQTwo,hQThree,
        hLowThree,hLowFour,hBackTwo,hBackFour⟩)
    · exact Or.inr (Or.inr ⟨hChildOne,hQOne,hQTwo,hQThree,
        hLowThree,hLowFour,hBackTwo,hBackFour⟩)

#print axioms child_ten_six_or_fifteen_four_nine_predecessor
end P196.Direct196Nongrowth.ChildTenSixOrFifteenFourNinePredecessor
