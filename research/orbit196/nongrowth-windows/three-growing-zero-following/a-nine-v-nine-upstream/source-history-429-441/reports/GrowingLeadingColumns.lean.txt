import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
Leading columns of two and three SAME growing admissible rows.
The existing Foundation small-outer theorem supplies the lower bounds.
No local column, extra room, guard, physical realization or native result is assumed.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingLeadingColumns

private theorem small_not_eight (x : Nat) (h : ¬ x≤8) : 9≤x := by
  omega

private theorem growing_leading_lower (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hG : carry q L=1) : 9≤q 0 := by
  apply small_not_eight (q 0)
  intro hSmall
  have hZero := NormalizationBridge.outer_small_no_overflow q L ha hSmall
  exact Nat.one_ne_zero (hG.symm.trans hZero)

private theorem small_column_window (x c o : Nat)
    (ho : o≤9) (h : o+10*c=x) :
    10*c≤x ∧ x≤10*c+9 := by
  constructor <;> omega

private theorem small_two_leading (x y c : Nat)
    (hx : 9≤x) (hxUpper : x≤18) (hy : 9≤y)
    (hLower : 10*c≤x) (hUpper : x≤10*c+9)
    (hMap : y+10*c=x+1) :
    (x=9 ∧ y=10 ∧ c=0) ∨ (x=18 ∧ y=9 ∧ c=1) := by
  by_cases hC : c=0
  · exact Or.inl ⟨by omega,by omega,hC⟩
  · exact Or.inr ⟨by omega,by omega,by omega⟩

private theorem small_three_leading (f a e cf ca : Nat)
    (hFA : (f=9 ∧ a=10 ∧ cf=0) ∨ (f=18 ∧ a=9 ∧ cf=1))
    (hAE : (a=9 ∧ e=10 ∧ ca=0) ∨ (a=18 ∧ e=9 ∧ ca=1)) :
    f=18 ∧ a=9 ∧ e=10 ∧ cf=1 ∧ ca=0 := by
  rcases hFA with hNine | hEighteen <;>
    rcases hAE with hANine | hAEighteen <;> omega

private theorem small_ten_carry (c o : Nat)
    (ho : o≤9) (h : o+10*c=10) : c=1 := by
  omega

theorem two_growing_leading_columns
    (f a : Nat → Nat) (L : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1)
    (hFA : ∀ j, j<L → nextColumns f L j=a j) :
    (f 0=9 ∧ a 0=10 ∧ carry f 1=0) ∨
    (f 0=18 ∧ a 0=9 ∧ carry f 1=1) := by
  have hFLower := growing_leading_lower f L hf hFG
  have hALower := growing_leading_lower a (L+1) ha hAG
  have hOuter := next_column_overflow_outer f L hf.1 hFG
  rw [hFA 0 hf.1] at hOuter
  have hFZero : carry f 0=0 := rfl
  have hWindow := small_column_window (f 0) (carry f 1) (output f 0)
    (output_bounded f 0)
    (by simpa only [hFZero,Nat.add_zero] using column_equation f 0)
  exact small_two_leading (f 0) (a 0) (carry f 1)
    hFLower (hf.2.2.1 0 hf.1) hALower hWindow.1 hWindow.2 hOuter

theorem three_growing_leading_columns
    (f a e : Nat → Nat) (L : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1)
    (hEG : carry e (L+2)=1)
    (hFA : ∀ j, j<L → nextColumns f L j=a j)
    (hAE : ∀ j, j<L+1 → nextColumns a (L+1) j=e j) :
    f 0=18 ∧ a 0=9 ∧ e 0=10 ∧
    carry f 1=1 ∧ carry a 1=0 ∧ carry e 1=1 := by
  have hFirst := two_growing_leading_columns f a L hf ha hFG hAG hFA
  have hSecond := two_growing_leading_columns a e (L+1) ha he hAG hEG hAE
  rcases small_three_leading (f 0) (a 0) (e 0) (carry f 1) (carry a 1)
    hFirst hSecond with ⟨hF,hA,hE,hCF,hCA⟩
  have hEZero : carry e 0=0 := rfl
  have hCE : carry e 1=1 :=
    small_ten_carry (carry e 1) (output e 0) (output_bounded e 0)
      (by simpa only [hEZero,hE,Nat.add_zero] using column_equation e 0)
  exact ⟨hF,hA,hE,hCF,hCA,hCE⟩

#print axioms two_growing_leading_columns
#print axioms three_growing_leading_columns

end P196.Direct196Nongrowth.GrowingLeadingColumns
