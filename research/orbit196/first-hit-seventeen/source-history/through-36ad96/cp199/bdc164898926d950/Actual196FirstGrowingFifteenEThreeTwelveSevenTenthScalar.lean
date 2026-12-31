import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightScalar

/-!
Selected target-seven tenth-position balances. The source-nine alternatives
are retained in the two target cases; all reverse ports are independent
inputs until their own recurrence fixes them.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar
open SevenColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem small_nongrowing_shape
    (x y r : Nat) (hr : r<2)
    (hback : carry x r=0)
    (hem : y=lowDigit x 0+lowDigit x r) (hy : y≤9) :
    x≤4 ∧ y=2*x+r := by
  have hx := (eThreeEightAccepted% reverse_zero_upper) x r hback
  have hx8 : x≤8 := by
    by_cases hx9 : x=9
    · have hcarry := (eThreeEightAccepted% nine_column_carry) r hr
      have hr0 : r=0 := by
        rw [hx9,hcarry] at hback
        exact hback
      have hy18 : y=18 := by
        simpa only [hx9,hr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
      omega
    · omega
  have hd0 := (eThreeEightAccepted% small_column_digit) x 0 (by omega)
  have hdr := (eThreeEightAccepted% small_column_digit) x r (by omega)
  rw [hd0,hdr] at hem
  simp only [Nat.add_zero] at hem
  have hshape : y=2*x+r := by omega
  exact ⟨by omega,hshape⟩

private theorem small_middle_cases
    (i h g ir hr : Nat) (hi : 2≤i) (hir : ir<2) (hhr : hr<2)
    (hshape : h=2*i+ir) (hh : h≤9) (hg : g≤9)
    (hback : carry h hr=0)
    (hem : g=lowDigit h 1+lowDigit h hr) :
    ((i=2 ∧ ir=0 ∧ h=4) ∨ (i=4 ∧ ir=1 ∧ h=9)) ∧ hr=0 ∧ g=9 := by
  by_cases hh8 : h≤8
  · have hd1 := (eThreeEightAccepted% small_column_digit) h 1 (by omega)
    have hdr := (eThreeEightAccepted% small_column_digit) h hr (by omega)
    rw [hd1,hdr] at hem
    exact ⟨Or.inl ⟨by omega,by omega,by omega⟩,by omega,by omega⟩
  · have hh9 : h=9 := by omega
    have hcarry := (eThreeEightAccepted% nine_column_carry) hr hhr
    have hhr0 : hr=0 := by
      rw [hh9,hcarry] at hback
      exact hback
    have hg9 : g=9 := by
      simpa only [hh9,hhr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
    exact ⟨Or.inr ⟨by omega,by omega,hh9⟩,hhr0,hg9⟩

private theorem nine_zero_next
    (y r : Nat) (hr : r<2) (hback : carry 9 r=0)
    (hem : y=lowDigit 9 1+lowDigit 9 r) : r=0 ∧ y=9 := by
  have hcarry := (eThreeEightAccepted% nine_column_carry) r hr
  have hr0 : r=0 := hcarry.symm.trans hback
  have hy9 : y=9 := by
    simpa only [hr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
  exact ⟨hr0,hy9⟩

theorem twelve_seven_tenth_nongrowing
    (i h g f e ir hr gr fr er : Nat)
    (hi : 2≤i) (hir : ir<2) (hhr : hr<2)
    (hgr : gr<2) (hfr : fr<2) (her : er<2)
    (hIr : carry i ir=0) (hHr : carry h hr=0)
    (hGr : carry g gr=0) (hFr : carry f fr=0) (hEr : carry e er=0)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr) :
    ((i=2 ∧ ir=0 ∧ h=4) ∨ (i=4 ∧ ir=1 ∧ h=9)) ∧
      hr=0 ∧ g=9 ∧ gr=0 ∧ f=9 ∧ fr=0 ∧ e=9 ∧ er=0 := by
  have hh9 := (eThreeEightAccepted% reverse_zero_upper) h hr hHr
  have hg9 := (eThreeEightAccepted% reverse_zero_upper) g gr hGr
  obtain ⟨_hi4,hshape⟩ := small_nongrowing_shape i h ir hir hIr hIH hh9
  obtain ⟨hcases,hhr0,hg⟩ :=
    small_middle_cases i h g ir hr hi hir hhr hshape hh9 hg9 hHr hHG
  rw [hg] at hGr hGF
  obtain ⟨hgr0,hf⟩ := nine_zero_next f gr hgr hGr hGF
  rw [hf] at hFr hFE
  obtain ⟨hfr0,he⟩ := nine_zero_next e fr hfr hFr hFE
  have hcarry := (eThreeEightAccepted% nine_column_carry) er her
  have her0 : er=0 := by
    rw [he,hcarry] at hEr
    exact hEr
  exact ⟨hcases,hhr0,hg,hgr0,hf,hfr0,he,her0⟩

theorem twelve_seven_tenth_incoming
    (i j r : Nat) (hi : i=2 ∨ i=4) (hj6 : 6≤j) (hj18 : j≤18)
    (hr : r<2)
    (hem : i=lowDigit j 1+lowDigit 12 (carry j r)) :
    (i=2 ∧ j=9 ∧ r=0 ∧ carry j r=0) ∨
      (i=4 ∧ j=10 ∧ carry j r=1) := by
  by_cases hj8 : j≤8
  · have hc := (eThreeEightAccepted% small_column_carry) j r hj8 hr
    have hd := (eThreeEightAccepted% small_column_digit) j 1 (by omega)
    rw [hc,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    rcases hi with hi2 | hi4 <;> omega
  · by_cases hj9 : j=9
    · have hc := (eThreeEightAccepted% nine_column_carry) r hr
      have hd := (eThreeEightAccepted% high_column_digit) 12 r
        (by decide) (by decide) hr
      rw [hj9,hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      have hi2 : i=2 := by rcases hi with hi2 | hi4 <;> omega
      have hr0 : r=0 := by omega
      have hcarry : carry j r=0 := by
        rw [hj9,hc,hr0]
      exact Or.inl ⟨hi2,hj9,hr0,hcarry⟩
    · have hj10 : 10≤j := by omega
      have hc := (eThreeEightAccepted% high_column_carry) j r hj10 hj18 hr
      have hd := (eThreeEightAccepted% high_column_digit) j 1 hj10 hj18 (by decide)
      rw [hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      have hi4 : i=4 := by rcases hi with hi2 | hi4 <;> omega
      have hj : j=10 := by omega
      exact Or.inr ⟨hi4,hj,hc⟩

theorem twelve_seven_tenth_terminal
    (a p c ar pr : Nat) (har : ar<2) (hpr : pr<2)
    (hEA : a=lowDigit 9 0+lowDigit 9 0)
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 9 (carry p pr)) :
    a=18 ∧ p=10 ∧ c=0 ∧ carry a ar=1 ∧ carry p pr=1 := by
  have ha : a=18 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA
  have haCarry : carry a ar=1 := by
    rw [ha]
    exact (eThreeEightAccepted% high_column_carry) 18 ar
      (by decide) (by decide) har
  rw [haCarry,ha] at hAP
  have hp : p=10 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hAP
  have hpCarry : carry p pr=1 := by
    rw [hp]
    exact (eThreeEightAccepted% high_column_carry) 10 pr
      (by decide) (by decide) hpr
  rw [hpCarry,hp] at hPC
  have hc : c=0 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC
  exact ⟨ha,hp,hc,haCarry,hpCarry⟩

#print axioms twelve_seven_tenth_nongrowing
#print axioms twelve_seven_tenth_incoming
#print axioms twelve_seven_tenth_terminal

end Actual196FirstGrowingFifteenEThreeTwelveSevenTenthScalar
