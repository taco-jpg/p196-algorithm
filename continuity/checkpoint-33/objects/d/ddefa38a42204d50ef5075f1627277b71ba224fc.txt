import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightScalar

/-!
One further column of the selected nine state. All coefficients and ports
are explicit. The exceptional source-nine cases remain in each inversion.
-/
namespace Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar
open SevenColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem nine_after_thirteen_source
    (j r : Nat) (hj : j≤15) (hr : r<2)
    (hem : 9=lowDigit j 1+lowDigit 13 (carry j r)) :
    j=5 ∨ j=14 := by
  by_cases hj8 : j≤8
  · have hc := (eThreeEightAccepted% small_column_carry) j r hj8 hr
    have hd := (eThreeEightAccepted% small_column_digit) j 1 (by omega)
    rw [hc,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    exact Or.inl (by omega)
  · by_cases hj9 : j=9
    · have hc := (eThreeEightAccepted% nine_column_carry) r hr
      have hd := (eThreeEightAccepted% high_column_digit) 13 r
        (by decide) (by decide) hr
      rw [hj9,hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      omega
    · have hj10 : 10≤j := by omega
      have hj18 : j≤18 := by omega
      have hc := (eThreeEightAccepted% high_column_carry) j r hj10 hj18 hr
      have hd := (eThreeEightAccepted% high_column_digit) j 1 hj10 hj18 (by decide)
      rw [hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      exact Or.inr (by omega)

private theorem five_or_fourteen_digit_upper
    (j r : Nat) (hj : j=5 ∨ j=14) (hr : r<2) : lowDigit j r≤6 := by
  rcases hj with hj5 | hj14
  · have hd := (eThreeEightAccepted% small_column_digit) 5 r (by omega)
    rw [hj5,hd]
    omega
  · have hd := (eThreeEightAccepted% high_column_digit) 14 r
      (by decide) (by decide) hr
    rw [hj14,hd]
    omega

theorem five_fourteen_following_upper
    (j x l r i : Nat) (hj : j=5 ∨ j=14) (hr : r<2)
    (hem : i=lowDigit x l+lowDigit j r) : i≤15 := by
  have hd := five_or_fourteen_digit_upper j r hj hr
  have hx : lowDigit x l<10 := Nat.mod_lt _ (by decide)
  omega

private theorem reverse_one_zero_lower_upper
    (i h r : Nat) (hi : i≤15) (hr : r<2)
    (hrev : carry i r=1)
    (hem : h=lowDigit i 0+lowDigit i r) : h≤11 := by
  have hil := (eThreeEightAccepted% reverse_one_lower) i r hr hrev
  by_cases hi9 : i=9
  · have hc := (eThreeEightAccepted% nine_column_carry) r hr
    have hr1 : r=1 := by
      rw [hi9,hc] at hrev
      exact hrev
    have hh : h=9 := by
      simpa only [hi9,hr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
    omega
  · have hi10 : 10≤i := by omega
    have hi18 : i≤18 := by omega
    have hd0 := (eThreeEightAccepted% high_column_digit) i 0 hi10 hi18 (by decide)
    have hdr := (eThreeEightAccepted% high_column_digit) i r hi10 hi18 hr
    rw [hd0,hdr] at hem
    omega

private theorem reverse_one_one_lower_upper
    (h g r : Nat) (hh : h≤11) (hr : r<2)
    (hrev : carry h r=1)
    (hem : g=lowDigit h 1+lowDigit h r) : g≤4 := by
  have hhl := (eThreeEightAccepted% reverse_one_lower) h r hr hrev
  by_cases hh9 : h=9
  · have hc := (eThreeEightAccepted% nine_column_carry) r hr
    have hr1 : r=1 := by
      rw [hh9,hc] at hrev
      exact hrev
    have hg : g=0 := by
      simpa only [hh9,hr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
    omega
  · have hh10 : 10≤h := by omega
    have hh18 : h≤18 := by omega
    have hd1 := (eThreeEightAccepted% high_column_digit) h 1 hh10 hh18 (by decide)
    have hdr := (eThreeEightAccepted% high_column_digit) h r hh10 hh18 hr
    rw [hd1,hdr] at hem
    omega

private theorem low_zero_output_upper
    (g f r : Nat) (hg : g≤4) (hr : r<2)
    (hem : f=lowDigit g 0+lowDigit g r) : f≤9 := by
  have hd0 := (eThreeEightAccepted% small_column_digit) g 0 (by omega)
  have hdr := (eThreeEightAccepted% small_column_digit) g r (by omega)
  rw [hd0,hdr] at hem
  omega

private theorem nine_output_and_next
    (f e r : Nat) (hf : f≤9) (hr : r<2)
    (hrev : carry f r=1)
    (hem : e=lowDigit f 0+lowDigit f r) : f=9 ∧ r=1 ∧ e=9 := by
  have hfl := (eThreeEightAccepted% reverse_one_lower) f r hr hrev
  have hf9 : f=9 := by omega
  have hc := (eThreeEightAccepted% nine_column_carry) r hr
  have hr1 : r=1 := by
    rw [hf9,hc] at hrev
    exact hrev
  have he9 : e=9 := by
    simpa only [hf9,hr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hem
  exact ⟨hf9,hr1,he9⟩

private theorem nine_four_delay_shape
    (e a r : Nat) (he : e=9) (hr : r<2)
    (hem : a=lowDigit e 0+lowDigit 4 (carry e r)) : a=13+r := by
  have hc := (eThreeEightAccepted% nine_column_carry) r hr
  have hd := (eThreeEightAccepted% small_column_digit) 4 r (by omega)
  rw [he,hc,hd] at hem
  simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
  omega

private theorem thirteen_fourteen_delay_shape
    (a p e r : Nat) (he : e<2) (hr : r<2)
    (ha : a=13+e)
    (hem : p=lowDigit a 1+lowDigit 14 (carry a r)) : p=9+e := by
  have hal : 10≤a := by omega
  have hau : a≤18 := by omega
  have hc := (eThreeEightAccepted% high_column_carry) a r hal hau hr
  have hd := (eThreeEightAccepted% high_column_digit) a 1 hal hau (by decide)
  rw [hc,hd] at hem
  simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
  omega

private theorem nine_ten_eleven_delay_upper
    (p c e r : Nat) (he : e<2) (hr : r<2)
    (hp : p=9+e)
    (hem : c=lowDigit p 1+lowDigit 11 (carry p r)) : c≤3 := by
  have heCases : e=0 ∨ e=1 := by omega
  rcases heCases with he0 | he1
  · have hp9 : p=9 := by omega
    have hc := (eThreeEightAccepted% nine_column_carry) r hr
    have hd := (eThreeEightAccepted% high_column_digit) 11 r
      (by decide) (by decide) hr
    rw [hp9,hc,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega
  · have hp10 : p=10 := by omega
    have hc := (eThreeEightAccepted% high_column_carry) p r
      (by omega) (by omega) hr
    rw [hc,hp10] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega

theorem fixed_ninth_state_next_impossible
    (i h g f e a p c ir hr gr fr er ar pr cr : Nat)
    (hi : i≤15)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2) (hcr : cr<2)
    (hIr : carry i ir=1) (hHr : carry h hr=1)
    (hFr : carry f fr=1) (hCr : carry c cr=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 4 (carry e er))
    (hAP : p=lowDigit a 1+lowDigit 14 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 11 (carry p pr)) : False := by
  have hh := reverse_one_zero_lower_upper i h ir hi hir hIr hIH
  have hg := reverse_one_one_lower_upper h g hr hh hhr hHr hHG
  have hf := low_zero_output_upper g f gr hg hgr hGF
  obtain ⟨_hf9,_hfr1,he9⟩ := nine_output_and_next f e fr hf hfr hFr hFE
  have ha := nine_four_delay_shape e a er he9 her hEA
  have hp := thirteen_fourteen_delay_shape a p er ar her har ha hAP
  have hc := nine_ten_eleven_delay_upper p c er pr her hpr hp hPC
  have hcl := (eThreeEightAccepted% reverse_one_lower) c cr hcr hCr
  exact (by decide : ¬ ((9:Nat)≤3)) (Nat.le_trans hcl hc)

#print axioms nine_after_thirteen_source
#print axioms five_fourteen_following_upper
#print axioms fixed_ninth_state_next_impossible

end Actual196FirstGrowingFifteenEThreeEightNineExclusionScalar
