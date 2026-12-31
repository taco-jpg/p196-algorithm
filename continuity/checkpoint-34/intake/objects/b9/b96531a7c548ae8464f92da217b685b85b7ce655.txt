import Lean
import P196.Actual196FirstGrowingFifteenEThreeEightScalar

/-!
Incoming ninth-column correlations for the retained terminal-twelve branch.
The source-nine wrap keeps target7 and is retained explicitly.
-/
namespace Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar
open SevenColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem shifted_five_carry
    (p r : Nat) (hp : p<2) (hr : r<2) : carry (5+9*p) r=p := by
  have hc : p=0 ∨ p=1 := by omega
  rcases hc with hp0 | hp1
  · simpa only [hp0,Nat.mul_zero,Nat.add_zero] using
      (eThreeEightAccepted% small_column_carry) 5 r (by decide) hr
  · simpa only [hp1,Nat.mul_one,Nat.reduceAdd] using
      (eThreeEightAccepted% high_column_carry) 14 r (by decide) (by decide) hr

private theorem shifted_five_digit_lower
    (p r : Nat) (hp : p<2) (hr : r<2) : 4≤lowDigit (5+9*p) r := by
  have hc : p=0 ∨ p=1 := by omega
  rcases hc with hp0 | hp1
  · have hd := (eThreeEightAccepted% small_column_digit) 5 r (by omega)
    rw [hp0,Nat.mul_zero,Nat.add_zero,hd]
    omega
  · have hd := (eThreeEightAccepted% high_column_digit) 14 r
      (by decide) (by decide) hr
    rw [hp1,Nat.mul_one]
    change 4≤lowDigit 14 r
    rw [hd]
    omega

theorem shifted_five_output_lower
    (p r x l j : Nat) (hp : p<2) (hr : r<2)
    (hem : j=lowDigit x l+lowDigit (5+9*p) r) : 4≤j := by
  have hd := shifted_five_digit_lower p r hp hr
  omega

theorem twelve_middle_incoming
    (i j r : Nat) (hi4 : 4≤i) (hi7 : i≤7)
    (hj4 : 4≤j) (hj15 : j≤15) (hr : r<2)
    (hem : i=lowDigit j 1+lowDigit 13 (carry j r)) :
    j=i+5 ∧ carry j r=1 := by
  by_cases hj8 : j≤8
  · have hc := (eThreeEightAccepted% small_column_carry) j r hj8 hr
    have hd := (eThreeEightAccepted% small_column_digit) j 1 (by omega)
    rw [hc,hd] at hem
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
    omega
  · by_cases hj9 : j=9
    · have hc := (eThreeEightAccepted% nine_column_carry) r hr
      have hd := (eThreeEightAccepted% high_column_digit) 13 r
        (by decide) (by decide) hr
      rw [hj9,hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      have hi : i=4 := by omega
      have hr1 : r=1 := by omega
      constructor
      · omega
      · rw [hj9,hc,hr1]
    · have hj10 : 10≤j := by omega
      have hj18 : j≤18 := by omega
      have hc := (eThreeEightAccepted% high_column_carry) j r hj10 hj18 hr
      have hd := (eThreeEightAccepted% high_column_digit) j 1 hj10 hj18 (by decide)
      rw [hc,hd] at hem
      simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hem
      exact ⟨by omega,hc⟩

private theorem six_ninth_impossible
    (h g f ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hIH : h=lowDigit 6 0+lowDigit 6 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFr : carry f fr=0) : False := by
  have hi0 := (eThreeEightAccepted% small_column_digit) 6 0 (by decide)
  have hir' := (eThreeEightAccepted% small_column_digit) 6 ir (by omega)
  rw [hi0,hir'] at hIH
  have hhl : 10≤h := by omega
  have hhu : h≤18 := by omega
  have hh1 := (eThreeEightAccepted% high_column_digit) h 1 hhl hhu (by decide)
  have hhr' := (eThreeEightAccepted% high_column_digit) h hr hhl hhu hhr
  rw [hh1,hhr'] at hHG
  have hgl : 5≤g := by omega
  have hgu : g≤8 := by omega
  have hg1 := (eThreeEightAccepted% small_column_digit) g 1 (by omega)
  have hgr' := (eThreeEightAccepted% small_column_digit) g gr (by omega)
  rw [hg1,hgr'] at hGF
  have hfu := (eThreeEightAccepted% reverse_zero_upper) f fr hFr
  omega

private theorem four_to_seven_without_six
    (i : Nat) (hi4 : 4≤i) (hi7 : i≤7) (hne : i≠6) :
    i=4 ∨ i=5 ∨ i=7 := by omega

theorem twelve_ninth_target_cases
    (i h g f ir hr gr fr : Nat)
    (hi4 : 4≤i) (hi7 : i≤7)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFr : carry f fr=0) : i=4 ∨ i=5 ∨ i=7 := by
  have hne : i≠6 := by
    intro hi6
    rw [hi6] at hIH
    exact six_ninth_impossible h g f ir hr gr fr hir hhr hgr hIH hHG hGF hFr
  exact four_to_seven_without_six i hi4 hi7 hne

theorem seven_ninth_values
    (h g f e ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIH : h=lowDigit 7 0+lowDigit 7 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hGr : carry g gr=0) (hFr : carry f fr=0) :
    ir=0 ∧ h=14 ∧ hr=0 ∧ g=9 ∧ gr=0 ∧ f=9 ∧ fr=0 ∧ e=9 := by
  have hi0 := (eThreeEightAccepted% small_column_digit) 7 0 (by decide)
  have hir' := (eThreeEightAccepted% small_column_digit) 7 ir (by omega)
  rw [hi0,hir'] at hIH
  have hhl : 10≤h := by omega
  have hhu : h≤18 := by omega
  have hh1 := (eThreeEightAccepted% high_column_digit) h 1 hhl hhu (by decide)
  have hhr' := (eThreeEightAccepted% high_column_digit) h hr hhl hhu hhr
  rw [hh1,hhr'] at hHG
  have hgu := (eThreeEightAccepted% reverse_zero_upper) g gr hGr
  have hir0 : ir=0 := by omega
  have hh14 : h=14 := by omega
  have hhr0 : hr=0 := by omega
  have hg9 : g=9 := by omega
  have hgrCarry := (eThreeEightAccepted% nine_column_carry) gr hgr
  have hgr0 : gr=0 := by
    rw [hg9,hgrCarry] at hGr
    exact hGr
  have hf9 : f=9 := by
    simpa only [hg9,hgr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
  have hfrCarry := (eThreeEightAccepted% nine_column_carry) fr hfr
  have hfr0 : fr=0 := by
    rw [hf9,hfrCarry] at hFr
    exact hFr
  have he9 : e=9 := by
    simpa only [hf9,hfr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE
  exact ⟨hir0,hh14,hhr0,hg9,hgr0,hf9,hfr0,he9⟩

theorem nine_delayed_reverse_one_upper
    (p c r : Nat) (hrev : carry p r=1)
    (hem : c=lowDigit p 0+lowDigit 9 (carry p r)) : c≤9 := by
  have hd : lowDigit 9 1=0 := by decide
  rw [hrev,hd,Nat.add_zero] at hem
  rw [hem]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))

theorem nine_one_eight_nine_terminal_cases
    (a p c er ar pr : Nat) (her : er<2) (har : ar<2) (hpr : pr<2)
    (hEA : a=lowDigit 9 0+lowDigit 1 (carry 9 er))
    (hAP : p=lowDigit a 0+lowDigit 8 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 9 (carry p pr))
    (hPr : carry p pr=1) :
    a=10+er ∧ p=9+er ∧
      ((er=0 ∧ pr=1 ∧ c=9) ∨ (er=1 ∧ c=0)) := by
  have herCarry := (eThreeEightAccepted% nine_column_carry) er her
  have heDigit := (eThreeEightAccepted% small_column_digit) 1 er (by omega)
  rw [herCarry,heDigit] at hEA
  simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hEA
  have ha : a=10+er := by omega
  have hal : 10≤a := by omega
  have hau : a≤18 := by omega
  have harCarry := (eThreeEightAccepted% high_column_carry) a ar hal hau har
  have haDigit := (eThreeEightAccepted% high_column_digit) a 0 hal hau (by decide)
  rw [harCarry,haDigit] at hAP
  simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hAP
  have hp : p=9+er := by omega
  refine ⟨ha,hp,?_⟩
  have hc : er=0 ∨ er=1 := by omega
  rcases hc with her0 | her1
  · have hp9 : p=9 := by omega
    have hprCarry := (eThreeEightAccepted% nine_column_carry) pr hpr
    have hpr1 : pr=1 := by
      rw [hp9,hprCarry] at hPr
      exact hPr
    have hc9 : c=9 := by
      rw [hPr,hp9] at hPC
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC
    exact Or.inl ⟨her0,hpr1,hc9⟩
  · have hp10 : p=10 := by omega
    have hc0 : c=0 := by
      rw [hPr,hp10] at hPC
      simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC
    exact Or.inr ⟨her1,hc0⟩

#print axioms shifted_five_carry
#print axioms shifted_five_output_lower
#print axioms twelve_middle_incoming
#print axioms twelve_ninth_target_cases
#print axioms seven_ninth_values
#print axioms nine_delayed_reverse_one_upper
#print axioms nine_one_eight_nine_terminal_cases

end Actual196FirstGrowingFifteenEThreeEightTwelveIncomingScalar
