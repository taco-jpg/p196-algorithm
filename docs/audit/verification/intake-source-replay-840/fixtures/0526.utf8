import Lean
import P196.Actual196C2BOneJZeroFirstGrowingEighthScalar

/-!
The remaining I15 sixth/eighth-column alternatives across the SAME emissions.
Accepted first-eight scalar helpers are referenced by exact private names.
This scalar layer asserts no actual entrance.
-/
namespace Actual196FirstGrowingFifteenRemainingScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fifteenEighthAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingEighthScalar
    (`Actual196C2BOneJZeroFirstGrowingEighthScalar ++ n.getId)))

private theorem fifteen_sixth_arithmetic
    (h g f e ir hr gr fr : Nat)
    (hgr : gr<2) (hfr : fr<2)
    (hir : ir=1) (hhr : hr=0)
    (hIH : h=lowDigit 15 1+lowDigit 15 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr) :
    h=12 ∧ g=5 ∧ f=11+gr ∧ e=2+2*gr+fr := by
  have hh : h=12 := by
    simpa only [hir,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
  have hg : g=5 := by
    simpa only [hh,hhr,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG
  have hd := (fifteenEighthAccepted% small_column_digit) 5 gr (by omega)
  rw [hg,hd] at hGF
  have hfraw : f=6+(5+gr) := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
  have hf : f=11+gr := by omega
  have hflo : 10≤f := by omega
  have hfhi : f≤18 := by omega
  have hd0 := (fifteenEighthAccepted% high_column_digit) f 0 hflo hfhi (by decide)
  have hdr := (fifteenEighthAccepted% high_column_digit) f fr hflo hfhi hfr
  rw [hd0,hdr] at hFE
  have he : e=2+2*gr+fr := by omega
  exact ⟨hh,hg,hf,he⟩

private theorem fifteen_sixth_bit_cases (e v gr fr : Nat)
    (hv0 : v=0) (hgr : gr<2) (hfr : fr<2)
    (hshape : e=2+2*gr+fr)
    (hcases :
      (v=0 ∧ ((2≤e ∧ e≤4) ∨ (11≤e ∧ e≤13))) ∨
      (v=1 ∧ (e≤2 ∨ (9≤e ∧ e≤11) ∨ e=18))) :
    (e=2 ∧ gr=0 ∧ fr=0) ∨
    (e=3 ∧ gr=0 ∧ fr=1) ∨
    (e=4 ∧ gr=1 ∧ fr=0) := by
  have he : (2≤e ∧ e≤4) ∨ (11≤e ∧ e≤13) := by
    rcases hcases with hcase | hcase
    · exact hcase.2
    · have hbad : 0=1 := hv0.symm.trans hcase.1
      cases hbad
  have hgCases : gr=0 ∨ gr=1 := by omega
  have hfCases : fr=0 ∨ fr=1 := by omega
  rcases hgCases with rfl | rfl <;>
    rcases hfCases with rfl | rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd] at hshape <;>
    subst e <;> first | decide | omega

theorem fifteen_sixth_same_emission_cases
    (h g f e a p c v ir hr gr fr er ar pr cr : Nat)
    (he : e≤18) (hp : p≤18) (hv : v<2)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2) (hcr : cr<2)
    (hIH : h=lowDigit 15 1+lowDigit 15 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGrev : carry g gr=v)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFrev : carry f fr+v=1)
    (hFE : e=lowDigit f 0+lowDigit f fr)
    (hEA : a=lowDigit e 1+lowDigit (16+v) (carry e er))
    (hAP : p=lowDigit a 0+lowDigit (6+v) (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit (11+v) (carry p pr))
    (hCrev : carry c cr=1) :
    v=0 ∧ ir=1 ∧ hr=0 ∧ h=12 ∧ g=5 ∧ f=11+gr ∧
      e=2+2*gr+fr ∧
      ((e=2 ∧ gr=0 ∧ fr=0) ∨
       (e=3 ∧ gr=0 ∧ fr=1) ∨
       (e=4 ∧ gr=1 ∧ fr=0)) := by
  have htail := (fifteenEighthAccepted% tail_e_cases)
    e a p c v er ar pr cr he hp hv her har hpr hcr hEA hAP hPC hCrev
  have hports := (fifteenEighthAccepted% first_four_port_cases)
    15 h g f e v ir hr gr fr (by decide) (by decide)
    hir hhr hgr hfr hIH hHG hGrev hGF hFrev hFE htail
  rcases hports with ⟨hv0,_hi15,hir1,hhr0⟩ |
    ⟨_hv0,hbad,_hir0,_hhr0⟩ |
    ⟨_hv1,hbad,_hir1⟩ | ⟨_hv1,hbad,_hother⟩
  · obtain ⟨hh,hg,hf,hes⟩ := fifteen_sixth_arithmetic
      h g f e ir hr gr fr hgr hfr hir1 hhr0 hIH hHG hGF hFE
    exact ⟨hv0,hir1,hhr0,hh,hg,hf,hes,
      fifteen_sixth_bit_cases e v gr fr hv0 hgr hfr hes htail⟩
  · cases hbad
  · cases hbad
  · cases hbad

private theorem nine_first_two_fields (h g ir hr : Nat)
    (hir : ir<2) (hhr : hr<2)
    (hIrev : carry 9 ir=1)
    (hIH : h=lowDigit 9 1+lowDigit 9 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr) :
    h=0 ∧ g=1+hr := by
  have hir1 : ir=1 := by
    change (9+ir)/10=1 at hIrev
    omega
  have hh : h=0 := by
    simpa only [hir1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
  have hd := (fifteenEighthAccepted% small_column_digit) 0 hr (by omega)
  rw [hh,hd] at hHG
  have hg : g=1+hr := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hHG
  exact ⟨hh,hg⟩

private theorem nine_third_zero_fourth_one_impossible
    (h g f ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIrev : carry 9 ir=1)
    (hIH : h=lowDigit 9 1+lowDigit 9 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFrev : carry f fr=1) : False := by
  have hg := (nine_first_two_fields h g ir hr hir hhr hIrev hIH hHG).2
  have hg2 : g≤2 := by omega
  have hd0 := (fifteenEighthAccepted% small_column_digit) g 0 (by omega)
  have hdr := (fifteenEighthAccepted% small_column_digit) g gr (by omega)
  rw [hd0,hdr] at hGF
  have hf5 : f≤5 := by omega
  have hf9 := (fifteenEighthAccepted% reverse_one_lower) f fr hfr hFrev
  omega

private theorem fifteen_e_three_eighth
    (i h g f ir hr gr fr : Nat)
    (hilo : 9≤i) (hihi : i≤14)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIrev : carry i ir=1) (hHrev : carry h hr=0)
    (hGrev : carry g gr=0) (hFrev : carry f fr=1)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr) :
    i=10 ∨ i=11 ∨ i=14 := by
  have hnotnine : i≠9 := by
    intro hi9
    subst i
    exact nine_third_zero_fourth_one_impossible h g f ir hr gr fr
      hir hhr hgr hfr hIrev hIH hHG hGF hFrev
  have hi10 : 10≤i := by omega
  have hi18 : i≤18 := by omega
  have hhcases := (fifteenEighthAccepted% eighth_zero_zero_bounds)
    h g hr gr hhr hHG hHrev hGrev
  have hd1 := (fifteenEighthAccepted% high_column_digit) i 1 hi10 hi18 (by decide)
  have hdr := (fifteenEighthAccepted% high_column_digit) i ir hi10 hi18 hir
  rw [hd1,hdr] at hIH
  rcases hhcases with hh4 | hh9 <;> omega

private theorem high_source_small_double (g f gr fr : Nat)
    (hg18 : g≤18) (hgr : gr<2)
    (hGrev : carry g gr=1) (hFrev : carry f fr=0)
    (hGF : f=lowDigit g 0+lowDigit g gr) :
    9≤g ∧ g≤14 := by
  have hg9 := (fifteenEighthAccepted% reverse_one_lower) g gr hgr hGrev
  have hf9 := (fifteenEighthAccepted% reverse_zero_upper) f fr hFrev
  by_cases hgNine : g=9
  · exact ⟨hg9,by omega⟩
  · have hg10 : 10≤g := by omega
    have hd0 := (fifteenEighthAccepted% high_column_digit) g 0 hg10 hg18 (by decide)
    have hdr := (fifteenEighthAccepted% high_column_digit) g gr hg10 hg18 hgr
    rw [hd0,hdr] at hGF
    exact ⟨hg9,by omega⟩

private theorem fifteen_e_four_eighth
    (i h g f ir hr gr fr : Nat)
    (hilo : 9≤i) (hihi : i≤14) (hg18 : g≤18)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hIrev : carry i ir=1) (hHrev : carry h hr=0)
    (hGrev : carry g gr=1) (hFrev : carry f fr=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr) :
    i=11 ∨ i=12 ∨ i=14 := by
  have hgbounds := high_source_small_double g f gr fr hg18 hgr hGrev hFrev hGF
  have hh9 := (fifteenEighthAccepted% reverse_zero_upper) h hr hHrev
  have hnotnine : i≠9 := by
    intro hi9
    subst i
    have hg := (nine_first_two_fields h g ir hr hir hhr hIrev hIH hHG).2
    omega
  have hi10 : 10≤i := by omega
  have hi18 : i≤18 := by omega
  have hd1 := (fifteenEighthAccepted% high_column_digit) i 1 hi10 hi18 (by decide)
  have hdr := (fifteenEighthAccepted% high_column_digit) i ir hi10 hi18 hir
  rw [hd1,hdr] at hIH
  by_cases hhNine : h=9
  · omega
  · have hh8 : h≤8 := by omega
    have hdh1 := (fifteenEighthAccepted% small_column_digit) h 1 (by omega)
    have hdhr := (fifteenEighthAccepted% small_column_digit) h hr (by omega)
    rw [hdh1,hdhr] at hHG
    omega

theorem fifteen_remaining_eighth_cases
    (e i h g f x y ir hr gr fr : Nat)
    (hilo : 9≤i) (hihi : i≤14) (hg18 : g≤18)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIrev : carry i ir=1) (hHrev : carry h hr=0)
    (hGrev : carry g gr=x) (hFrev : carry f fr=y)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hc : (e=3 ∧ x=0 ∧ y=1) ∨ (e=4 ∧ x=1 ∧ y=0)) :
    (e=3 ∧ (i=10 ∨ i=11 ∨ i=14)) ∨
    (e=4 ∧ (i=11 ∨ i=12 ∨ i=14)) := by
  rcases hc with ⟨he3,hx0,hy1⟩ | ⟨he4,hx1,hy0⟩
  · exact Or.inl ⟨he3,fifteen_e_three_eighth i h g f ir hr gr fr
      hilo hihi hir hhr hgr hfr hIrev hHrev
      (hGrev.trans hx0) (hFrev.trans hy1) hIH hHG hGF⟩
  · exact Or.inr ⟨he4,fifteen_e_four_eighth i h g f ir hr gr fr
      hilo hihi hg18 hir hhr hgr hIrev hHrev
      (hGrev.trans hx1) (hFrev.trans hy0) hIH hHG hGF⟩


private theorem remaining_e_to_a
    (e a er : Nat) (he4 : e≤4) (her : er<2)
    (hEA : a=lowDigit e 1+lowDigit 16 (carry e er)) :
    a=e+7 := by
  have hr : carry e er=0 := by
    change (e+er)/10=0
    omega
  have hd := (fifteenEighthAccepted% small_column_digit) e 1 (by omega)
  rw [hr,hd] at hEA
  have ha : a=(e+1)+6 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA
  omega

private theorem remaining_a_to_p
    (e a p ar : Nat) (he3 : 3≤e) (he4 : e≤4) (har : ar<2)
    (ha : a=e+7)
    (hAP : p=lowDigit a 0+lowDigit 6 (carry a ar)) :
    p=e+4 := by
  have ha10 : 10≤a := by omega
  have ha18 : a≤18 := by omega
  have hr : carry a ar=1 := by
    change (a+ar)/10=1
    omega
  have hd := (fifteenEighthAccepted% high_column_digit) a 0 ha10 ha18 (by decide)
  rw [hr,hd] at hAP
  have hp : p=(a+0-10)+7 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hAP
  omega

private theorem remaining_p_to_c
    (e p c pr : Nat) (he4 : e≤4) (hpr : pr<2)
    (hp : p=e+4)
    (hPC : c=lowDigit p 1+lowDigit 11 (carry p pr)) :
    c=e+6 := by
  have hr : carry p pr=0 := by
    change (p+pr)/10=0
    omega
  have hd := (fifteenEighthAccepted% small_column_digit) p 1 (by omega)
  rw [hr,hd] at hPC
  have hc : c=(p+1)+1 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC
  omega

theorem fifteen_remaining_sixth_terminal_fields
    (e a p c er ar pr : Nat) (he : e=3 ∨ e=4)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hEA : a=lowDigit e 1+lowDigit 16 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 6 (carry a ar))
    (hPC : c=lowDigit p 1+lowDigit 11 (carry p pr)) :
    a=e+7 ∧ p=e+4 ∧ c=e+6 := by
  have hbounds : 3≤e ∧ e≤4 := by
    rcases he with rfl | rfl <;> exact ⟨by decide,by decide⟩
  have ha := remaining_e_to_a e a er hbounds.2 her hEA
  have hp := remaining_a_to_p e a p ar hbounds.1 hbounds.2 har ha hAP
  have hc := remaining_p_to_c e p c pr hbounds.2 hpr hp hPC
  exact ⟨ha,hp,hc⟩

private theorem nine_zero_reverse (r : Nat) (hr : r<2)
    (hcarry : carry 9 r=0) : r=0 := by
  have hr01 : r=0 ∨ r=1 := by omega
  rcases hr01 with rfl | rfl
  · rfl
  · change 1=0 at hcarry
    cases hcarry

private theorem fourteen_low_first_fields
    (h g f ir hr gr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hHrev : carry h hr=0) (hGrev : carry g gr=0)
    (hIH : h=lowDigit 14 1+lowDigit 14 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr) :
    h=9 ∧ g=9 ∧ f=18 := by
  have hh9 := (fifteenEighthAccepted% reverse_zero_upper) h hr hHrev
  have hd := (fifteenEighthAccepted% high_column_digit) 14 ir (by decide) (by decide) hir
  rw [hd] at hIH
  have hhraw : h=5+(14+ir-10) := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
  have hh : h=9 := by omega
  rw [hh] at hHrev
  have hhr0 := nine_zero_reverse hr hhr hHrev
  have hg : g=9 := by
    simpa only [hh,hhr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG
  rw [hg] at hGrev
  have hgr0 := nine_zero_reverse gr hgr hGrev
  have hf : f=18 := by
    simpa only [hg,hgr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
  exact ⟨hh,hg,hf⟩

private theorem eighteen_one_emission
    (e fr : Nat) (hfr : fr<2)
    (hFE : e=lowDigit 18 1+lowDigit 18 fr) : e=17+fr := by
  have hd := (fifteenEighthAccepted% high_column_digit) 18 fr (by decide) (by decide) hfr
  rw [hd] at hFE
  have he : e=9+(18+fr-10) := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE
  omega

private theorem three_delayed_high_source
    (e a fr er : Nat) (hfr : fr<2) (her : er<2)
    (he : e=17+fr)
    (hEA : a=lowDigit e 0+lowDigit 3 (carry e er)) : a=11+fr := by
  have he10 : 10≤e := by omega
  have he18 : e≤18 := by omega
  have hr : carry e er=1 := by
    change (e+er)/10=1
    omega
  have hd := (fifteenEighthAccepted% high_column_digit) e 0 he10 he18 (by decide)
  rw [hr,hd] at hEA
  have ha : a=(e+0-10)+4 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA
  omega

private theorem ten_delayed_high_source
    (a p fr ar : Nat) (hfr : fr<2) (har : ar<2)
    (ha : a=11+fr)
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar)) : p=3+fr := by
  have ha10 : 10≤a := by omega
  have ha18 : a≤18 := by omega
  have hr : carry a ar=1 := by
    change (a+ar)/10=1
    omega
  have hd := (fifteenEighthAccepted% high_column_digit) a 1 ha10 ha18 (by decide)
  rw [hr,hd] at hAP
  have hp : p=(a+1-10)+1 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hAP
  omega

private theorem seven_delayed_small_source
    (p c fr pr : Nat) (hfr : fr<2) (hpr : pr<2)
    (hp : p=3+fr)
    (hPC : c=lowDigit p 0+lowDigit 7 (carry p pr)) : c=10+fr := by
  have hr : carry p pr=0 := by
    change (p+pr)/10=0
    omega
  have hd := (fifteenEighthAccepted% small_column_digit) p 0 (by omega)
  rw [hr,hd] at hPC
  have hc : c=(p+0)+7 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC
  omega

private theorem ten_plus_bit_cases
    (c fr : Nat) (hfr : fr<2) (hc : c=10+fr) : c=10 ∨ c=11 := by
  omega

theorem fifteen_e_three_fourteen_terminal_fields
    (h g f e a p c ir hr gr fr er ar pr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hHrev : carry h hr=0) (hGrev : carry g gr=0)
    (hIH : h=lowDigit 14 1+lowDigit 14 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 7 (carry p pr)) :
    h=9 ∧ g=9 ∧ f=18 ∧ e=17+fr ∧ a=11+fr ∧ p=3+fr ∧ c=10+fr ∧
      (c=10 ∨ c=11) := by
  obtain ⟨hh,hg,hf⟩ := fourteen_low_first_fields
    h g f ir hr gr hir hhr hgr hHrev hGrev hIH hHG hGF
  have he := eighteen_one_emission e fr hfr (by simpa only [hf] using hFE)
  have ha := three_delayed_high_source e a fr er hfr her he hEA
  have hp := ten_delayed_high_source a p fr ar hfr har ha hAP
  have hc := seven_delayed_small_source p c fr pr hfr hpr hp hPC
  exact ⟨hh,hg,hf,he,ha,hp,hc,ten_plus_bit_cases c fr hfr hc⟩

#print axioms fifteen_sixth_same_emission_cases
#print axioms fifteen_remaining_eighth_cases
#print axioms fifteen_remaining_sixth_terminal_fields
#print axioms fifteen_e_three_fourteen_terminal_fields

end Actual196FirstGrowingFifteenRemainingScalar
