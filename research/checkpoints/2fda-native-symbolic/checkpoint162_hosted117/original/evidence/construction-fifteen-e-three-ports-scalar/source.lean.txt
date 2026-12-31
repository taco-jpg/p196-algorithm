import Lean
import P196.Actual196C2BOneJZeroFirstGrowingEighthScalar

/-!
Scalar implications for the two remaining E3 alternatives on the SAME maps.
The accepted first-eighth scalar utilities are referenced by exact private
names. Every next-column variable and every reverse port remains independent.
This layer asserts no actual-orbit entrance.
-/
namespace Actual196FirstGrowingFifteenEThreePortsScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroFirstGrowingEighthScalar
    (`Actual196C2BOneJZeroFirstGrowingEighthScalar ++ n.getId)))

private theorem small_carry (x r : Nat) (h : x+r<10) :
    carry x r=0 := by
  simp only [carry]
  omega

private theorem high_carry (x r : Nat)
    (hx : 10≤x) (hx18 : x≤18) (hr : r<2) : carry x r=1 := by
  simp only [carry]
  omega

private theorem two_small_emission (x y r : Nat)
    (hx : x+r<10)
    (he : y=lowDigit x 0+lowDigit x r) : y=2*x+r := by
  have hx0 : x+0<10 := by omega
  have h0 := (eThreeAccepted% small_column_digit) x 0 hx0
  have h1 := (eThreeAccepted% small_column_digit) x r hx
  rw [h0,h1] at he
  omega

private theorem ten_zero_front
    (h g f hr gr fr : Nat)
    (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIH : h=lowDigit 10 1+lowDigit 10 0)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFr : carry f fr=1) :
    h=1 ∧ g=4 ∧ f=9 ∧ hr=1 ∧ gr=1 ∧ fr=1 := by
  have hh : h=1 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
  have hd1 := (eThreeAccepted% small_column_digit) 1 hr (by omega)
  rw [hh,hd1] at hHG
  have hg : g=3+hr := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hHG
    omega
  have hsmall : g+gr<10 := by omega
  have hf := two_small_emission g f gr hsmall hGF
  have hfl := (eThreeAccepted% reverse_one_lower) f fr hfr hFr
  have hports : hr=1 ∧ gr=1 ∧ fr=1 ∧ f=9 := by
    simp only [carry] at hFr
    omega
  exact ⟨hh,by omega,hports.2.2.2,hports.1,hports.2.1,hports.2.2.1⟩

private theorem zero_tail
    (e a p c er ar pr : Nat)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (he : e=0)
    (hEA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 7 (carry p pr)) :
    a=3 ∧ p=4 ∧ c=11 := by
  have hec : carry e er=0 := small_carry e er (by omega)
  have ha : a=3 := by
    rw [hec] at hEA
    simpa only [he,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hEA
  have hac : carry a ar=0 := small_carry a ar (by omega)
  have hp : p=4 := by
    rw [hac] at hAP
    simpa only [ha,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hAP
  have hpc : carry p pr=0 := small_carry p pr (by omega)
  have hc : c=11 := by
    rw [hpc] at hPC
    simpa only [hp,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hPC
  exact ⟨ha,hp,hc⟩

private theorem eleven_one_front
    (h g f hr gr : Nat)
    (hhr : hr<2)
    (hIH : h=lowDigit 11 1+lowDigit 11 1)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hGr : carry g gr=0) :
    h=4 ∧ g=9 ∧ f=18 ∧ hr=0 ∧ gr=0 := by
  have hh : h=4 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
  have hd := (eThreeAccepted% small_column_digit) 4 hr (by omega)
  rw [hh,hd] at hHG
  have hg : g=9+hr := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hHG
    omega
  have hgu := (eThreeAccepted% reverse_zero_upper) g gr hGr
  have hhr0 : hr=0 := by omega
  have hg9 : g=9 := by omega
  have hgr0 : gr=0 := by
    rw [hg9] at hGr
    simp only [carry] at hGr
    omega
  have hf : f=18 := by
    simpa only [hg9,hgr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hGF
  exact ⟨hh,hg9,hf,hhr0,hgr0⟩

private theorem eighteen_tail
    (e a p c fr er ar pr : Nat)
    (hfr : fr<2) (her : er<2) (har : ar<2) (hpr : pr<2)
    (hFE : e=lowDigit 18 1+lowDigit 18 fr)
    (hEA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 7 (carry p pr)) :
    e=17+fr ∧ a=11+fr ∧ p=3+fr ∧ c=10+fr := by
  have hd18 := (eThreeAccepted% high_column_digit) 18 fr
    (by decide) (by decide) hfr
  rw [hd18] at hFE
  have he : e=17+fr := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hFE
    omega
  have helo : 10≤e := by omega
  have hehi : e≤18 := by omega
  have hec := high_carry e er helo hehi her
  have he0 := (eThreeAccepted% high_column_digit) e 0 helo hehi (by decide)
  rw [hec,he0] at hEA
  have ha : a=11+fr := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hEA
    omega
  have halo : 10≤a := by omega
  have hahi : a≤18 := by omega
  have hac := high_carry a ar halo hahi har
  have ha1 := (eThreeAccepted% high_column_digit) a 1 halo hahi (by decide)
  rw [hac,ha1] at hAP
  have hp : p=3+fr := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hAP
    omega
  have hpc := small_carry p pr (by omega)
  have hp0 := (eThreeAccepted% small_column_digit) p 0 (by omega)
  rw [hpc,hp0] at hPC
  have hc : c=10+fr := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hPC
    omega
  exact ⟨he,ha,hp,hc⟩

theorem fifteen_e_three_reverse_terminal_fields
    (i h g f e a p c ir hr gr fr er ar pr : Nat)
    (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (her : er<2) (har : ar<2) (hpr : pr<2)
    (hselected : (i=10 ∧ ir=0) ∨ (i=11 ∧ ir=1))
    (hGr : carry g gr=0) (hFr : carry f fr=1)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 7 (carry p pr)) :
    c=10 ∨ c=11 := by
  rcases hselected with ⟨hi,hri⟩ | ⟨hi,hri⟩
  · subst i
    subst ir
    obtain ⟨_hh,_hg,hf,_hhr,_hgr,hfr1⟩ :=
      ten_zero_front h g f hr gr fr hhr hgr hfr hIH hHG hGF hFr
    have he : e=0 := by
      simpa only [hf,hfr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE
    exact Or.inr (zero_tail e a p c er ar pr her har hpr he hEA hAP hPC).2.2
  · subst i
    subst ir
    obtain ⟨_hh,_hg,hf,_hhr,_hgr⟩ :=
      eleven_one_front h g f hr gr hhr hIH hHG hGF hGr
    rw [hf] at hFE
    have ht := eighteen_tail e a p c fr er ar pr hfr her har hpr hFE hEA hAP hPC
    have hc := ht.2.2.2
    omega

private theorem selected_middle_fields (i j g : Nat)
    (hi : i=10 ∨ i=11) (hjl : 5≤j)
    (hc : (4≤j ∧ j≤7 ∧ g=0 ∧ i=j+7) ∨
      (11≤j ∧ j≤15 ∧ g=1 ∧ i=j-2)) :
    j=i+2 ∧ g=1 := by
  rcases hc with hc | hc
  · omega
  · exact ⟨by omega,hc.2.2.1⟩

private theorem selected_source_fields (i j q f r : Nat)
    (hi : i=10 ∨ i=11) (hj : j=i+2)
    (hf : f<2) (hr : r<2) (hq : q≤15)
    (hem : j=lowDigit q 0+lowDigit 5 f)
    (hrev : carry q r=f) :
    f=0 ∧ q=i-3 ∧ carry q 0=0 ∧ carry j 0=1 := by
  have hd5 := (eThreeAccepted% small_column_digit) 5 f (by omega)
  have hqlo : q<10 := by
    by_cases hsmall : q<10
    · exact hsmall
    · have hlarge : 10≤q := by omega
      have hq18 : q≤18 := by omega
      have hdq := (eThreeAccepted% high_column_digit) q 0 hlarge hq18 (by decide)
      rw [hdq,hd5] at hem
      omega
  have hdq := (eThreeAccepted% small_column_digit) q 0 (by omega)
  rw [hdq,hd5] at hem
  have hq8 : q≤8 := by omega
  have hzero := small_carry q r (by omega)
  have hf0 : f=0 := hrev.symm.trans hzero
  have hshape : q=i-3 := by omega
  have hqcarry := small_carry q 0 (by omega)
  have hjcarry := high_carry j 0 (by omega) (by omega) (by decide)
  exact ⟨hf0,hshape,hqcarry,hjcarry⟩

theorem fifteen_e_three_two_growing_ports
    (i j q f g r : Nat)
    (hi : i=10 ∨ i=11) (hf : f<2) (hr : r<2) (hq : q≤15)
    (hem : j=lowDigit q 0+lowDigit 5 f)
    (hrev : carry q r=f)
    (hc : (4≤j ∧ j≤7 ∧ g=0 ∧ i=j+7) ∨
      (11≤j ∧ j≤15 ∧ g=1 ∧ i=j-2)) :
    f=0 ∧ g=1 ∧ q=i-3 ∧ j=i+2 ∧ carry q 0=0 ∧ carry j 0=1 := by
  have hd5 := (eThreeAccepted% small_column_digit) 5 f (by omega)
  have hjl : 5≤j := by
    rw [hd5] at hem
    omega
  obtain ⟨hj,hg⟩ := selected_middle_fields i j g hi hjl hc
  obtain ⟨hf0,hqshape,hqcarry,hjcarry⟩ :=
    selected_source_fields i j q f r hi hj hf hr hq hem hrev
  exact ⟨hf0,hg,hqshape,hj,hqcarry,hjcarry⟩

private theorem twelve_delay_upper (j i h : Nat)
    (hh : h<2) (he : i=lowDigit j 1+lowDigit 12 h) : i≤12 := by
  have hd := (eThreeAccepted% high_column_digit) 12 h
    (by decide) (by decide) hh
  have hmod : lowDigit j 1<10 := Nat.mod_lt _ (by decide)
  rw [hd] at he
  omega

private theorem small_nongrowing_after_one (i h r : Nat)
    (hr : r<2) (hi : i≤12)
    (hrev : carry i r=1)
    (he : h=lowDigit i 1+lowDigit i r) : h≤6 := by
  have hil := (eThreeAccepted% reverse_one_lower) i r hr hrev
  by_cases hi9 : i=9
  · have hr1 : r=1 := by
      rw [hi9] at hrev
      simp only [carry] at hrev
      omega
    have hh0 : h=0 := by
      simpa only [hi9,hr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
    omega
  · have hi10 : 10≤i := by omega
    have hi18 : i≤18 := by omega
    have hd1 := (eThreeAccepted% high_column_digit) i 1 hi10 hi18 (by decide)
    have hdr := (eThreeAccepted% high_column_digit) i r hi10 hi18 hr
    rw [hd1,hdr] at he
    omega

theorem fifteen_e_three_ten_following_fields
    (j i h jr ir hr oldhr : Nat)
    (hjr : jr<2) (hir : ir<2) (hhr : hr<2)
    (hJI : i=lowDigit j 1+lowDigit 12 jr)
    (hIr : carry i ir=1)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHr : carry h hr=oldhr) :
    i≤12 ∧ h≤6 ∧ oldhr=0 := by
  have hi := twelve_delay_upper j i jr hjr hJI
  have hh := small_nongrowing_after_one i h ir hir hi hIr hIH
  have hz := small_carry h hr (by omega)
  exact ⟨hi,hh,hHr.symm.trans hz⟩

private theorem ten_one_front (h g f gr : Nat)
    (hgr : gr<2)
    (hIH : h=lowDigit 10 1+lowDigit 10 1)
    (hHG : g=lowDigit h 1+lowDigit h 0)
    (hGF : f=lowDigit g 0+lowDigit g gr) :
    h=2 ∧ g=5 ∧ f=10+gr := by
  have hh : h=2 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
  have hg : g=5 := by
    simpa only [hh,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG
  have hd := (eThreeAccepted% small_column_digit) 5 gr (by omega)
  rw [hg,hd] at hGF
  have hf : f=10+gr := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hGF
    omega
  exact ⟨hh,hg,hf⟩

private theorem ten_low_tail
    (f e a p c gr fr er ar pr : Nat)
    (hgr : gr<2) (hfr : fr<2) (her : er<2) (har : ar<2) (hpr : pr<2)
    (hf : f=10+gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 7 (carry p pr)) :
    e=1+2*gr+fr ∧ a=4+2*gr+fr ∧
      p=5+2*gr+fr ∧ c=12+2*gr+fr := by
  have hflo : 10≤f := by omega
  have hfhi : f≤18 := by omega
  have hf1 := (eThreeAccepted% high_column_digit) f 1 hflo hfhi (by decide)
  have hff := (eThreeAccepted% high_column_digit) f fr hflo hfhi hfr
  rw [hf1,hff] at hFE
  have he : e=1+2*gr+fr := by omega
  have hec := small_carry e er (by omega)
  have he0 := (eThreeAccepted% small_column_digit) e 0 (by omega)
  rw [hec,he0] at hEA
  have ha : a=4+2*gr+fr := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hEA
    omega
  have hac := small_carry a ar (by omega)
  have ha1 := (eThreeAccepted% small_column_digit) a 1 (by omega)
  rw [hac,ha1] at hAP
  have hp : p=5+2*gr+fr := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hAP
    omega
  have hpc := small_carry p pr (by omega)
  have hp0 := (eThreeAccepted% small_column_digit) p 0 (by omega)
  rw [hpc,hp0] at hPC
  have hc : c=12+2*gr+fr := by
    simp only [lowDigit,Nat.reduceAdd,Nat.reduceMod] at hPC
    omega
  exact ⟨he,ha,hp,hc⟩

theorem fifteen_e_three_ten_tail_fields
    (h g f e a p c gr fr er ar pr : Nat)
    (hgr : gr<2) (hfr : fr<2) (her : er<2) (har : ar<2) (hpr : pr<2)
    (hIH : h=lowDigit 10 1+lowDigit 10 1)
    (hHG : g=lowDigit h 1+lowDigit h 0)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 3 (carry e er))
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 7 (carry p pr)) :
    h=2 ∧ g=5 ∧ f=10+gr ∧ e=1+2*gr+fr ∧
      a=4+2*gr+fr ∧ p=5+2*gr+fr ∧ c=12+2*gr+fr := by
  obtain ⟨hh,hg,hf⟩ := ten_one_front h g f gr hgr hIH hHG hGF
  obtain ⟨he,ha,hp,hc⟩ :=
    ten_low_tail f e a p c gr fr er ar pr hgr hfr her har hpr hf hFE hEA hAP hPC
  exact ⟨hh,hg,hf,he,ha,hp,hc⟩

#print axioms fifteen_e_three_reverse_terminal_fields
#print axioms fifteen_e_three_two_growing_ports
#print axioms fifteen_e_three_ten_following_fields
#print axioms fifteen_e_three_ten_tail_fields

end Actual196FirstGrowingFifteenEThreePortsScalar
