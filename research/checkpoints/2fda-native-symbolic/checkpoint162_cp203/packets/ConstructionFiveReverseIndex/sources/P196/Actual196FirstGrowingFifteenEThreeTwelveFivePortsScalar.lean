import P196.Agent104P620Witness.PrefixInverse

/-!
The selected ninth value five cannot retain two consecutive reverse-one
choices through the supplied tenth-column maps. Arithmetic is separated
into small private implications. No actual-orbit entrance is asserted here.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar
open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem four_source_ninth
    (f gr fr : Nat) (hgr : gr<2)
    (hGF : f=lowDigit 4 1+lowDigit 4 gr)
    (hFr : carry f fr=0) :
    gr=0 ∧ f=9 ∧ fr=0 := by
  unfold lowDigit at hGF
  unfold carry at hFr
  omega

theorem five_double_reverse_ninth_values
    (h g f e gr fr : Nat) (hgr : gr<2)
    (hIH : h=lowDigit 5 0+lowDigit 5 1)
    (hHG : g=lowDigit h 1+lowDigit h 1)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hFr : carry f fr=0) :
    h=11 ∧ g=4 ∧ gr=0 ∧ f=9 ∧ fr=0 ∧ e=9 := by
  have hh : h=11 := by
    simpa only [lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
  have hg : g=4 := by
    simpa only [hh,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG
  rw [hg] at hGF
  obtain ⟨hgr0,hf9,hfr0⟩ := four_source_ninth f gr fr hgr hGF hFr
  have he : e=9 := by
    simpa only [hf9,hfr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hFE
  exact ⟨hh,hg,hgr0,hf9,hfr0,he⟩

private theorem ten_delay_reverse_one_fields
    (j i jr jn ir : Nat) (hj : j≤15) (hjn : jn<2) (hir : ir<2)
    (hJr : carry j jn=jr)
    (hJI : i=lowDigit j 1+lowDigit 10 jr)
    (hIr : carry i ir=1) :
    j=8 ∧ i=9 ∧ jr=0 ∧ ir=1 := by
  by_cases hj8 : j≤8
  · have hjr0 : jr=0 := by
      unfold carry at hJr
      omega
    have hi : i=j+1 := by
      rw [hjr0] at hJI
      unfold lowDigit at hJI
      omega
    have hfields : j=8 ∧ i=9 ∧ ir=1 := by
      unfold carry at hIr
      omega
    exact ⟨hfields.1,hfields.2.1,hjr0,hfields.2.2⟩
  · by_cases hj9 : j=9
    · have hjr : jr<2 := by
        rw [hj9] at hJr
        unfold carry at hJr
        omega
      rw [hj9] at hJI
      unfold lowDigit at hJI
      unfold carry at hIr
      omega
    · have hj10 : 10≤j := by omega
      have hjr1 : jr=1 := by
        unfold carry at hJr
        omega
      rw [hjr1] at hJI
      unfold lowDigit at hJI
      unfold carry at hIr
      omega

private theorem nine_reverse_one
    (r : Nat) (hr : r<2) (h : carry 9 r=1) : r=1 := by
  unfold carry at h
  omega

private theorem zero_nongrowing_upper
    (f r : Nat) (hr : r<2)
    (h : f=lowDigit 0 0+lowDigit 0 r) : f≤1 := by
  unfold lowDigit at h
  omega

private theorem tiny_nongrowing_bounds
    (f e r : Nat) (hf : f≤1) (hr : r<2)
    (h : e=lowDigit f 1+lowDigit f r) : 1≤e ∧ e≤4 := by
  unfold lowDigit at h
  omega

private theorem small_e_tenth_impossible
    (e a p ar an pn : Nat) (he1 : 1≤e) (he4 : e≤4)
    (han : an<2) (hpn : pn<2)
    (hEA : a=lowDigit e 0+lowDigit 9 0)
    (hAr : carry a an=ar)
    (hAP : p=lowDigit a 1+lowDigit 10 ar)
    (hPr : carry p pn=1) : False := by
  have ha : a=e+9 := by
    unfold lowDigit at hEA
    omega
  have har1 : ar=1 := by
    unfold carry at hAr
    omega
  have hp : p=e+1 := by
    rw [har1] at hAP
    unfold lowDigit at hAP
    omega
  unfold carry at hPr
  omega

theorem five_double_reverse_tenth_impossible
    (j i h g f e a p jr jn ir hr gr fr ar an pn : Nat)
    (hj : j≤15)
    (hjn : jn<2) (hir : ir<2) (hhr : hr<2)
    (hgr : gr<2) (hfr : fr<2) (han : an<2) (hpn : pn<2)
    (hJr : carry j jn=jr)
    (hJI : i=lowDigit j 1+lowDigit 10 jr)
    (hIr : carry i ir=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHr : carry h hr=1)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hEA : a=lowDigit e 0+lowDigit 9 0)
    (hAr : carry a an=ar)
    (hAP : p=lowDigit a 1+lowDigit 10 ar)
    (hPr : carry p pn=1) : False := by
  obtain ⟨_hj8,hi9,_hjr0,hir1⟩ :=
    ten_delay_reverse_one_fields j i jr jn ir hj hjn hir hJr hJI hIr
  have hh9 : h=9 := by
    simpa only [hi9,hir1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hIH
  rw [hh9] at hHr
  have hhr1 := nine_reverse_one hr hhr hHr
  have hg0 : g=0 := by
    simpa only [hh9,hhr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hHG
  rw [hg0] at hGF
  have hf1 := zero_nongrowing_upper f gr hgr hGF
  obtain ⟨he1,he4⟩ := tiny_nongrowing_bounds f e fr hf1 hfr hFE
  exact small_e_tenth_impossible e a p ar an pn he1 he4 han hpn hEA hAr hAP hPr

#print axioms five_double_reverse_ninth_values
#print axioms five_double_reverse_tenth_impossible

end Actual196FirstGrowingFifteenEThreeTwelveFivePortsScalar
