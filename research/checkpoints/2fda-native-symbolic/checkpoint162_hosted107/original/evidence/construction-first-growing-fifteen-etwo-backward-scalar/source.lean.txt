import P196.Agent104P620Witness.PrefixInverse

/-!
SOURCE_ONLY_NATIVE_PENDING.
The sixth-column profile and two consecutive supplied nongrowing columns
of the I15 history are coupled.
The inputs retain all four source rows and both reverse-port layers.
The result is scalar only; its E7 and E8 premises require the separate
same-map growing-tail attachment before any actual-history use.
-/
namespace Actual196FirstGrowingFifteenETwoBackwardScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem zero_reverse_fields (x r : Nat)
    (h : carry x r=0) :
    x≤9 ∧ lowDigit x 0=x ∧ lowDigit x r=x+r := by
  unfold carry at h
  unfold lowDigit
  omega

private theorem low_one_small (x : Nat) (hx : x≤8) :
    lowDigit x 1=x+1 := by
  unfold lowDigit
  omega

private theorem low_high (x r : Nat)
    (hlo : 10≤x) (hhi : x≤18) (hr : r<2) :
    lowDigit x r=x+r-10 := by
  unfold lowDigit
  omega

private theorem zero_zero_preimage (x y r : Nat)
    (hr : r<2) (hrev : carry x r=0)
    (hemit : y=lowDigit x 0+lowDigit x r) :
    x≤9 ∧ y=2*x+r := by
  have _hr_preserved := hr
  obtain ⟨hx,h0,hrx⟩ := zero_reverse_fields x r hrev
  rw [h0,hrx] at hemit
  exact ⟨hx,by omega⟩

private theorem zero_one_preimage (x y r : Nat)
    (hr : r<2) (hrev : carry x r=0)
    (hemit : y=lowDigit x 1+lowDigit x r) :
    (x=9 ∧ r=0 ∧ y=9) ∨ (x≤8 ∧ y=2*x+1+r) := by
  have _hr_preserved := hr
  obtain ⟨hx,_h0,hrx⟩ := zero_reverse_fields x r hrev
  by_cases hnine : x=9
  · have hr0 : r=0 := by
      rw [hnine] at hrev
      unfold carry at hrev
      omega
    left
    refine ⟨hnine,hr0,?_⟩
    simpa only [hnine,hr0,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hemit
  · have hsmall : x≤8 := by omega
    rw [low_one_small x hsmall,hrx] at hemit
    right
    exact ⟨hsmall,by omega⟩

private theorem one_zero_preimage (x y r : Nat)
    (hx : x≤18) (hr : r<2) (hrev : carry x r=1)
    (hemit : y=lowDigit x 0+lowDigit x r) :
    (x=9 ∧ r=1 ∧ y=9) ∨ (10≤x ∧ y=2*(x-10)+r) := by
  have hlo : 9≤x := by
    unfold carry at hrev
    omega
  by_cases hnine : x=9
  · have hr1 : r=1 := by
      rw [hnine] at hrev
      unfold carry at hrev
      omega
    left
    refine ⟨hnine,hr1,?_⟩
    simpa only [hnine,hr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hemit
  · have hhigh : 10≤x := by omega
    rw [low_high x 0 hhigh hx (by decide),low_high x r hhigh hx hr] at hemit
    right
    exact ⟨hhigh,by omega⟩

private theorem one_one_preimage (x y r : Nat)
    (hx : x≤18) (hr : r<2) (hrev : carry x r=1)
    (hemit : y=lowDigit x 1+lowDigit x r) :
    (x=9 ∧ r=1 ∧ y=0) ∨ (10≤x ∧ y=2*(x-10)+1+r) := by
  have hlo : 9≤x := by
    unfold carry at hrev
    omega
  by_cases hnine : x=9
  · have hr1 : r=1 := by
      rw [hnine] at hrev
      unfold carry at hrev
      omega
    left
    refine ⟨hnine,hr1,?_⟩
    simpa only [hnine,hr1,lowDigit,Nat.reduceAdd,Nat.reduceMod] using hemit
  · have hhigh : 10≤x := by omega
    rw [low_high x 1 hhigh hx (by decide),low_high x r hhigh hx hr] at hemit
    right
    exact ⟨hhigh,by omega⟩

private theorem seventh_linear
    (i h g f ir hr gr fr : Nat)
    (hi : i≤14) (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hI : (i=9 ∧ ir=1 ∧ h=0) ∨ (10≤i ∧ h=2*(i-10)+1+ir))
    (hH : (h=9 ∧ hr=0 ∧ g=9) ∨ (h≤8 ∧ g=2*h+1+hr))
    (hG : g≤9 ∧ f=2*g+gr)
    (hF : (f=9 ∧ fr=0 ∧ (9 : Nat)=9) ∨ (f≤8 ∧ 9=2*f+1+fr)) :
    (i=9 ∧ h=0 ∧ g=2 ∧ f=4 ∧ ir=1 ∧ hr=1 ∧ gr=0 ∧ fr=0) ∨
    (i=10 ∧ h=1 ∧ g=4 ∧ f=9 ∧ ir=0 ∧ hr=1 ∧ gr=1 ∧ fr=0) := by
  have _hi_preserved := hi
  have _hir_preserved := hir
  omega

private theorem seventh_fields
    (i h g f ir hr gr fr : Nat)
    (hi : i≤14) (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIr : carry i ir=1) (hHr : carry h hr=0)
    (hGr : carry g gr=0) (hFr : carry f fr=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : 9=lowDigit f 1+lowDigit f fr) :
    (i=9 ∧ h=0 ∧ g=2 ∧ f=4 ∧ ir=1 ∧ hr=1 ∧ gr=0 ∧ fr=0) ∨
    (i=10 ∧ h=1 ∧ g=4 ∧ f=9 ∧ ir=0 ∧ hr=1 ∧ gr=1 ∧ fr=0) := by
  exact seventh_linear i h g f ir hr gr fr hi hir hhr hgr hfr
    (one_one_preimage i h ir (Nat.le_trans hi (by decide)) hir hIr hIH)
    (zero_one_preimage h g hr hhr hHr hHG)
    (zero_zero_preimage g f gr hgr hGr hGF)
    (zero_one_preimage f 9 fr hfr hFr hFE)

private theorem ninth_zero_linear
    (i h g f e ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (helo : 14≤e) (hehi : e≤16)
    (hI : (i=9 ∧ ir=1 ∧ h=0) ∨ (10≤i ∧ h=2*(i-10)+1+ir))
    (hH : (h=9 ∧ hr=1 ∧ g=9) ∨ (10≤h ∧ g=2*(h-10)+hr))
    (hG : g≤9 ∧ f=2*g+gr)
    (hF : f≤9 ∧ e=2*f+fr) : i=15 := by
  omega

private theorem ninth_one_linear
    (i h g f e ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (helo : 14≤e) (hehi : e≤16)
    (hI : (i=9 ∧ ir=0 ∧ h=9) ∨ (i≤8 ∧ h=2*i+1+ir))
    (hH : (h=9 ∧ hr=1 ∧ g=9) ∨ (10≤h ∧ g=2*(h-10)+hr))
    (hG : (g=9 ∧ gr=1 ∧ f=9) ∨ (10≤g ∧ f=2*(g-10)+gr))
    (hF : (f=9 ∧ fr=0 ∧ e=9) ∨ (f≤8 ∧ e=2*f+1+fr)) : i=7 := by
  omega

private theorem ninth_zero_fields
    (i h g f e ir hr gr fr : Nat)
    (hi : i≤18) (hh : h≤18)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (helo : 14≤e) (hehi : e≤16)
    (hIr : carry i ir=1) (hHr : carry h hr=1)
    (hGr : carry g gr=0) (hFr : carry f fr=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 0+lowDigit f fr) : i=15 := by
  exact ninth_zero_linear i h g f e ir hr gr fr hir hhr hgr hfr helo hehi
    (one_one_preimage i h ir hi hir hIr hIH)
    (one_zero_preimage h g hr hh hhr hHr hHG)
    (zero_zero_preimage g f gr hgr hGr hGF)
    (zero_zero_preimage f e fr hfr hFr hFE)

private theorem ninth_one_fields
    (i h g f e ir hr gr fr : Nat)
    (hh : h≤18) (hg : g≤18)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (helo : 14≤e) (hehi : e≤16)
    (hIr : carry i ir=0) (hHr : carry h hr=1)
    (hGr : carry g gr=1) (hFr : carry f fr=0)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGF : f=lowDigit g 0+lowDigit g gr)
    (hFE : e=lowDigit f 1+lowDigit f fr) : i=7 := by
  exact ninth_one_linear i h g f e ir hr gr fr hir hhr hgr hfr helo hehi
    (zero_one_preimage i h ir hir hIr hIH)
    (one_zero_preimage h g hr hh hhr hHr hHG)
    (one_zero_preimage g f gr hg hgr hGr hGF)
    (zero_one_preimage f e fr hfr hFr hFE)

private theorem fifteen_emission (h r : Nat) (hr : r<2)
    (hemit : h=lowDigit 15 1+lowDigit 15 r) : h=11+r := by
  rw [low_high 15 1 (by decide) (by decide) (by decide),
    low_high 15 r (by decide) (by decide) hr] at hemit
  omega

private theorem fifteen_sixth_linear
    (h g f ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hI : h=11+ir)
    (hH : (h=9 ∧ hr=1 ∧ g=0) ∨ (10≤h ∧ g=2*(h-10)+1+hr))
    (hG : (g=9 ∧ gr=0 ∧ f=9) ∨ (g≤8 ∧ f=2*g+1+gr))
    (hF : (f=9 ∧ fr=1 ∧ (2 : Nat)=9) ∨ (10≤f ∧ 2=2*(f-10)+fr)) :
    h=12 ∧ g=5 ∧ f=11 ∧ ir=1 ∧ hr=0 ∧ gr=0 ∧ fr=0 := by
  have _hir_preserved := hir
  omega

theorem fifteen_sixth_e_two_fields
    (h g f ir hr gr fr : Nat)
    (hh : h≤18) (hf : f≤18)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hHr : carry h hr=1) (hGr : carry g gr=0) (hFr : carry f fr=1)
    (hIH : h=lowDigit 15 1+lowDigit 15 ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFE : 2=lowDigit f 0+lowDigit f fr) :
    h=12 ∧ g=5 ∧ f=11 ∧ ir=1 ∧ hr=0 ∧ gr=0 ∧ fr=0 := by
  exact fifteen_sixth_linear h g f ir hr gr fr hir hhr hgr hfr
    (fifteen_emission h ir hir hIH)
    (one_one_preimage h g hr hh hhr hHr hHG)
    (zero_one_preimage g f gr hgr hGr hGF)
    (one_zero_preimage f 2 fr hf hfr hFr hFE)

theorem e_two_backward_ninth_cases
    (i7 h7 g7 f7 i8 h8 g8 f8 e8 : Nat)
    (ir8 hr8 gr8 fr8 ir9 hr9 gr9 fr9 : Nat)
    (hi7 : i7≤14) (hi8 : i8≤18) (hh8 : h8≤18) (hg8 : g8≤18)
    (hir8 : ir8<2) (hhr8 : hr8<2) (hgr8 : gr8<2) (hfr8 : fr8<2)
    (hir9 : ir9<2) (hhr9 : hr9<2) (hgr9 : gr9<2) (hfr9 : fr9<2)
    (he8lo : 14≤e8) (he8hi : e8≤16)
    (hIr7 : carry i7 ir8=1) (hHr7 : carry h7 hr8=0)
    (hGr7 : carry g7 gr8=0) (hFr7 : carry f7 fr8=0)
    (hIH7 : h7=lowDigit i7 1+lowDigit i7 ir8)
    (hHG7 : g7=lowDigit h7 1+lowDigit h7 hr8)
    (hGF7 : f7=lowDigit g7 0+lowDigit g7 gr8)
    (hFE7 : 9=lowDigit f7 1+lowDigit f7 fr8)
    (hIr8 : carry i8 ir9=ir8) (hHr8 : carry h8 hr9=hr8)
    (hGr8 : carry g8 gr9=gr8) (hFr8 : carry f8 fr9=fr8)
    (hIH8 : h8=lowDigit i8 (carry i7 1)+lowDigit i8 ir9)
    (hHG8 : g8=lowDigit h8 (carry h7 1)+lowDigit h8 hr9)
    (hGF8 : f8=lowDigit g8 (carry g7 0)+lowDigit g8 gr9)
    (hFE8 : e8=lowDigit f8 (carry f7 1)+lowDigit f8 fr9) :
    (i7=9 ∧ i8=15) ∨ (i7=10 ∧ i8=7) := by
  rcases seventh_fields i7 h7 g7 f7 ir8 hr8 gr8 fr8
    hi7 hir8 hhr8 hgr8 hfr8 hIr7 hHr7 hGr7 hFr7 hIH7 hHG7 hGF7 hFE7 with hs | hs
  · obtain ⟨hi,hh,hg,hf,hri,hrh,hrg,hrf⟩ := hs
    left
    refine ⟨hi,?_⟩
    exact ninth_zero_fields i8 h8 g8 f8 e8 ir9 hr9 gr9 fr9
      hi8 hh8 hir9 hhr9 hgr9 hfr9 he8lo he8hi
      (by simpa only [hri] using hIr8)
      (by simpa only [hrh] using hHr8)
      (by simpa only [hrg] using hGr8)
      (by simpa only [hrf] using hFr8)
      (by simpa only [hi,carry,Nat.reduceAdd,Nat.reduceDiv] using hIH8)
      (by simpa only [hh,carry,Nat.reduceAdd,Nat.reduceDiv] using hHG8)
      (by simpa only [hg,carry,Nat.reduceAdd,Nat.reduceDiv] using hGF8)
      (by simpa only [hf,carry,Nat.reduceAdd,Nat.reduceDiv] using hFE8)
  · obtain ⟨hi,hh,hg,hf,hri,hrh,hrg,hrf⟩ := hs
    right
    refine ⟨hi,?_⟩
    exact ninth_one_fields i8 h8 g8 f8 e8 ir9 hr9 gr9 fr9
      hh8 hg8 hir9 hhr9 hgr9 hfr9 he8lo he8hi
      (by simpa only [hri] using hIr8)
      (by simpa only [hrh] using hHr8)
      (by simpa only [hrg] using hGr8)
      (by simpa only [hrf] using hFr8)
      (by simpa only [hi,carry,Nat.reduceAdd,Nat.reduceDiv] using hIH8)
      (by simpa only [hh,carry,Nat.reduceAdd,Nat.reduceDiv] using hHG8)
      (by simpa only [hg,carry,Nat.reduceAdd,Nat.reduceDiv] using hGF8)
      (by simpa only [hf,carry,Nat.reduceAdd,Nat.reduceDiv] using hFE8)

#print axioms fifteen_sixth_e_two_fields
#print axioms e_two_backward_ninth_cases

end Actual196FirstGrowingFifteenETwoBackwardScalar
