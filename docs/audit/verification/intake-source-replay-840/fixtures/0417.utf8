import P196.Agent104P620Witness.PrefixInverse

/-!
Additional scalar implications for the SAME I15/E2 history.
All reverse ports remain independent until the supplied equations identify them.
-/
namespace Actual196FirstGrowingFifteenETwoTenthScalar

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem seven_image (x r : Nat) (hr : r<2)
    (he : x=lowDigit 7 1+lowDigit 7 r) : x=15+r := by
  unfold lowDigit at he
  omega

private theorem high_image (x y r : Nat)
    (hlo : 10≤x) (hhi : x≤18) (hr : r<2)
    (he : y=lowDigit x 0+lowDigit x r) :
    y=2*(x-10)+r := by
  unfold lowDigit at he
  omega

private theorem small_one_image (x y r : Nat)
    (hx : x≤8) (hr : r<2)
    (he : y=lowDigit x 1+lowDigit x r) :
    y=2*x+1+r := by
  unfold lowDigit at he
  omega

private theorem first_range (h ir : Nat) (hir : ir<2)
    (hh : h=15+ir) : 10≤h ∧ h≤18 := by
  omega

private theorem second_linear (h g ir hr : Nat)
    (hh : h=15+ir) (hg : g=2*(h-10)+hr) :
    g=10+2*ir+hr := by
  omega

private theorem second_range (g ir hr : Nat)
    (hir : ir<2) (hhr : hr<2) (hg : g=10+2*ir+hr) :
    10≤g ∧ g≤18 := by
  omega

private theorem third_linear (g f ir hr gr : Nat)
    (hg : g=10+2*ir+hr) (hf : f=2*(g-10)+gr) :
    f=4*ir+2*hr+gr := by
  omega

private theorem third_range (f ir hr gr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hf : f=4*ir+2*hr+gr) : f≤8 := by
  omega

private theorem selected_ports_linear (h g f e ir hr gr fr : Nat)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (helo : 14≤e)
    (hh : h=15+ir) (hg : g=10+2*ir+hr)
    (hf : f=4*ir+2*hr+gr) (he : e=2*f+1+fr) :
    ir=1 ∧ hr=1 ∧ h=16 ∧ g=13 ∧
    f=6+gr ∧ e=13+2*gr+fr ∧ 1≤2*gr+fr := by
  omega

theorem e_two_selected_ninth_ports
    (h8 g8 f8 e8 ir9 hr9 gr9 fr9 : Nat)
    (hir9 : ir9<2) (hhr9 : hr9<2) (hgr9 : gr9<2) (hfr9 : fr9<2)
    (he8lo : 14≤e8)
    (hIH : h8=lowDigit 7 1+lowDigit 7 ir9)
    (hHG : g8=lowDigit h8 0+lowDigit h8 hr9)
    (hGF : f8=lowDigit g8 0+lowDigit g8 gr9)
    (hFE : e8=lowDigit f8 1+lowDigit f8 fr9) :
    ir9=1 ∧ hr9=1 ∧ h8=16 ∧ g8=13 ∧
    f8=6+gr9 ∧ e8=13+2*gr9+fr9 ∧ 1≤2*gr9+fr9 := by
  have hh := seven_image h8 ir9 hir9 hIH
  have hhb := first_range h8 ir9 hir9 hh
  have hg0 := high_image h8 g8 hr9 hhb.1 hhb.2 hhr9 hHG
  have hg := second_linear h8 g8 ir9 hr9 hh hg0
  have hgb := second_range g8 ir9 hr9 hir9 hhr9 hg
  have hf0 := high_image g8 f8 gr9 hgb.1 hgb.2 hgr9 hGF
  have hf := third_linear g8 f8 ir9 hr9 gr9 hg hf0
  have hfb := third_range f8 ir9 hr9 gr9 hir9 hhr9 hgr9 hf
  have he := small_one_image f8 e8 fr9 hfb hfr9 hFE
  exact selected_ports_linear h8 g8 f8 e8 ir9 hr9 gr9 fr9
    hir9 hhr9 hgr9 hfr9 he8lo hh hg hf he

private theorem thirteen_digit (r : Nat) (hr : r<2) :
    lowDigit 13 r=3+r := by
  unfold lowDigit
  omega

private theorem reverse_one_lower (x r : Nat) (hr : r<2)
    (hc : carry x r=1) : 9≤x := by
  unfold carry at hc
  omega

private theorem middle_cases_linear (j i u v : Nat)
    (hj : j≤16) (hu : u<2) (hv : v<2)
    (hrev : carry j v=u) (he : i=lowDigit j 1+3+u) (hi : 9≤i) :
    i≤12 ∧
    ((u=0 ∧ 5≤j ∧ j≤8 ∧ i=j+4) ∨
     (u=1 ∧ 14≤j ∧ j≤16 ∧ j=i+5)) := by
  have huc : u=0 ∨ u=1 := by omega
  rcases huc with rfl | rfl
  · unfold carry at hrev
    unfold lowDigit at he
    omega
  · unfold carry at hrev
    unfold lowDigit at he
    omega

theorem e_two_tenth_middle_cases (j9 i9 jr9 jr10 ir10 : Nat)
    (hj9 : j9≤16) (hjr9 : jr9<2) (hjr10 : jr10<2) (hir10 : ir10<2)
    (hJr : carry j9 jr10=jr9)
    (hJI : i9=lowDigit j9 1+lowDigit 13 jr9)
    (hIr : carry i9 ir10=1) :
    9≤i9 ∧ i9≤12 ∧
    ((jr9=0 ∧ 5≤j9 ∧ j9≤8 ∧ i9=j9+4) ∨
     (jr9=1 ∧ 14≤j9 ∧ j9≤16 ∧ j9=i9+5)) := by
  have hi := reverse_one_lower i9 ir10 hir10 hIr
  have hd := thirteen_digit jr9 hjr9
  have he : i9=lowDigit j9 1+3+jr9 := by
    simpa only [hd,Nat.add_assoc] using hJI
  have hm := middle_cases_linear j9 i9 jr9 jr10 hj9 hjr9 hjr10 hJr he hi
  exact ⟨hi,hm.1,hm.2⟩

private theorem add_five_upper (q j : Nat)
    (he : j=lowDigit q 1+5) : j≤14 := by
  unfold lowDigit at he
  omega

private theorem fourteen_to_sixteen (j : Nat) (hj : j≤14) : j≤16 := by
  omega

private theorem high_ancestor_cases (r q j : Nat)
    (hrlo : 9≤r) (hrhi : r≤18)
    (hq : q=lowDigit r 0) (hj : j=lowDigit q 1+5)
    (hcases : (5≤j ∧ j≤8) ∨ (14≤j ∧ j≤16)) :
    r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=18 := by
  by_cases hr9 : r=9
  · exact Or.inl hr9
  · have hr10 : 10≤r := by omega
    have hq0 : q=r-10 := by
      unfold lowDigit at hq
      omega
    have hq8 : q≤8 := by omega
    have hj0 : j=q+6 := by
      unfold lowDigit at hj
      omega
    right
    rcases hcases with hc | hc <;> omega

private theorem middle_fourteen_upper (j i u : Nat)
    (hj : j≤14)
    (hc : (u=0 ∧ 5≤j ∧ j≤8 ∧ i=j+4) ∨
      (u=1 ∧ 14≤j ∧ j≤16 ∧ j=i+5)) : i≤12 := by
  rcases hc with hc | hc
  · omega
  · have hi9 : i≤9 := by omega
    exact Nat.le_trans hi9 (by decide : (9:Nat)≤12)

theorem e_two_tenth_high_ancestor
    (r9 q9 j9 i9 rr10 jr9 jr10 ir10 : Nat)
    (hr9 : r9≤18) (hrr10 : rr10<2)
    (hjr9 : jr9<2) (hjr10 : jr10<2) (hir10 : ir10<2)
    (hRr : carry r9 rr10=1)
    (hRQ : q9=lowDigit r9 0)
    (hQJ : j9=lowDigit q9 1+5)
    (hJr : carry j9 jr10=jr9)
    (hJI : i9=lowDigit j9 1+lowDigit 13 jr9)
    (hIr : carry i9 ir10=1) :
    (r9=9 ∨ r9=10 ∨ r9=11 ∨ r9=12 ∨ r9=18) ∧ 9≤i9 ∧ i9≤12 := by
  have hj := add_five_upper q9 j9 hQJ
  have hm := e_two_tenth_middle_cases j9 i9 jr9 jr10 ir10
    (fourteen_to_sixteen j9 hj) hjr9 hjr10 hir10 hJr hJI hIr
  have hjcases : (5≤j9 ∧ j9≤8) ∨ (14≤j9 ∧ j9≤16) := by
    rcases hm.2.2 with hc | hc
    · exact Or.inl ⟨hc.2.1,hc.2.2.1⟩
    · exact Or.inr ⟨hc.2.1,hc.2.2.1⟩
  exact ⟨high_ancestor_cases r9 q9 j9
    (reverse_one_lower r9 rr10 hrr10 hRr) hr9 hRQ hQJ hjcases,
    hm.1,middle_fourteen_upper j9 i9 jr9 hj hm.2.2⟩

private theorem nine_or_higher (i : Nat) (hi : 9≤i) : i=9 ∨ 10≤i := by
  omega

private theorem high_twelve_small (i h r : Nat)
    (hi : i≤12) (hr : r<2) (he : h=2*(i-10)+r) : h≤5 := by
  omega

private theorem nine_five_false (h : Nat) (hlo : 9≤h) (hhi : h≤5) : False := by
  omega

private theorem nine_next_port (r : Nat) (hr : r<2)
    (hc : carry 9 r=1) : r=1 := by
  unfold carry at hc
  omega

private theorem nine_input_image (h r : Nat)
    (hr : r=1) (he : h=lowDigit 9 0+lowDigit 9 r) : h=9 := by
  rw [hr] at he
  change h=9 at he
  exact he

private theorem zero_reverse_output (r o : Nat) (hr : r<2)
    (hc : carry 0 r=o) : o=0 := by
  unfold carry at hc
  omega

private theorem zero_one_image_bound (f r : Nat) (hr : r<2)
    (he : f=lowDigit 0 1+lowDigit 0 r) : f≤2 := by
  unfold lowDigit at he
  omega

private theorem small_reverse_output (f r o : Nat)
    (hf : f≤2) (hr : r<2) (hc : carry f r=o) : o=0 := by
  unfold carry at hc
  omega

private theorem positive_ports_zero_false (g f : Nat)
    (hp : 1≤2*g+f) (hg : g=0) (hf : f=0) : False := by
  omega

theorem e_two_tenth_nongrowing_impossible
    (i h g f ir hr gr fr gprev fprev : Nat)
    (hilo : 9≤i) (hihi : i≤12)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIr : carry i ir=1) (hHr : carry h hr=1)
    (hGr : carry g gr=gprev) (hFr : carry f fr=fprev)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hpositive : 1≤2*gprev+fprev) : False := by
  rcases nine_or_higher i hilo with hi9 | hi10
  · have hir1 : ir=1 := nine_next_port ir hir (by simpa only [hi9] using hIr)
    have hh9 : h=9 := nine_input_image h ir hir1 (by simpa only [hi9] using hIH)
    have hhr1 : hr=1 := nine_next_port hr hhr (by simpa only [hh9] using hHr)
    have hg0 : g=0 := by
      rw [hh9,hhr1] at hHG
      change g=0 at hHG
      exact hHG
    have hgprev0 : gprev=0 := zero_reverse_output gr gprev hgr
      (by simpa only [hg0] using hGr)
    have hfsmall : f≤2 := zero_one_image_bound f gr hgr
      (by simpa only [hg0] using hGF)
    have hfprev0 : fprev=0 := small_reverse_output f fr fprev hfsmall hfr hFr
    exact positive_ports_zero_false gprev fprev hpositive hgprev0 hfprev0
  · have hhform := high_image i h ir hi10
      (Nat.le_trans hihi (by decide : (12:Nat)≤18)) hir hIH
    have hhsmall := high_twelve_small i h ir hihi hir hhform
    have hhlarge := reverse_one_lower h hr hhr hHr
    exact nine_five_false h hhlarge hhsmall

#print axioms e_two_selected_ninth_ports
#print axioms e_two_tenth_middle_cases
#print axioms e_two_tenth_high_ancestor
#print axioms e_two_tenth_nongrowing_impossible

end Actual196FirstGrowingFifteenETwoTenthScalar
