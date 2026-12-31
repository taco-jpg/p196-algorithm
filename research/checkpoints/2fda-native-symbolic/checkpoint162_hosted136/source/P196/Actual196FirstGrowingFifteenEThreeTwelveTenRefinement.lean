import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth

/-!
Retain the complete SAME actual history in the selected I12=10 arm.
Two consecutive columns of its four nongrowing maps and the incoming growing
maps force I13=1 or2, with the corresponding F12/E12 values.
Both alternatives remain; this is not a global contradiction.
-/
namespace Actual196FirstGrowingFifteenEThreeTwelveTenRefinement
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


private theorem ten_carry_zero_lt
    (x r : Nat) (h : SevenColumn.carry x r=0) : x+r<10 := by
  unfold SevenColumn.carry at h
  omega

private theorem ten_no_wrap_emission
    (x y l r : Nat) (hl : x+l<10) (hr : x+r<10)
    (hy : y=SevenColumn.lowDigit x l+SevenColumn.lowDigit x r) :
    y=2*x+l+r := by
  simp only [SevenColumn.lowDigit,Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt hr] at hy
  omega

private theorem ten_zero_pair_following
    (i hn gn Bi Bh Bg : Nat) (ilo : 1≤i)
    (ri : SevenColumn.carry i Bi=0)
    (rh : SevenColumn.carry hn Bh=0)
    (rg : SevenColumn.carry gn Bg=0)
    (ih : hn=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i Bi)
    (hg : gn=SevenColumn.lowDigit hn 0+SevenColumn.lowDigit hn Bh) :
    i=1 ∧ 3≤hn ∧ 6≤gn := by
  have hiLt := ten_carry_zero_lt i Bi ri
  have hhLt := ten_carry_zero_lt hn Bh rh
  have hgLt := ten_carry_zero_lt gn Bg rg
  have hgLinear := ten_no_wrap_emission hn gn 0 Bh (by omega) hhLt hg
  have hhn4 : hn≤4 := by omega
  have hi8 : i≤8 := by
    by_cases hsmall : i≤8
    · exact hsmall
    · have hi9 : i=9 := by omega
      have hBi0 : Bi=0 := by omega
      have hhn9 : hn=9 := by
        simpa only [hi9,hBi0,SevenColumn.lowDigit,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod] using ih
      omega
  have hiLinear := ten_no_wrap_emission i hn 1 Bi (by omega) hiLt ih
  exact ⟨by omega,by omega,by omega⟩

private theorem ten_one_middle_following
    (i hn gn fn en Bi Bh Bg Bf Be : Nat)
    (ilo : 1≤i) (hBi : Bi<2) (hBh : Bh<2) (hBg : Bg<2)
    (ri : SevenColumn.carry i Bi=0)
    (rh : SevenColumn.carry hn Bh=0)
    (rg : SevenColumn.carry gn Bg=1)
    (rf : SevenColumn.carry fn Bf=0)
    (re : SevenColumn.carry en Be=0)
    (ih : hn=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i Bi)
    (hg : gn=SevenColumn.lowDigit hn 0+SevenColumn.lowDigit hn Bh)
    (gf : fn=SevenColumn.lowDigit gn 0+SevenColumn.lowDigit gn Bg)
    (fe : en=SevenColumn.lowDigit fn 0+SevenColumn.lowDigit fn Bf) :
    i=2 := by
  have hiLt := ten_carry_zero_lt i Bi ri
  have hhLt := ten_carry_zero_lt hn Bh rh
  have hfLt := ten_carry_zero_lt fn Bf rf
  have heLt := ten_carry_zero_lt en Be re
  have hgLinear := ten_no_wrap_emission hn gn 0 Bh (by omega) hhLt hg
  have heLinear := ten_no_wrap_emission fn en 0 Bf (by omega) hfLt fe
  have hgRange : 10≤gn+Bg ∧ gn+Bg<20 := by
    unfold SevenColumn.carry at rg
    omega
  have hgne : gn≠9 := by
    intro hg9
    have hBg1 : Bg=1 := by omega
    have hfn9 : fn=9 := by
      simpa only [hg9,hBg1,SevenColumn.lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using gf
    omega
  have hg10 : 10≤gn := by omega
  have hgRem : gn%10+10=gn := by omega
  have hgbRem : (gn+Bg)%10+10=gn+Bg := by omega
  have hfLinear : fn+20=2*gn+Bg := by
    simp only [SevenColumn.lowDigit,Nat.add_zero] at gf
    omega
  have hhnBounds : 5≤hn ∧ hn≤6 := by omega
  have hi8 : i≤8 := by
    by_cases hsmall : i≤8
    · exact hsmall
    · have hi9 : i=9 := by omega
      have hBi0 : Bi=0 := by omega
      have hhn9 : hn=9 := by
        simpa only [hi9,hBi0,SevenColumn.lowDigit,Nat.add_zero,
          Nat.reduceAdd,Nat.reduceMod] using ih
      omega
  have hiLinear := ten_no_wrap_emission i hn 1 Bi (by omega) hiLt ih
  omega

private theorem ten_one_reverse_following_impossible
    (i hn Bi Bh : Nat) (ihi : i≤11) (hBi : Bi<2) (hBh : Bh<2)
    (ri : SevenColumn.carry i Bi=1)
    (rh : SevenColumn.carry hn Bh=1)
    (ih : hn=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i Bi) :
    False := by
  have hi9 : 9≤i := by
    unfold SevenColumn.carry at ri
    omega
  have hiCases : i=9 ∨ i=10 ∨ i=11 := by omega
  have hBiCases : Bi=0 ∨ Bi=1 := by omega
  rcases hiCases with rfl | rfl | rfl <;>
    rcases hBiCases with rfl | rfl <;>
    simp only [SevenColumn.lowDigit,SevenColumn.carry,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at ri rh ih <;>
    omega

private theorem incoming_twelve_ten
    (q j u z w : Nat) (hq : q≤18) (hj : j≤18)
    (hu : u<2) (hz : z<2) (hw : w<2)
    (hqj : j=SevenColumn.lowDigit q u+
      SevenColumn.lowDigit (5+9*u) (SevenColumn.carry q z))
    (hji : 10=SevenColumn.lowDigit j 0+
      SevenColumn.lowDigit 8 (SevenColumn.carry j w)) :
    j=11 := by
  have hqcarry : SevenColumn.carry q z≤1 := by
    unfold SevenColumn.carry
    omega
  have hjcarry : SevenColumn.carry j w≤1 := by
    unfold SevenColumn.carry
    omega
  have hj4 : 4≤j := by
    have huCases : u=0 ∨ u=1 := by omega
    rcases huCases with rfl | rfl <;>
      simp only [SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.reduceAdd] at hqj <;>
      omega
  have hsmall : 8+SevenColumn.carry j w<10 := by omega
  have hjiLinear : 10=j%10+8+SevenColumn.carry j w := by
    simpa only [SevenColumn.lowDigit,Nat.add_zero,
      Nat.mod_eq_of_lt hsmall,Nat.add_assoc] using hji
  by_cases hjSmall : j<10
  · have hjRem : j%10=j := Nat.mod_eq_of_lt hjSmall
    rw [hjRem] at hjiLinear
    omega
  · have hjCarryOne : SevenColumn.carry j w=1 := by
      unfold SevenColumn.carry
      omega
    have hjRem : j%10+10=j := by omega
    rw [hjCarryOne] at hjiLinear
    omega

private theorem incoming_after_eleven
    (j i w : Nat) (_hj : j≤18) (hw : w<2)
    (hji : i=SevenColumn.lowDigit j 1+SevenColumn.lowDigit 11 w) :
    1≤i ∧ i≤11 := by
  unfold SevenColumn.lowDigit at hji
  omega

private theorem nongrowing_ten_cases
    (h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2)
    (hbf : bf<2) (hbe : be<2)
    (ri : SevenColumn.carry 10 bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit 10 0+SevenColumn.lowDigit 10 bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    (h=0 ∧ g=1 ∧ f=3 ∧ e=7 ∧ bi=0 ∧ bh=0 ∧ bg=0 ∧ bf=0) ∨
    (h=0 ∧ g=1 ∧ f=3 ∧ e=8 ∧ bi=0 ∧ bh=0 ∧ bg=0 ∧ bf=1) ∨
    (h=0 ∧ g=1 ∧ f=4 ∧ e=9 ∧ bi=0 ∧ bh=0 ∧ bg=1 ∧ bf=0 ∧ be=0) ∨
    (h=1 ∧ g=4 ∧ f=9 ∧ e=9 ∧ bi=1 ∧ bh=1 ∧ bg=0 ∧ bf=0 ∧ be=0) := by
  have _ri_retained := ri
  have _hbe_retained := hbe
  have hhLt := ten_carry_zero_lt h bh rh
  have hgLt := ten_carry_zero_lt g bg rg
  have hfLt := ten_carry_zero_lt f bf rf
  have heLt := ten_carry_zero_lt e be re
  have hh : h=bi := by
    unfold SevenColumn.lowDigit at ih
    omega
  have hgLinear := ten_no_wrap_emission h g 1 bh (by omega) hhLt hg
  have hfLinear := ten_no_wrap_emission g f 1 bg (by omega) hgLt gf
  by_cases hf9 : f=9
  · have hbf0 : bf=0 := by omega
    have he9 : e=9 := by
      simpa only [hf9,hbf0,SevenColumn.lowDigit,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod] using fe
    refine Or.inr (Or.inr (Or.inr ?_))
    exact ⟨by omega,by omega,hf9,he9,by omega,by omega,by omega,hbf0,by omega⟩
  · have heLinear := ten_no_wrap_emission f e 1 bf (by omega) hfLt fe
    have hfCases : f=3 ∨ f=4 := by omega
    rcases hfCases with hf3 | hf4
    · have hbfCases : bf=0 ∨ bf=1 := by omega
      rcases hbfCases with hbf0 | hbf1
      · refine Or.inl ?_
        exact ⟨by omega,by omega,hf3,by omega,by omega,by omega,by omega,hbf0⟩
      · refine Or.inr (Or.inl ?_)
        exact ⟨by omega,by omega,hf3,by omega,by omega,by omega,by omega,hbf1⟩
    · refine Or.inr (Or.inr (Or.inl ?_))
      exact ⟨by omega,by omega,hf4,by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem nongrowing_ten_following
    (h g f e bi bh bg bf be i hn gn fn en Bi Bh Bg Bf Be : Nat)
    (first :
      (h=0 ∧ g=1 ∧ f=3 ∧ e=7 ∧ bi=0 ∧ bh=0 ∧ bg=0 ∧ bf=0) ∨
      (h=0 ∧ g=1 ∧ f=3 ∧ e=8 ∧ bi=0 ∧ bh=0 ∧ bg=0 ∧ bf=1) ∨
      (h=0 ∧ g=1 ∧ f=4 ∧ e=9 ∧ bi=0 ∧ bh=0 ∧ bg=1 ∧ bf=0 ∧ be=0) ∨
      (h=1 ∧ g=4 ∧ f=9 ∧ e=9 ∧ bi=1 ∧ bh=1 ∧ bg=0 ∧ bf=0 ∧ be=0))
    (ilo : 1≤i) (ihi : i≤11)
    (hBi : Bi<2) (hBh : Bh<2) (hBg : Bg<2) (hBf : Bf<2) (hBe : Be<2)
    (ri : SevenColumn.carry i Bi=bi)
    (rh : SevenColumn.carry hn Bh=bh)
    (rg : SevenColumn.carry gn Bg=bg)
    (rf : SevenColumn.carry fn Bf=bf)
    (re : SevenColumn.carry en Be=be)
    (ih : hn=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i Bi)
    (hg : gn=SevenColumn.lowDigit hn (SevenColumn.carry h 1)+SevenColumn.lowDigit hn Bh)
    (gf : fn=SevenColumn.lowDigit gn (SevenColumn.carry g 1)+SevenColumn.lowDigit gn Bg)
    (fe : en=SevenColumn.lowDigit fn (SevenColumn.carry f 1)+SevenColumn.lowDigit fn Bf) :
    h=0 ∧ g=1 ∧ ((i=1 ∧ f=3 ∧ e=8) ∨ (i=2 ∧ f=4 ∧ e=9)) := by
  have _hBf_retained := hBf
  have _hBe_retained := hBe
  rcases first with hA | hB | hC | hD
  · rcases hA with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] at hg gf
    obtain ⟨_hi1,_hn3,hgn6⟩ :=
      ten_zero_pair_following i hn gn Bi Bh Bg ilo ri rh rg ih hg
    have hgLt := ten_carry_zero_lt gn Bg rg
    have hfLt := ten_carry_zero_lt fn Bf rf
    have hfLinear := ten_no_wrap_emission gn fn 0 Bg (by omega) hgLt gf
    omega
  · rcases hB with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] at hg
    obtain ⟨hi1,_hn3,_gn6⟩ :=
      ten_zero_pair_following i hn gn Bi Bh Bg ilo ri rh rg ih hg
    exact ⟨rfl,rfl,Or.inl ⟨hi1,rfl,rfl⟩⟩
  · rcases hC with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    simp only [SevenColumn.carry,Nat.reduceAdd,Nat.reduceDiv] at hg gf fe
    have hi2 := ten_one_middle_following i hn gn fn en Bi Bh Bg Bf Be
      ilo hBi hBh hBg ri rh rg rf re ih hg gf fe
    exact ⟨rfl,rfl,Or.inr ⟨hi2,rfl,rfl⟩⟩
  · rcases hD with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact False.elim
      (ten_one_reverse_following_impossible i hn Bi Bh ihi hBi hBh ri rh ih)

theorem refine_ten_arm
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=10) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    j 12=11 ∧ H 12=0 ∧ G 12=1 ∧
    ((I 13=1 ∧ F 12=3 ∧ E 12=8) ∨ (I 13=2 ∧ F 12=4 ∧ E 12=9)) := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  obtain ⟨h12K,h12S,h12L,h12N,h12M,h12V⟩ := history.twelfth_widths
  obtain ⟨hi10,_hir11,hh10,_hj10,_hjr10⟩ := eleven.selected_tenth
  obtain ⟨hj11,hi11,hir12,_hjr11⟩ := eleven.incoming_eleventh
  obtain ⟨hh11,hhr12,hg11,hgr12,hf11,hfr12,he11,her12⟩ :=
    eleven.nongrowing_eleventh
  obtain ⟨_hir10,hh9,_hhr10,hg9,_hgr10,hf9,_hfr10,he9,
    _ha9,_hp9,_hcases⟩ := prior.seven_ninth tenth.selected_ninth
  obtain ⟨_hhr11,hg10,_hgr11,hf10,_hfr11,he10,_her11⟩ :=
    tenth.tail_nongrowing
  have htwelve := Or.resolve_left following.following_cases (by
    intro hnine
    have hbad : (12:Nat)=9 := prior.selected_terminal.symm.trans hnine.1
    cases hbad)
  obtain ⟨_hc8,_hp8,_ha8,he8,hf8,hib9,hhb9,_hgb9,_hfb9,_hpb9,
    _hi4,_hi7⟩ := htwelve
  have hg8 : G 8=15 := by
    rw [following.g_eighth,hib9,hhb9]
    all_goals decide +kernel
  have hil12 : DecimalDigits.carry I 12=0 := by
    change SevenColumn.carry (I 11)
      (SevenColumn.carry (I 10) (DecimalDigits.carry I 10))=0
    rw [hi11,hi10]
    have hb := DecimalDigits.carry_bounded I L base.admissible_I.2.2.1 10 (by omega)
    unfold SevenColumn.carry
    omega
  have hhl12 : DecimalDigits.carry H 12=1 := by
    change SevenColumn.carry (H 11) (SevenColumn.carry (H 10)
      (SevenColumn.carry (H 9) (DecimalDigits.carry H 9)))=1
    rw [hh11,hh10,hh9]
    have hb := DecimalDigits.carry_bounded H L base.admissible_H.2.2.1 9 (by omega)
    unfold SevenColumn.carry
    omega
  have hgl12 : DecimalDigits.carry G 12=1 := by
    change SevenColumn.carry (G 11) (SevenColumn.carry (G 10)
      (SevenColumn.carry (G 9) (SevenColumn.carry (G 8)
        (DecimalDigits.carry G 8))))=1
    rw [hg11,hg10,hg9,hg8]
    have hb := DecimalDigits.carry_bounded G L base.admissible_G.2.2.1 8 (by omega)
    unfold SevenColumn.carry
    omega
  have hfl12 : DecimalDigits.carry F 12=1 := by
    change SevenColumn.carry (F 11) (SevenColumn.carry (F 10)
      (SevenColumn.carry (F 9) (SevenColumn.carry (F 8)
        (DecimalDigits.carry F 8))))=1
    rw [hf11,hf10,hf9,hf8]
    have hb := DecimalDigits.carry_bounded F L base.admissible_F.2.2.1 8 (by omega)
    unfold SevenColumn.carry
    omega
  have hel12 : DecimalDigits.carry E 12=0 := by
    change SevenColumn.carry (E 11) (SevenColumn.carry (E 10)
      (SevenColumn.carry (E 9) (SevenColumn.carry (E 8)
        (DecimalDigits.carry E 8))))=0
    rw [he11,he10,he9,he8]
    have hb := DecimalDigits.carry_bounded E L base.admissible_E.2.2.1 8 (by omega)
    unfold SevenColumn.carry
    omega
  have hIr := (eThreeSevenFolded% reverse_frame) I L 12 base.admissible_I h12L
  have hHr := (eThreeSevenFolded% reverse_frame) H L 12 base.admissible_H h12L
  have hGr := (eThreeSevenFolded% reverse_frame) G L 12 base.admissible_G h12L
  have hFr := (eThreeSevenFolded% reverse_frame) F L 12 base.admissible_F h12L
  have hEr := (eThreeSevenFolded% reverse_frame) E L 12 base.admissible_E h12L
  simp only [Nat.reduceAdd] at hIr hHr hGr hFr hEr
  rw [hir12] at hIr
  rw [hhr12] at hHr
  rw [hgr12] at hGr
  rw [hfr12] at hFr
  rw [her12] at hEr
  have hIH := (eThreeSevenFolded% nongrowing_emission) I L 12
    base.admissible_I h12L base.mode_I
  have hHG := (eThreeSevenFolded% nongrowing_emission) H L 12
    base.admissible_H h12L base.mode_H
  have hGF := (eThreeSevenFolded% nongrowing_emission) G L 12
    base.admissible_G h12L base.mode_G
  have hFE := (eThreeSevenFolded% nongrowing_emission) F L 12
    base.admissible_F h12L base.mode_F
  simp only [Nat.reduceAdd] at hIH hHG hGF hFE
  rw [base.map_IH 12 h12L,hil12] at hIH
  rw [base.map_HG 12 h12L,hhl12] at hHG
  rw [base.map_GF 12 h12L,hgl12] at hGF
  rw [base.map_FE 12 h12L,hfl12] at hFE
  rw [hi12] at hIr hIH
  have hjl12 : DecimalDigits.carry j 12=0 := by
    change SevenColumn.carry (j 11) (DecimalDigits.carry j 11)=0
    rw [hj11]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1 11 (by omega)
    unfold SevenColumn.carry
    omega
  have hQr12 := (eThreeSevenFolded% reverse_frame) q K 12 incoming.q_admissible h12K
  have hJr12 := (eThreeSevenFolded% reverse_frame) j S 12 incoming.j_admissible h12S
  simp only [Nat.reduceAdd] at hQr12 hJr12
  have hQJ12 := (eThreeSevenFolded% growing_emission) q K 12
    incoming.q_admissible h12K (by decide) incoming.grow_q
  have hJI12 := (eThreeSevenFolded% growing_emission) j S 12
    incoming.j_admissible h12S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hQJ12 hJI12
  rw [incoming.map_qj 12 h12S,eleven.source_eleventh.1,
    eleven.source_eleventh.2,←hQr12] at hQJ12
  rw [incoming.map_ji 12 h12L,hjl12,hj11,←hJr12,hi12] at hJI12
  have hj12 := incoming_twelve_ten
    (q 12) (j 12) (DecimalDigits.carry q (K-11))
    (DecimalDigits.carry q (K-13)) (DecimalDigits.carry j (S-13))
    (incoming.q_admissible.2.2.1 12 h12K)
    (incoming.j_admissible.2.2.1 12 h12S)
    ((eThreeSevenFolded% port_bit) q K 11 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) q K 13 incoming.q_admissible)
    ((eThreeSevenFolded% port_bit) j S 13 incoming.j_admissible) hQJ12 hJI12

  have hKS := incoming.width_qj
  have hSL := incoming.width_ji
  have h13S : 13<S := by omega
  have h13L : 13<L := by omega
  have hjl13 : DecimalDigits.carry j 13=1 := by
    change SevenColumn.carry (j 12) (DecimalDigits.carry j 12)=1
    rw [hj12,hjl12]
    all_goals decide +kernel
  have hJI13 := (eThreeSevenFolded% growing_emission) j S 13
    incoming.j_admissible h13S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI13
  rw [incoming.map_ji 13 h13L,hjl13,hj12] at hJI13
  have hiBounds := incoming_after_eleven (j 13) (I 13)
    (DecimalDigits.carry j (S-13))
    (incoming.j_admissible.2.2.1 13 h13S)
    ((eThreeSevenFolded% port_bit) j S 13 incoming.j_admissible) hJI13
  have first := nongrowing_ten_cases (H 12) (G 12) (F 12) (E 12)
    (DecimalDigits.carry I (L-13)) (DecimalDigits.carry H (L-13))
    (DecimalDigits.carry G (L-13)) (DecimalDigits.carry F (L-13))
    (DecimalDigits.carry E (L-13))
    ((eThreeSevenFolded% port_bit) I L 13 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 13 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 13 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 13 base.admissible_F)
    ((eThreeSevenFolded% port_bit) E L 13 base.admissible_E)
    hIr hHr hGr hFr hEr hIH hHG hGF hFE
  have hil13 : DecimalDigits.carry I 13=1 := by
    change SevenColumn.carry (I 12) (DecimalDigits.carry I 12)=1
    rw [hi12,hil12]
    all_goals decide +kernel
  have hhl13 : DecimalDigits.carry H 13=SevenColumn.carry (H 12) 1 := by
    change SevenColumn.carry (H 12) (DecimalDigits.carry H 12)=_
    rw [hhl12]
  have hgl13 : DecimalDigits.carry G 13=SevenColumn.carry (G 12) 1 := by
    change SevenColumn.carry (G 12) (DecimalDigits.carry G 12)=_
    rw [hgl12]
  have hfl13 : DecimalDigits.carry F 13=SevenColumn.carry (F 12) 1 := by
    change SevenColumn.carry (F 12) (DecimalDigits.carry F 12)=_
    rw [hfl12]
  have hIr13 := (eThreeSevenFolded% reverse_frame) I L 13 base.admissible_I h13L
  simp only [Nat.reduceAdd] at hIr13
  have hHr13 := (eThreeSevenFolded% reverse_frame) H L 13 base.admissible_H h13L
  simp only [Nat.reduceAdd] at hHr13
  have hGr13 := (eThreeSevenFolded% reverse_frame) G L 13 base.admissible_G h13L
  simp only [Nat.reduceAdd] at hGr13
  have hFr13 := (eThreeSevenFolded% reverse_frame) F L 13 base.admissible_F h13L
  simp only [Nat.reduceAdd] at hFr13
  have hEr13 := (eThreeSevenFolded% reverse_frame) E L 13 base.admissible_E h13L
  simp only [Nat.reduceAdd] at hEr13
  have hIH13 := (eThreeSevenFolded% nongrowing_emission) I L 13
    base.admissible_I h13L base.mode_I
  simp only [Nat.reduceAdd] at hIH13
  rw [base.map_IH 13 h13L,hil13] at hIH13
  have hHG13 := (eThreeSevenFolded% nongrowing_emission) H L 13
    base.admissible_H h13L base.mode_H
  simp only [Nat.reduceAdd] at hHG13
  rw [base.map_HG 13 h13L,hhl13] at hHG13
  have hGF13 := (eThreeSevenFolded% nongrowing_emission) G L 13
    base.admissible_G h13L base.mode_G
  simp only [Nat.reduceAdd] at hGF13
  rw [base.map_GF 13 h13L,hgl13] at hGF13
  have hFE13 := (eThreeSevenFolded% nongrowing_emission) F L 13
    base.admissible_F h13L base.mode_F
  simp only [Nat.reduceAdd] at hFE13
  rw [base.map_FE 13 h13L,hfl13] at hFE13
  have result := nongrowing_ten_following (H 12) (G 12) (F 12) (E 12)
    (DecimalDigits.carry I (L-13)) (DecimalDigits.carry H (L-13))
    (DecimalDigits.carry G (L-13)) (DecimalDigits.carry F (L-13))
    (DecimalDigits.carry E (L-13))
    (I 13) (H 13) (G 13) (F 13) (E 13)
    (DecimalDigits.carry I (L-14)) (DecimalDigits.carry H (L-14))
    (DecimalDigits.carry G (L-14)) (DecimalDigits.carry F (L-14))
    (DecimalDigits.carry E (L-14)) first hiBounds.1 hiBounds.2
    ((eThreeSevenFolded% port_bit) I L 14 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 14 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 14 base.admissible_G)
    ((eThreeSevenFolded% port_bit) F L 14 base.admissible_F)
    ((eThreeSevenFolded% port_bit) E L 14 base.admissible_E)
    hIr13 hHr13 hGr13 hFr13 hEr13 hIH13 hHG13 hGF13 hFE13
  exact ⟨history,hj12,result.1,result.2.1,result.2.2⟩

theorem actual_ten_arm_fields
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=10) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum h L 12=0 ∧ columnSum g L 12=1 ∧
    ((columnSum i L 13=1 ∧ columnSum f L 12=3 ∧ columnSum e L 12=8) ∨
     (columnSum i L 13=2 ∧ columnSum f L 12=4 ∧ columnSum e L 12=9)) := by
  have saved := history
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have result := refine_ten_arm R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12
  exact ⟨saved,result.2.2.1,result.2.2.2.1,result.2.2.2.2⟩

end Actual196FirstGrowingFifteenEThreeTwelveTenRefinement

#print axioms Actual196FirstGrowingFifteenEThreeTwelveTenRefinement.refine_ten_arm
#print axioms Actual196FirstGrowingFifteenEThreeTwelveTenRefinement.actual_ten_arm_fields
