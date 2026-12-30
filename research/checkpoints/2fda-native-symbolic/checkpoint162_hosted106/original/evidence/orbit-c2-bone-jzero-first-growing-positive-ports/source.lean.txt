import P196.Actual196C2BOneJZeroFirstGrowingNinePort

/-!
Positive reverse-seven consequences for the SAME original I16/I7=9 frame.
The complete eight words, all seven original maps and every old port remain.
The existing reverse-seven theorem is invoked once; its proof is not copied.
The two folded-column utilities are exact attributed copies.
No actual entrance or full selected-branch exclusion is asserted.
-/
namespace Actual196C2BOneJZeroFirstGrowingPositivePorts

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingNinePort

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem nongrowing_emission (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K)
    (hn : DecimalDigits.carry q K = 0) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q (K-(i+1))) := by
  have he := folded_emission_no_overflow q K i hi ha.2.2.2.1 hn
  rw [show K-1-i=K-(i+1) by omega] at he
  exact he

private theorem positive_seven_sixth
    (h6 g6 x y : Nat) (hx : x<2) (hy : y<2)
    (hIH : h6=SevenColumn.lowDigit 16 1+SevenColumn.lowDigit 16 x)
    (hHG : g6=SevenColumn.lowDigit h6 1+SevenColumn.lowDigit h6 y)
    (hGr : SevenColumn.carry g6 1=0) :
    x=0 ∧ h6=13 ∧ g6=7+y := by
  have hxlow : (16+x)%10=6+x := by omega
  have hH : h6=13+x := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hxlow] at hIH
    omega
  have hHone : (h6+1)%10=4+x := by omega
  have hHy : (h6+y)%10=3+x+y := by omega
  have hG : g6=7+2*x+y := by
    simp only [SevenColumn.lowDigit,hHone,hHy] at hHG
    omega
  have hgBound : g6≤8 := by
    unfold SevenColumn.carry at hGr
    omega
  have hx0 : x=0 := by omega
  exact ⟨hx0,by omega,by omega⟩

private theorem positive_eighth_range
    (i8 h8 g8 a b c : Nat) (ha : a<2) (hb : b<2) (hc : c<2)
    (hiReverse : SevenColumn.carry i8 a=0)
    (hhReverse : SevenColumn.carry h8 b=0)
    (hgReverse : SevenColumn.carry g8 c=1)
    (hIH : h8=SevenColumn.lowDigit i8 1+SevenColumn.lowDigit i8 a)
    (hHG : g8=SevenColumn.lowDigit h8 1+SevenColumn.lowDigit h8 b) :
    i8=1 ∨ i8=2 ∨ i8=3 ∨ i8=4 ∨ i8=9 := by
  unfold SevenColumn.carry at hiReverse hhReverse hgReverse
  have hiBound : i8≤9 := by omega
  have hhBound : h8≤9 := by omega
  have hgBound : 9≤g8 := by omega
  by_cases hiNine : i8=9
  · exact Or.inr (Or.inr (Or.inr (Or.inr hiNine)))
  · have hiSmall : i8≤8 := by omega
    have hiLow : SevenColumn.lowDigit i8 1=i8+1 := by
      unfold SevenColumn.lowDigit
      omega
    have hiBackLow : SevenColumn.lowDigit i8 a=i8+a := by
      unfold SevenColumn.lowDigit
      omega
    rw [hiLow,hiBackLow] at hIH
    have hiFour : i8≤4 := by omega
    have hiPositive : 1≤i8 := by
      by_cases hiZero : i8=0
      · have hhSmall : h8≤2 := by omega
        have hhLow : SevenColumn.lowDigit h8 1=h8+1 := by
          unfold SevenColumn.lowDigit
          omega
        have hhBackLow : SevenColumn.lowDigit h8 b=h8+b := by
          unfold SevenColumn.lowDigit
          omega
        rw [hhLow,hhBackLow] at hHG
        omega
      · omega
    omega

structure FirstGrowingPositivePortFrame
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat) : Prop where
  previous : FirstGrowingEighthFrame L N M V v I H G F E A P C
  selected_zero : v=0
  selected_six : I 6=16
  selected_seven : I 7=9
  back_I_seven : DecimalDigits.carry I (L-7)=0
  back_I_eight : DecimalDigits.carry I (L-8)=0
  back_H_seven : DecimalDigits.carry H (L-7)=0
  back_H_eight : DecimalDigits.carry H (L-8)=0
  back_G_seven : DecimalDigits.carry G (L-7)=1
  back_G_eight : DecimalDigits.carry G (L-8)=1
  h_six : H 6=13
  g_six : G 6=7
  f_six : F 6=16
  h_seven : H 7=9
  g_seven : G 7=9
  f_seven : F 7=9
  low_I_seven : DecimalDigits.carry I 7=1
  low_I_eight : DecimalDigits.carry I 8=1
  low_H_seven : DecimalDigits.carry H 7=1
  low_H_eight : DecimalDigits.carry H 8=1
  low_G_seven : DecimalDigits.carry G 7=0
  low_G_eight : DecimalDigits.carry G 8=0
  low_F_seven : DecimalDigits.carry F 7=1
  low_F_eight : DecimalDigits.carry F 8=1
  eighth_range : 9≤L → I 8=1 ∨ I 8=2 ∨ I 8=3 ∨ I 8=4 ∨ I 8=9

theorem first_growing_sixteen_nine_positive_ports
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (h : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (hv : v=0) (hiSix : I 6=16) (hiSeven : I 7=9) :
    FirstGrowingPositivePortFrame L N M V v I H G F E A P C := by
  have hL := h.width
  have hG7 := first_growing_sixteen_nine_reverse_seven_one
    L N M V v I H G F E A P C h hv hiSix hiSeven
  have hiBackBound : DecimalDigits.carry I (L-7)<2 := by
    have hb := DecimalDigits.carry_bounded I L h.admissible_I.2.2.1
      (L-7) (Nat.sub_le L 7)
    omega
  have hhBackBound : DecimalDigits.carry H (L-7)<2 := by
    have hb := DecimalDigits.carry_bounded H L h.admissible_H.2.2.1
      (L-7) (Nat.sub_le L 7)
    omega
  have hIH := nongrowing_emission I L 6 h.admissible_I (by omega) h.mode_I
  simp only [Nat.reduceAdd] at hIH
  rw [h.map_IH 6 (by omega),hiSix,h.low_I_six] at hIH
  have hHG := nongrowing_emission H L 6 h.admissible_H (by omega) h.mode_H
  simp only [Nat.reduceAdd] at hHG
  rw [h.map_HG 6 (by omega),h.low_H_six] at hHG
  have hGr : SevenColumn.carry (G 6) 1=0 := by
    have hr := reverse_frame G L 6 h.admissible_G (by omega)
    simpa only [Nat.reduceAdd,hG7,h.back_G_six,hv] using hr
  obtain ⟨hiBack7,hH6,hG6formula⟩ := positive_seven_sixth
    (H 6) (G 6) (DecimalDigits.carry I (L-7)) (DecimalDigits.carry H (L-7))
    hiBackBound hhBackBound hIH hHG hGr
  have hiLow7 : DecimalDigits.carry I 7=1 := by
    change (I 6+DecimalDigits.carry I 6)/10=1
    rw [hiSix,h.low_I_six]
  have hiLow8 : DecimalDigits.carry I 8=1 := by
    change (I 7+DecimalDigits.carry I 7)/10=1
    rw [hiSeven,hiLow7]
  have hiBack8 : DecimalDigits.carry I (L-8)=0 := by
    have hr := reverse_frame I L 7 h.admissible_I (by omega)
    simp only [Nat.reduceAdd,hiSeven,hiBack7,SevenColumn.carry] at hr
    omega
  have hhLow7 : DecimalDigits.carry H 7=1 := by
    change (H 6+DecimalDigits.carry H 6)/10=1
    rw [hH6,h.low_H_six]
  have hH7value : H 7=9 := by
    have he := nongrowing_emission I L 7 h.admissible_I (by omega) h.mode_I
    simp only [Nat.reduceAdd] at he
    rw [h.map_IH 7 (by omega),hiSeven,hiLow7,hiBack8] at he
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
  have hhLow8 : DecimalDigits.carry H 8=1 := by
    change (H 7+DecimalDigits.carry H 7)/10=1
    rw [hH7value,hhLow7]
  have hHports : DecimalDigits.carry H (L-8)=DecimalDigits.carry H (L-7) := by
    have hr := reverse_frame H L 7 h.admissible_H (by omega)
    simp only [Nat.reduceAdd,hH7value,SevenColumn.carry] at hr
    have hb := DecimalDigits.carry_bounded H L h.admissible_H.2.2.1
      (L-8) (Nat.sub_le L 8)
    omega
  have hG7emit := nongrowing_emission H L 7 h.admissible_H (by omega) h.mode_H
  simp only [Nat.reduceAdd] at hG7emit
  rw [h.map_HG 7 (by omega),hH7value,hhLow7,hHports] at hG7emit
  have hG7reverse : SevenColumn.carry (G 7) (DecimalDigits.carry G (L-8))=1 := by
    simpa only [Nat.reduceAdd,hG7] using reverse_frame G L 7 h.admissible_G (by omega)
  have hgBack8Bound : DecimalDigits.carry G (L-8)<2 := by
    have hb := DecimalDigits.carry_bounded G L h.admissible_G.2.2.1
      (L-8) (Nat.sub_le L 8)
    omega
  have hhBack7 : DecimalDigits.carry H (L-7)=0 := by
    by_cases hzero : DecimalDigits.carry H (L-7)=0
    · exact hzero
    · have hone : DecimalDigits.carry H (L-7)=1 := by omega
      have hGzero : G 7=0 := by
        simpa only [hone,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hG7emit
      rw [hGzero] at hG7reverse
      unfold SevenColumn.carry at hG7reverse
      omega
  have hhBack8 : DecimalDigits.carry H (L-8)=0 := hHports.trans hhBack7
  have hG7value : G 7=9 := by
    simpa only [hhBack7,SevenColumn.lowDigit,Nat.reduceAdd,
      Nat.add_zero,Nat.reduceMod] using hG7emit
  have hgBack8 : DecimalDigits.carry G (L-8)=1 := by
    rw [hG7value] at hG7reverse
    unfold SevenColumn.carry at hG7reverse
    omega
  have hG6 : G 6=7 := by simpa only [hhBack7,Nat.add_zero] using hG6formula
  have hgLow7 : DecimalDigits.carry G 7=0 := by
    change (G 6+DecimalDigits.carry G 6)/10=0
    rw [hG6,h.low_G_six]
  have hgLow8 : DecimalDigits.carry G 8=0 := by
    change (G 7+DecimalDigits.carry G 7)/10=0
    rw [hG7value,hgLow7]
  have hF6 : F 6=16 := by
    have he := nongrowing_emission G L 6 h.admissible_G (by omega) h.mode_G
    simp only [Nat.reduceAdd] at he
    rw [h.map_GF 6 (by omega),hG6,h.low_G_six,hG7] at he
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using he
  have hfLow7 : DecimalDigits.carry F 7=1 := by
    change (F 6+DecimalDigits.carry F 6)/10=1
    rw [hF6,h.low_F_six]
  have hF7value : F 7=9 := by
    have he := nongrowing_emission G L 7 h.admissible_G (by omega) h.mode_G
    simp only [Nat.reduceAdd] at he
    rw [h.map_GF 7 (by omega),hG7value,hgLow7,hgBack8] at he
    simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.add_zero,Nat.reduceMod] using he
  have hfLow8 : DecimalDigits.carry F 8=1 := by
    change (F 7+DecimalDigits.carry F 7)/10=1
    rw [hF7value,hfLow7]
  have hi8range : 9≤L → I 8=1 ∨ I 8=2 ∨ I 8=3 ∨ I 8=4 ∨ I 8=9 := by
    intro hL9
    have hir : SevenColumn.carry (I 8) (DecimalDigits.carry I (L-9))=0 := by
      simpa only [Nat.reduceAdd,hiBack8] using reverse_frame I L 8 h.admissible_I (by omega)
    have hhr : SevenColumn.carry (H 8) (DecimalDigits.carry H (L-9))=0 := by
      simpa only [Nat.reduceAdd,hhBack8] using reverse_frame H L 8 h.admissible_H (by omega)
    have hgr : SevenColumn.carry (G 8) (DecimalDigits.carry G (L-9))=1 := by
      simpa only [Nat.reduceAdd,hgBack8] using reverse_frame G L 8 h.admissible_G (by omega)
    have him := nongrowing_emission I L 8 h.admissible_I (by omega) h.mode_I
    simp only [Nat.reduceAdd] at him
    rw [h.map_IH 8 (by omega),hiLow8] at him
    have hhm := nongrowing_emission H L 8 h.admissible_H (by omega) h.mode_H
    simp only [Nat.reduceAdd] at hhm
    rw [h.map_HG 8 (by omega),hhLow8] at hhm
    exact positive_eighth_range (I 8) (H 8) (G 8)
      (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9)) (DecimalDigits.carry G (L-9))
      (by have hb := DecimalDigits.carry_bounded I L h.admissible_I.2.2.1 (L-9) (Nat.sub_le L 9); omega)
      (by have hb := DecimalDigits.carry_bounded H L h.admissible_H.2.2.1 (L-9) (Nat.sub_le L 9); omega)
      (by have hb := DecimalDigits.carry_bounded G L h.admissible_G.2.2.1 (L-9) (Nat.sub_le L 9); omega)
      hir hhr hgr him hhm
  exact {
    previous := h
    selected_zero := hv
    selected_six := hiSix
    selected_seven := hiSeven
    back_I_seven := hiBack7
    back_I_eight := hiBack8
    back_H_seven := hhBack7
    back_H_eight := hhBack8
    back_G_seven := hG7
    back_G_eight := hgBack8
    h_six := hH6
    g_six := hG6
    f_six := hF6
    h_seven := hH7value
    g_seven := hG7value
    f_seven := hF7value
    low_I_seven := hiLow7
    low_I_eight := hiLow8
    low_H_seven := hhLow7
    low_H_eight := hhLow8
    low_G_seven := hgLow7
    low_G_eight := hgLow8
    low_F_seven := hfLow7
    low_F_eight := hfLow8
    eighth_range := hi8range }

theorem first_growing_positive_ports_preserve_frame
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (h : FirstGrowingPositivePortFrame L N M V v I H G F E A P C) :
    FirstGrowingEighthFrame L N M V v I H G F E A P C :=
  h.previous

#print axioms first_growing_sixteen_nine_positive_ports
#print axioms first_growing_positive_ports_preserve_frame

end Actual196C2BOneJZeroFirstGrowingPositivePorts
