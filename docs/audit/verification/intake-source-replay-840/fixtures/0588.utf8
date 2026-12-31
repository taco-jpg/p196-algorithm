import Lean
import P196.Actual196FirstGrowingFifteenETwoHeadTail
import P196.Actual196FirstGrowingFifteenETwoTenthScalar

/-!
Refine the retained I15/E2 head-tail record on the SAME r,q,j,I history.
The ninth reverse ports are derived from the old four nongrowing maps.
The following growing frames preserve both source coefficient alternatives.
-/
namespace Actual196FirstGrowingFifteenETwoTenthCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenETwoCoupling
open Actual196FirstGrowingFifteenETwoHeadMiddle
open Actual196FirstGrowingFifteenETwoHeadTail
open Actual196FirstGrowingFifteenETwoTenthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eTwoFieldsAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenETwoCoupling
    (`Actual196FirstGrowingFifteenETwoCoupling ++ n.getId)))

macro "eTwoBackwardAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenETwoBackwardScalar
    (`Actual196FirstGrowingFifteenETwoBackwardScalar ++ n.getId)))

private theorem binary_cases (u : Nat) (hu : u<2) : u=0 ∨ u=1 := by
  omega

private theorem nine_ten_false (x : Nat) (h9 : x=9) (h10 : x=10) : False := by
  omega

private structure SelectedSeventhPorts (L : Nat) (I H G F : Nat → Nat) : Prop where
  h_seven : H 7=1
  g_seven : G 7=4
  f_seven : F 7=9
  i_back_eight : DecimalDigits.carry I (L-8)=0
  h_back_eight : DecimalDigits.carry H (L-8)=1
  g_back_eight : DecimalDigits.carry G (L-8)=1
  f_back_eight : DecimalDigits.carry F (L-8)=0
  i_lower_eight : DecimalDigits.carry I 8=1
  h_lower_eight : DecimalDigits.carry H 8=0
  g_lower_eight : DecimalDigits.carry G 8=0
  f_lower_eight : DecimalDigits.carry F 8=1

private theorem selected_seventh_ports
    (L N M V : Nat) (I H G F E A P C : Nat → Nat)
    (hs : FirstGrowingEighthFrame L N M V 0 I H G F E A P C)
    (hL : 9≤L) (hi6 : I 6=15) (hi7 : I 7=10)
    (he6 : E 6=2) (he7 : E 7=9) :
    SelectedSeventhPorts L I H G F := by
  have hL7 : 7<L := Nat.lt_of_lt_of_le (by decide : 7<9) hL
  have h6 := (eTwoFieldsAccepted% sixth_fields) L N M V I H G F E A P C
    hs hL hi6 he6
  have hIr7 := (fifteenHeadFrame% reverse_frame) I L 7 hs.admissible_I hL7
  rw [((eTwoFieldsAccepted% ETwoSixthFields.i_back_seven) h6)] at hIr7
  have hHr7 := (fifteenHeadFrame% reverse_frame) H L 7 hs.admissible_H hL7
  rw [((eTwoFieldsAccepted% ETwoSixthFields.h_back_seven) h6)] at hHr7
  have hGr7 := (fifteenHeadFrame% reverse_frame) G L 7 hs.admissible_G hL7
  rw [((eTwoFieldsAccepted% ETwoSixthFields.g_back_seven) h6)] at hGr7
  have hFr7 := (fifteenHeadFrame% reverse_frame) F L 7 hs.admissible_F hL7
  rw [((eTwoFieldsAccepted% ETwoSixthFields.f_back_seven) h6)] at hFr7
  have hIH7 := (eTwoFieldsAccepted% nongrowing_emission)
    I L 7 hs.admissible_I hL7 hs.mode_I
  rw [hs.map_IH 7 hL7,((eTwoFieldsAccepted% ETwoSixthFields.i_low_seven) h6)] at hIH7
  have hHG7 := (eTwoFieldsAccepted% nongrowing_emission)
    H L 7 hs.admissible_H hL7 hs.mode_H
  rw [hs.map_HG 7 hL7,((eTwoFieldsAccepted% ETwoSixthFields.h_low_seven) h6)] at hHG7
  have hGF7 := (eTwoFieldsAccepted% nongrowing_emission)
    G L 7 hs.admissible_G hL7 hs.mode_G
  rw [hs.map_GF 7 hL7,((eTwoFieldsAccepted% ETwoSixthFields.g_low_seven) h6)] at hGF7
  have hFE7 := (eTwoFieldsAccepted% nongrowing_emission)
    F L 7 hs.admissible_F hL7 hs.mode_F
  rw [hs.map_FE 7 hL7,((eTwoFieldsAccepted% ETwoSixthFields.f_low_seven) h6),he7] at hFE7
  have hc := (eTwoBackwardAccepted% seventh_fields)
    (I 7) (H 7) (G 7) (F 7)
    (DecimalDigits.carry I (L-8)) (DecimalDigits.carry H (L-8))
    (DecimalDigits.carry G (L-8)) (DecimalDigits.carry F (L-8))
    (by simpa only [hi7] using (by decide : (10:Nat)≤14))
    ((eTwoFieldsAccepted% port_bit) I L 8 hs.admissible_I)
    ((eTwoFieldsAccepted% port_bit) H L 8 hs.admissible_H)
    ((eTwoFieldsAccepted% port_bit) G L 8 hs.admissible_G)
    ((eTwoFieldsAccepted% port_bit) F L 8 hs.admissible_F)
    hIr7 hHr7 hGr7 hFr7 hIH7 hHG7 hGF7 hFE7
  have ht : I 7=10 ∧ H 7=1 ∧ G 7=4 ∧ F 7=9 ∧
      DecimalDigits.carry I (L-8)=0 ∧ DecimalDigits.carry H (L-8)=1 ∧
      DecimalDigits.carry G (L-8)=1 ∧ DecimalDigits.carry F (L-8)=0 := by
    rcases hc with hc | hc
    · exact False.elim (nine_ten_false (I 7) hc.1 hi7)
    · exact hc
  obtain ⟨_hi,hh,hg,hf,hri,hrh,hrg,hrf⟩ := ht
  have hil : DecimalDigits.carry I 8=1 := by
    change SevenColumn.carry (I 7) (DecimalDigits.carry I 7)=1
    rw [hi7,((eTwoFieldsAccepted% ETwoSixthFields.i_low_seven) h6)]
    rfl
  have hhl : DecimalDigits.carry H 8=0 := by
    change SevenColumn.carry (H 7) (DecimalDigits.carry H 7)=0
    rw [hh,((eTwoFieldsAccepted% ETwoSixthFields.h_low_seven) h6)]
    rfl
  have hgl : DecimalDigits.carry G 8=0 := by
    change SevenColumn.carry (G 7) (DecimalDigits.carry G 7)=0
    rw [hg,((eTwoFieldsAccepted% ETwoSixthFields.g_low_seven) h6)]
    rfl
  have hfl : DecimalDigits.carry F 8=1 := by
    change SevenColumn.carry (F 7) (DecimalDigits.carry F 7)=1
    rw [hf,((eTwoFieldsAccepted% ETwoSixthFields.f_low_seven) h6)]
    rfl
  exact ⟨hh,hg,hf,hri,hrh,hrg,hrf,hil,hhl,hgl,hfl⟩

private theorem low_ancestor_eighth_upper (c d ell : Nat) (r : Nat → Nat)
    (hell : ell<2) (hc : FifteenHeadLowNinthCases c d r ell) : r 8≤14 := by
  rcases hc with hc | hc | hc
  · obtain ⟨_hc,_hd,he⟩ := hc
    omega
  · obtain ⟨_hc,_hd,he⟩ := hc
    omega
  · obtain ⟨_hc,_hd,he⟩ := hc
    omega

private theorem ancestor_width_ten (R : Nat) (r : Nat → Nat)
    (hR : 9≤R) (hr : Admissible R r)
    (hzero : r 0=18) (height : r 8≤14) : 10≤R := by
  by_cases hR10 : 10≤R
  · exact hR10
  · have hR9 : R=9 := by omega
    have href := hr.2.2.2.1 0 (by omega)
    rw [hR9] at href
    change r 0=r 8 at href
    omega

private theorem tenth_indices (R K S L : Nat)
    (hR : 10≤R) (hRK : R+1=K) (hKS : K+1=S) (hSL : S+1=L) :
    7<L ∧ 8<L ∧ 9<L ∧ 9<R ∧ 9<K ∧ 9<S := by
  omega

private theorem source_image_upper (x u v j : Nat)
    (hu : u<2) (hv : v<2)
    (he : j=SevenColumn.lowDigit x u+SevenColumn.lowDigit (6+9*u) v) :
    j≤16 := by
  have huc : u=0 ∨ u=1 := by omega
  rcases huc with rfl | rfl <;>
    simp only [SevenColumn.lowDigit,Nat.mul_zero,Nat.mul_one,
      Nat.add_zero,Nat.reduceAdd] at he <;> omega

private theorem nine_reverse_one (r : Nat) (hr : r<2)
    (hc : SevenColumn.carry 9 r=1) : r=1 := by
  unfold SevenColumn.carry at hc
  omega

structure FifteenETwoTenthFrame
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat) : Prop where
  previous : FifteenETwoHeadTailFrame R K S L N M V
    r q j I H G F E A P C a b c d e f g h x y z v w n
  ancestor_width : 10≤R
  h_seven : H 7=1
  g_seven : G 7=4
  f_seven : F 7=9
  i_reverse_eight : DecimalDigits.carry I (L-8)=0
  h_reverse_eight : DecimalDigits.carry H (L-8)=1
  g_reverse_eight : DecimalDigits.carry G (L-8)=1
  f_reverse_eight : DecimalDigits.carry F (L-8)=0
  i_lower_eight : DecimalDigits.carry I 8=1
  h_lower_eight : DecimalDigits.carry H 8=0
  g_lower_eight : DecimalDigits.carry G 8=0
  f_lower_eight : DecimalDigits.carry F 8=1
  i_lower_nine : DecimalDigits.carry I 9=0
  i_reverse_nine : DecimalDigits.carry I (L-9)=1
  h_reverse_nine : DecimalDigits.carry H (L-9)=1
  h_eight : H 8=16
  g_eight : G 8=13
  f_eight : F 8=6+DecimalDigits.carry G (L-9)
  e_eight : E 8=13+2*DecimalDigits.carry G (L-9)+DecimalDigits.carry F (L-9)
  positive_later_ports : 1≤2*DecimalDigits.carry G (L-9)+DecimalDigits.carry F (L-9)
  i_nine_lower : 9≤I 9
  i_nine_upper : I 9≤12
  middle_ninth_cases :
    (DecimalDigits.carry j (S-9)=0 ∧ 5≤j 9 ∧ j 9≤8 ∧ I 9=j 9+4) ∨
    (DecimalDigits.carry j (S-9)=1 ∧ 14≤j 9 ∧ j 9≤16 ∧ j 9=I 9+5)
  high_source_ninth : q 8=15 →
    (r 9=9 ∨ r 9=10 ∨ r 9=11 ∨ r 9=12 ∨ r 9=18) ∧ I 9≤12
  high_source_nine_tail : q 8=15 → r 9=9 →
    DecimalDigits.carry r 10=0 ∧ DecimalDigits.carry r (R-10)=1 ∧
    DecimalDigits.carry q (K-10)=0

theorem refine_fifteen_e_two_tenth
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (tail : FifteenETwoHeadTailFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n) :
    FifteenETwoTenthFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n := by
  have mid := tail.previous
  have old := mid.previous_e_two
  have hs := old.previous_chain
  have hi := old.previous_incoming
  have head := mid.previous_head.previous_ancestor
  have hell : DecimalDigits.carry r (R-8)<2 := Nat.lt_succ_of_le
    (DecimalDigits.carry_bounded r R head.source_admissible.2.2.1
      (R-8) (Nat.sub_le R 8))
  obtain ⟨u,hu,hqu,hq8,hlq9⟩ := mid.source_ninth_cases
  have huc : u=0 ∨ u=1 := binary_cases u hu
  have hr8upper : r 8≤14 := by
    rcases huc with hu0 | hu1
    · have hq6 : q 8=6 := by simpa only [hu0,Nat.mul_zero,Nat.add_zero] using hq8
      exact low_ancestor_eighth_upper c d (DecimalDigits.carry r (R-8)) r hell
        (tail.ancestor_low_case hq6).1
    · have hq15 : q 8=15 := by simpa only [hu1,Nat.mul_one,Nat.reduceAdd] using hq8
      have hr8 := (tail.ancestor_high_case hq15).2.2.2.1
      simpa only [hr8] using (by decide : (9:Nat)≤14)
  have hr0 : r 0=18 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head.first_four
  have hR10 := ancestor_width_ten R r tail.ancestor_width head.source_admissible hr0 hr8upper
  obtain ⟨hL7,hL8,hL9,hR9,hK9,hS9⟩ :=
    tenth_indices R K S L hR10 head.width_step hi.width_qj hi.width_ji
  have hLwidth : 9≤L := Nat.le_of_lt hL9
  have h7 := selected_seventh_ports L N M V I H G F E A P C hs hLwidth
    hi.original_i_seventh old.i_seven old.e_six old.e_seven
  have hIH8 := (eTwoFieldsAccepted% nongrowing_emission)
    I L 8 hs.admissible_I hL8 hs.mode_I
  rw [hs.map_IH 8 hL8,old.i_eight,h7.i_lower_eight] at hIH8
  have hHG8 := (eTwoFieldsAccepted% nongrowing_emission)
    H L 8 hs.admissible_H hL8 hs.mode_H
  rw [hs.map_HG 8 hL8,h7.h_lower_eight] at hHG8
  have hGF8 := (eTwoFieldsAccepted% nongrowing_emission)
    G L 8 hs.admissible_G hL8 hs.mode_G
  rw [hs.map_GF 8 hL8,h7.g_lower_eight] at hGF8
  have hFE8 := (eTwoFieldsAccepted% nongrowing_emission)
    F L 8 hs.admissible_F hL8 hs.mode_F
  rw [hs.map_FE 8 hL8,h7.f_lower_eight] at hFE8
  have h8 := e_two_selected_ninth_ports (H 8) (G 8) (F 8) (E 8)
    (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
    (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
    ((eTwoFieldsAccepted% port_bit) I L 9 hs.admissible_I)
    ((eTwoFieldsAccepted% port_bit) H L 9 hs.admissible_H)
    ((eTwoFieldsAccepted% port_bit) G L 9 hs.admissible_G)
    ((eTwoFieldsAccepted% port_bit) F L 9 hs.admissible_F)
    old.e_eight_lower hIH8 hHG8 hGF8 hFE8
  obtain ⟨hir9,hhr9,hh8,hg8,hf8,he8,hpos⟩ := h8
  have hil9 : DecimalDigits.carry I 9=0 := by
    change SevenColumn.carry (I 8) (DecimalDigits.carry I 8)=0
    rw [old.i_eight,h7.i_lower_eight]
    rfl
  have hIr9 := (fifteenHeadFrame% reverse_frame) I L 9 hs.admissible_I hL9
  rw [hir9] at hIr9
  have hJr9 := (fifteenHeadFrame% reverse_frame) j S 9 hi.j_admissible hS9
  have hQJ0 := (fifteenHeadFrame% growing_emission)
    q K 9 hi.q_admissible hK9 (by decide) hi.grow_q
  rw [hi.map_qj 9 hS9] at hQJ0
  change j 9=SevenColumn.lowDigit (q 9) (DecimalDigits.carry q 9)+
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q (K-9)) at hQJ0
  have hQJu := hQJ0
  rw [hq8,hlq9] at hQJu
  have hj9upper := source_image_upper (q 9) u (DecimalDigits.carry q (K-9)) (j 9)
    hu ((eTwoFieldsAccepted% port_bit) q K 9 hi.q_admissible) hQJu
  have hJI9 := (fifteenHeadFrame% growing_emission)
    j S 9 hi.j_admissible hS9 (by decide) hi.grow_j
  rw [hi.map_ji 9 hL9,mid.middle_lower_nine,mid.middle_eight] at hJI9
  change I 9=SevenColumn.lowDigit (j 9) 1+
    SevenColumn.lowDigit 13 (DecimalDigits.carry j (S-9)) at hJI9
  have hmiddle := e_two_tenth_middle_cases (j 9) (I 9)
    (DecimalDigits.carry j (S-9)) (DecimalDigits.carry j (S-10))
    (DecimalDigits.carry I (L-10))
    hj9upper ((eTwoFieldsAccepted% port_bit) j S 9 hi.j_admissible)
    ((eTwoFieldsAccepted% port_bit) j S 10 hi.j_admissible)
    ((eTwoFieldsAccepted% port_bit) I L 10 hs.admissible_I)
    hJr9 hJI9 hIr9
  have hhigh : q 8=15 →
      (r 9=9 ∨ r 9=10 ∨ r 9=11 ∨ r 9=12 ∨ r 9=18) ∧ I 9≤12 := by
    intro hq15
    obtain ⟨_hc,_hd,_hr7,hr8,_hl8,hl9,_hrr8,hrr9,hqr9⟩ :=
      tail.ancestor_high_case hq15
    have hlq9one : DecimalDigits.carry q 9=1 := by
      change SevenColumn.carry (q 8) (DecimalDigits.carry q 8)=1
      rw [hq15,mid.source_lower_eight]
      rfl
    have hRQ := (fifteenHeadFrame% growing_emission)
      r R 9 head.source_admissible hR9 (by decide) head.growing
    rw [head.columns 9 hK9,hl9,hr8,hrr9] at hRQ
    have hRQ0 : q 9=SevenColumn.lowDigit (r 9) 0 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hRQ
    have hQJ : j 9=SevenColumn.lowDigit (q 9) 1+5 := by
      simpa only [hq15,hlq9one,hqr9,SevenColumn.lowDigit,
        Nat.reduceAdd,Nat.reduceMod] using hQJ0
    have hRr9 := (fifteenHeadFrame% reverse_frame)
      r R 9 head.source_admissible hR9
    rw [hrr9] at hRr9
    have hc := e_two_tenth_high_ancestor (r 9) (q 9) (j 9) (I 9)
      (DecimalDigits.carry r (R-10)) (DecimalDigits.carry j (S-9))
      (DecimalDigits.carry j (S-10)) (DecimalDigits.carry I (L-10))
      (head.source_admissible.2.2.1 9 hR9)
      ((eTwoFieldsAccepted% port_bit) r R 10 head.source_admissible)
      ((eTwoFieldsAccepted% port_bit) j S 9 hi.j_admissible)
      ((eTwoFieldsAccepted% port_bit) j S 10 hi.j_admissible)
      ((eTwoFieldsAccepted% port_bit) I L 10 hs.admissible_I)
      hRr9 hRQ0 hQJ hJr9 hJI9 hIr9
    exact ⟨hc.1,hc.2.2⟩
  have hhighnine : q 8=15 → r 9=9 →
      DecimalDigits.carry r 10=0 ∧ DecimalDigits.carry r (R-10)=1 ∧
      DecimalDigits.carry q (K-10)=0 := by
    intro hq15 hr9
    obtain ⟨_hc,_hd,_hr7,_hr8,_hl8,hl9,_hrr8,hrr9,_hqr9⟩ :=
      tail.ancestor_high_case hq15
    have hlr10 : DecimalDigits.carry r 10=0 := by
      change SevenColumn.carry (r 9) (DecimalDigits.carry r 9)=0
      rw [hr9,hl9]
      rfl
    have hrr := (fifteenHeadFrame% reverse_frame)
      r R 9 head.source_admissible hR9
    rw [hr9,hrr9] at hrr
    have hrr10 := nine_reverse_one (DecimalDigits.carry r (R-10))
      ((eTwoFieldsAccepted% port_bit) r R 10 head.source_admissible) hrr
    have hqr10 :=
      P196.Direct196Nongrowth.GrowingZeroLowNineTail.growing_zero_low_nine_output_reverse_zero
        r q R K 9 head.source_admissible hi.q_admissible
        head.width_step.symm hR9 head.growing head.columns hr9 hlr10 hrr10
    exact ⟨hlr10,hrr10,hqr10⟩
  have _hqu_preserved := hqu
  have _hL7_preserved := hL7
  exact {
    previous := tail
    ancestor_width := hR10
    h_seven := h7.h_seven
    g_seven := h7.g_seven
    f_seven := h7.f_seven
    i_reverse_eight := h7.i_back_eight
    h_reverse_eight := h7.h_back_eight
    g_reverse_eight := h7.g_back_eight
    f_reverse_eight := h7.f_back_eight
    i_lower_eight := h7.i_lower_eight
    h_lower_eight := h7.h_lower_eight
    g_lower_eight := h7.g_lower_eight
    f_lower_eight := h7.f_lower_eight
    i_lower_nine := hil9
    i_reverse_nine := hir9
    h_reverse_nine := hhr9
    h_eight := hh8
    g_eight := hg8
    f_eight := hf8
    e_eight := he8
    positive_later_ports := hpos
    i_nine_lower := hmiddle.1
    i_nine_upper := hmiddle.2.1
    middle_ninth_cases := hmiddle.2.2
    high_source_ninth := hhigh
    high_source_nine_tail := hhighnine }

theorem fifteen_e_two_tenth_preserves
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (history : FifteenETwoTenthFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n) :
    FifteenETwoHeadTailFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n :=
  history.previous

theorem fifteen_e_two_tenth_impossible
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (history : FifteenETwoTenthFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n) : False := by
  have mid := history.previous.previous
  have old := mid.previous_e_two
  have hs := old.previous_chain
  have hi := old.previous_incoming
  have head := mid.previous_head.previous_ancestor
  obtain ⟨_hL7,_hL8,hL9,_hR9,_hK9,_hS9⟩ :=
    tenth_indices R K S L history.ancestor_width head.width_step hi.width_qj hi.width_ji
  have hhl9 : DecimalDigits.carry H 9=1 := by
    change SevenColumn.carry (H 8) (DecimalDigits.carry H 8)=1
    rw [history.h_eight,history.h_lower_eight]
    rfl
  have hgl9 : DecimalDigits.carry G 9=1 := by
    change SevenColumn.carry (G 8) (DecimalDigits.carry G 8)=1
    rw [history.g_eight,history.g_lower_eight]
    rfl
  have hIr := (fifteenHeadFrame% reverse_frame) I L 9 hs.admissible_I hL9
  rw [history.i_reverse_nine] at hIr
  have hHr := (fifteenHeadFrame% reverse_frame) H L 9 hs.admissible_H hL9
  rw [history.h_reverse_nine] at hHr
  have hGr := (fifteenHeadFrame% reverse_frame) G L 9 hs.admissible_G hL9
  have hFr := (fifteenHeadFrame% reverse_frame) F L 9 hs.admissible_F hL9
  have hIH := (eTwoFieldsAccepted% nongrowing_emission)
    I L 9 hs.admissible_I hL9 hs.mode_I
  rw [hs.map_IH 9 hL9,history.i_lower_nine] at hIH
  have hHG := (eTwoFieldsAccepted% nongrowing_emission)
    H L 9 hs.admissible_H hL9 hs.mode_H
  rw [hs.map_HG 9 hL9,hhl9] at hHG
  have hGF := (eTwoFieldsAccepted% nongrowing_emission)
    G L 9 hs.admissible_G hL9 hs.mode_G
  rw [hs.map_GF 9 hL9,hgl9] at hGF
  exact e_two_tenth_nongrowing_impossible (I 9) (H 9) (G 9) (F 9)
    (DecimalDigits.carry I (L-10)) (DecimalDigits.carry H (L-10))
    (DecimalDigits.carry G (L-10)) (DecimalDigits.carry F (L-10))
    (DecimalDigits.carry G (L-9)) (DecimalDigits.carry F (L-9))
    history.i_nine_lower history.i_nine_upper
    ((eTwoFieldsAccepted% port_bit) I L 10 hs.admissible_I)
    ((eTwoFieldsAccepted% port_bit) H L 10 hs.admissible_H)
    ((eTwoFieldsAccepted% port_bit) G L 10 hs.admissible_G)
    ((eTwoFieldsAccepted% port_bit) F L 10 hs.admissible_F)
    hIr hHr hGr hFr hIH hHG hGF history.positive_later_ports

theorem fifteen_e_two_head_tail_impossible
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (history : FifteenETwoHeadTailFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n) : False :=
  fifteen_e_two_tenth_impossible R K S L N M V r q j I H G F E A P C
    a b c d e f g h x y z v w n
    (refine_fifteen_e_two_tenth R K S L N M V r q j I H G F E A P C
      a b c d e f g h x y z v w n history)

#print axioms refine_fifteen_e_two_tenth
#print axioms fifteen_e_two_tenth_preserves
#print axioms fifteen_e_two_tenth_impossible
#print axioms fifteen_e_two_head_tail_impossible

end Actual196FirstGrowingFifteenETwoTenthCoupling
