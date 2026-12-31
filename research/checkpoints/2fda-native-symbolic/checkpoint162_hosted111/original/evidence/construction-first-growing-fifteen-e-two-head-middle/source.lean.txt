import P196.Actual196FirstGrowingFifteenETwoCoupling
import P196.Actual196FirstGrowingFifteenHeadEighteenNextPorts

/-!
Join the exact E2 record to the SAME head18 predecessor frame.
The original witnesses and both possible ninth source coefficients remain.
The imported frame syntax references the already attributed private utilities.
-/
namespace Actual196FirstGrowingFifteenETwoHeadMiddle

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenETwoCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem adjoining_widths (R K S L : Nat)
    (hR : 8≤R) (hRK : R+1=K) (hKS : K+1=S) (hSL : S+1=L) :
    9≤K ∧ 10≤S ∧ 11≤L := by
  exact ⟨by omega,by omega,by omega⟩

private theorem ten_middle_fields (x y g : Nat) (hy : y=10)
    (hc : (4≤x ∧ x≤7 ∧ g=0 ∧ y=x+7) ∨
      (11≤x ∧ x≤15 ∧ g=1 ∧ y=x-2)) : x=12 ∧ g=1 := by
  rcases hc with hc | hc
  · omega
  · obtain ⟨_hx0,_hx1,hg,he⟩ := hc
    have hx : x=12 := by omega
    exact ⟨hx,hg⟩

private theorem seven_low_shape (f x : Nat)
    (he : x=7+9*f) (hupper : x≤15) : f=0 ∧ x=7 := by
  have hf : f=0 := by omega
  exact ⟨hf,by simpa only [hf,Nat.mul_zero,Nat.add_zero] using he⟩

private theorem four_high_shape (h x : Nat) (hh : h<2)
    (he : x=4+9*h) (hlower : 7≤x+1) : h=1 ∧ x=13 := by
  have h1 : h=1 := by omega
  exact ⟨h1,by simpa only [h1,Nat.mul_one,Nat.reduceAdd] using he⟩

structure FifteenETwoHeadMiddleFrame
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat) : Prop where
  previous_e_two : FifteenETwoSameHistoryFrame K S L N M V
    q j I H G F E A P C a b c d e f g h
  previous_head : FifteenHeadEighteenNextFrame R K S L
    r q j I a b c d e f g h x y z v w n
  source_width : 9≤K
  middle_width : 10≤S
  target_width : 11≤L
  original_f_zero : f=0
  original_g_one : g=1
  original_h_one : h=1
  source_seven : q 7=7
  middle_seven : j 7=12
  middle_eight : j 8=13
  source_lower_eight : DecimalDigits.carry q 8=0
  middle_lower_eight : DecimalDigits.carry j 8=1
  middle_lower_nine : DecimalDigits.carry j 9=1
  source_ninth_cases : ∃ u, u<2 ∧
    DecimalDigits.carry q (K-8)=u ∧
    q 8=6+9*u ∧ DecimalDigits.carry q 9=u

theorem refine_fifteen_e_two_head_middle
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (sameE : FifteenETwoSameHistoryFrame K S L N M V
      q j I H G F E A P C a b c d e f g h)
    (head : FifteenHeadEighteenNextFrame R K S L
      r q j I a b c d e f g h x y z v w n) :
    FifteenETwoHeadMiddleFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n := by
  have hi := sameE.previous_incoming
  have hr := head.previous_ancestor
  obtain ⟨hK9,hS10,hL11⟩ := adjoining_widths R K S L
    head.ancestor_width hr.width_step hi.width_qj hi.width_ji
  have hS9 : 9≤S := Nat.le_trans (by decide : 9≤10) hS10
  have hL9 : 9≤L := Nat.le_trans (by decide : 9≤11) hL11
  have hk7 : 7<K := Nat.lt_of_lt_of_le (by decide : 7<9) hK9
  have hk8 : 8<K := Nat.lt_of_lt_of_le (by decide : 8<9) hK9
  have hs8 : 8<S := Nat.lt_of_lt_of_le (by decide : 8<9) hS9
  have hl8 : 8<L := Nat.lt_of_lt_of_le (by decide : 8<9) hL9
  obtain ⟨hj7,hg1⟩ := ten_middle_fields (j 7) (I 7) g
    sameE.i_seven hi.middle_eighth_cases
  let u := DecimalDigits.carry q (K-8)
  have hu : u<2 := Nat.lt_succ_of_le
    (DecimalDigits.carry_bounded q K hi.q_admissible.2.2.1 (K-8) (Nat.sub_le K 8))
  have hqr7 := (fifteenHeadFrame% reverse_frame) q K 7 hi.q_admissible hk7
  change SevenColumn.carry (q 7) u=DecimalDigits.carry q (K-7) at hqr7
  rw [hi.source_reverse_seven] at hqr7
  have hprev5 : SevenColumn.carry (5+9*0) f=0 := by
    have ht := hi.source_reverse_transition
    rw [head.source_six,head.original_e_zero] at ht
    exact ht
  have hem7 : 5+7=SevenColumn.lowDigit (q 7) 0+
      SevenColumn.lowDigit (5+9*0) f := by
    have he := hi.source_eighth_emission
    rw [hj7,head.original_e_zero] at he
    exact he
  have hb7 := growing_source_balance 5 7 0 (q 7) f u
    (by decide) (by decide) (by decide)
    (Nat.lt_succ_of_le (hi.q_admissible.2.2.1 7 hk7))
    hi.f_bit hu hprev5 hem7 hqr7
  obtain ⟨hf0,hq7⟩ := seven_low_shape f (q 7) hb7.1 head.source_seven_upper
  have hlq8 : DecimalDigits.carry q 8=0 := by
    change SevenColumn.carry (q 7) (DecimalDigits.carry q 7)=0
    rw [hi.source_lower_seven,head.original_e_zero]
    exact hb7.2.trans hf0
  have hlj8 : DecimalDigits.carry j 8=1 := by
    change (j 7+DecimalDigits.carry j 7)/10=1
    rw [hj7,hi.middle_lower_seven]
  have hprev7 : SevenColumn.carry (7+9*0) u=0 := by
    rw [hq7,hf0] at hqr7
    exact hqr7
  have hemq8 := (fifteenHeadFrame% growing_emission)
    q K 8 hi.q_admissible hk8 (by decide) hi.grow_q
  change nextColumns q K 8=
    SevenColumn.lowDigit (q 8) (DecimalDigits.carry q 8)+
    SevenColumn.lowDigit (q 7) u at hemq8
  rw [hi.map_qj 8 hs8,hlq8,hq7] at hemq8
  have hbound := growing_output_bounds 7 0 (j 8) (q 8) u
    (by decide) hu hprev7 hemq8
  have hemj8 := (fifteenHeadFrame% growing_emission)
    j S 8 hi.j_admissible hs8 (by decide) hi.grow_j
  change nextColumns j S 8=
    SevenColumn.lowDigit (j 8) (DecimalDigits.carry j 8)+
    SevenColumn.lowDigit (j 7) (DecimalDigits.carry j (S-8)) at hemj8
  rw [hi.map_ji 8 hl8,sameE.i_eight,hlj8,hj7,hi.middle_reverse_eight] at hemj8
  have hprev12 : SevenColumn.carry (3+9*1) h=1 := by
    have ht := hi.middle_eighth_reverse
    rw [hj7,hg1] at ht
    exact ht
  have hjr8 := (fifteenHeadFrame% reverse_frame) j S 8 hi.j_admissible hs8
  change SevenColumn.carry (j 8) (DecimalDigits.carry j (S-9))=
    DecimalDigits.carry j (S-8) at hjr8
  rw [hi.middle_reverse_eight] at hjr8
  have hjs9 : DecimalDigits.carry j (S-9)<2 := Nat.lt_succ_of_le
    (DecimalDigits.carry_bounded j S hi.j_admissible.2.2.1 (S-9) (Nat.sub_le S 9))
  have hbj8 := growing_source_balance 3 4 1 (j 8) h
    (DecimalDigits.carry j (S-9))
    (by decide) (by decide) (by decide)
    (Nat.lt_succ_of_le (hi.j_admissible.2.2.1 8 hs8))
    hi.h_bit hjs9 hprev12 hemj8 hjr8
  obtain ⟨hh1,hj8⟩ := four_high_shape h (j 8) hi.h_bit hbj8.1 hbound.1
  have hlj9 : DecimalDigits.carry j 9=1 := by
    change SevenColumn.carry (j 8) (DecimalDigits.carry j 8)=1
    rw [hlj8]
    exact hbj8.2.trans hh1
  have hqr8 := (fifteenHeadFrame% reverse_frame) q K 8 hi.q_admissible hk8
  change SevenColumn.carry (q 8) (DecimalDigits.carry q (K-9))=u at hqr8
  have hqs9 : DecimalDigits.carry q (K-9)<2 := Nat.lt_succ_of_le
    (DecimalDigits.carry_bounded q K hi.q_admissible.2.2.1 (K-9) (Nat.sub_le K 9))
  have hemq13 : 7+6=SevenColumn.lowDigit (q 8) 0+
      SevenColumn.lowDigit (7+9*0) u := by
    rw [hj8] at hemq8
    exact hemq8
  have hbq8 := growing_source_balance 7 6 0 (q 8) u
    (DecimalDigits.carry q (K-9))
    (by decide) (by decide) (by decide)
    (Nat.lt_succ_of_le (hi.q_admissible.2.2.1 8 hk8))
    hu hqs9 hprev7 hemq13 hqr8
  have hlq9 : DecimalDigits.carry q 9=u := by
    change SevenColumn.carry (q 8) (DecimalDigits.carry q 8)=u
    rw [hlq8]
    exact hbq8.2
  exact {
    previous_e_two := sameE
    previous_head := head
    source_width := hK9
    middle_width := hS10
    target_width := hL11
    original_f_zero := hf0
    original_g_one := hg1
    original_h_one := hh1
    source_seven := hq7
    middle_seven := hj7
    middle_eight := hj8
    source_lower_eight := hlq8
    middle_lower_eight := hlj8
    middle_lower_nine := hlj9
    source_ninth_cases := ⟨u,hu,rfl,hbq8.1,hlq9⟩ }

theorem fifteen_e_two_head_middle_preserves
    (R K S L N M V : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (history : FifteenETwoHeadMiddleFrame R K S L N M V
      r q j I H G F E A P C a b c d e f g h x y z v w n) :
    FifteenETwoSameHistoryFrame K S L N M V
      q j I H G F E A P C a b c d e f g h ∧
    FifteenHeadEighteenNextFrame R K S L
      r q j I a b c d e f g h x y z v w n :=
  ⟨history.previous_e_two,history.previous_head⟩

#print axioms refine_fifteen_e_two_head_middle
#print axioms fifteen_e_two_head_middle_preserves

end Actual196FirstGrowingFifteenETwoHeadMiddle
