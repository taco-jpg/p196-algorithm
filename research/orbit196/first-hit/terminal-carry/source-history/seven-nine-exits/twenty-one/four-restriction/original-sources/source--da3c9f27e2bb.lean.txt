import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenLaterTwentyOne
import P196.Actual196OriginalTwentyFourBufferObstruction
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
The SAME later exit21 with I21=4 forces an all-nine outgoing row and restricts
the following original I cell to6 or7. The reflected prefix of the identical
growing source J supplies the width bound. The I22=4 alternative would retain
E16..23=9 and its reverse zero, contradicting the existing original-time buffer
obstruction. The entire previous actual result is retained first. All I21=5/6,
earlier E departures, and the I22=6/7 continuations remain explicit.
Existing tracked growth, reflection, contact13 and original-time transport
retain their full prior credit. No earlier GrowingLow is assumed.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196OneGrowthFirstHitNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "twentyOneFourEntry%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunEntry ++ n.getId)))

private theorem nine_chain_tail
    (f e bg bf be : Nat)
    (hbfBound : bf<2)
    (rg : SevenColumn.carry 9 bg=0)
    (rf : SevenColumn.carry f bf=1)
    (re : SevenColumn.carry e be=0)
    (gf : f=SevenColumn.lowDigit 9 1+SevenColumn.lowDigit 9 bg)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    f=9 ∧ e=9 ∧ bg=0 ∧ bf=1 ∧ be=0 := by
  have hbg : bg=0 := by
    unfold SevenColumn.carry at rg
    omega
  have hf : f=9 := by
    simpa only [hbg,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using gf
  have hbf : bf=1 := by
    rw [hf] at rf
    unfold SevenColumn.carry at rf
    omega
  have he : e=9 := by
    simpa only [hf,hbf,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using fe
  have hbe : be=0 := by
    rw [he] at re
    unfold SevenColumn.carry at re
    omega
  exact ⟨hf,he,hbg,hbf,hbe⟩

private theorem four_row
    (h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=1)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit 4 1+SevenColumn.lowDigit 4 bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    h=9 ∧ g=9 ∧ f=9 ∧ e=9 ∧ bi=0 ∧ bh=1 ∧ bg=0 ∧ bf=1 ∧ be=0 := by
  have hm : (4+bi)%10=4+bi := Nat.mod_eq_of_lt (by omega)
  have hh : h=9+bi := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hm] at ih
    omega
  have hbi0 : bi=0 := by
    by_cases hz : bi=0
    · exact hz
    have hbi1 : bi=1 := by omega
    have hh10 : h=10 := by omega
    have hmH : (10+bh)%10=bh := by omega
    have hgSmall : g=bh := by
      simpa only [hh10,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hmH,
        Nat.zero_add] using hg
    have hmG1 : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
    have hmGB : (g+bg)%10=g+bg := Nat.mod_eq_of_lt (by omega)
    have hfSmall : f=2*g+1+bg := by
      simp only [SevenColumn.lowDigit,hmG1,hmGB] at gf
      omega
    have hfl : 9≤f := by
      unfold SevenColumn.carry at rf
      omega
    omega
  have hh9 : h=9 := by omega
  have hbh1 : bh=1 := by
    rw [hh9] at rh
    unfold SevenColumn.carry at rh
    omega
  have hg9 : g=9 := by
    simpa only [hh9,hbh1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hg
  have tail := nine_chain_tail f e bg bf be hbf
    (by simpa only [hg9] using rg) rf re
    (by simpa only [hg9] using gf) fe
  exact ⟨hh9,hg9,tail.1,tail.2.1,hbi0,hbh1,tail.2.2.1,tail.2.2.2.1,tail.2.2.2.2⟩

private theorem following_choices
    (i h g f e bi bh bg bf be : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=0)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=1)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    (i=4 ∨ i=6 ∨ i=7) ∧
    (i=4 → h=9 ∧ g=9 ∧ f=9 ∧ e=9 ∧
      bi=1 ∧ bh=1 ∧ bg=0 ∧ bf=1 ∧ be=0) ∧
    (i=7 → h=14 ∧ g=9 ∧ f=9 ∧ e=9 ∧
      bi=0 ∧ bh=1 ∧ bg=0 ∧ bf=1 ∧ be=0) := by
  have hi9 : i≤9 := by
    unfold SevenColumn.carry at ri
    omega
  have he9 : e≤9 := by
    unfold SevenColumn.carry at re
    omega
  have hqi0 : SevenColumn.carry i 0=0 := by
    unfold SevenColumn.carry
    omega
  have di0 := (sixteenSixWidth% digit_balance) i 0
  have dib := (sixteenSixWidth% digit_balance) i bi
  rw [hqi0] at di0
  rw [ri] at dib
  have hshape : h=2*i+bi := by omega
  have hh9 : 9≤h := by
    unfold SevenColumn.carry at rh
    omega
  have hh19 : h≤19 := by omega
  have hg9 : g≤9 := by
    unfold SevenColumn.carry at rg
    omega
  have hfl : 9≤f := by
    unfold SevenColumn.carry at rf
    omega
  have hlinear : h≠9 → g+20=2*h+bh := by
    intro hn
    have hqh0 : SevenColumn.carry h 0=1 := by
      unfold SevenColumn.carry
      omega
    have dh0 := (sixteenSixWidth% digit_balance) h 0
    have dhb := (sixteenSixWidth% digit_balance) h bh
    rw [hqh0] at dh0
    rw [rh] at dhb
    omega
  have fgLinear : g≠9 → f=2*g+1+bg := by
    intro hn
    have hqg1 : SevenColumn.carry g 1=0 := by
      unfold SevenColumn.carry
      omega
    have dg1 := (sixteenSixWidth% digit_balance) g 1
    have dgb := (sixteenSixWidth% digit_balance) g bg
    rw [hqg1] at dg1
    rw [rg] at dgb
    omega
  have feLinear : f≠9 → f≤19 → e+20=2*f+bf := by
    intro hn hf19
    have hqf0 : SevenColumn.carry f 0=1 := by
      unfold SevenColumn.carry
      omega
    have df0 := (sixteenSixWidth% digit_balance) f 0
    have dfb := (sixteenSixWidth% digit_balance) f bf
    rw [hqf0] at df0
    rw [rf] at dfb
    omega
  have choices : i=4 ∨ i=6 ∨ i=7 := by
    by_cases hh : h=9
    · omega
    have hl := hlinear hh
    by_cases hgN : g=9
    · omega
    have hfShape := fgLinear hgN
    have hf19 : f≤19 := by omega
    by_cases hfN : f=9
    · omega
    have heShape := feLinear hfN hf19
    omega
  refine ⟨choices,?_,?_⟩
  · intro hi4
    have hbi1 : bi=1 := by omega
    have hh : h=9 := by omega
    have hbh1 : bh=1 := by
      rw [hh] at rh
      unfold SevenColumn.carry at rh
      omega
    have hgN : g=9 := by
      simpa only [hh,hbh1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hg
    have tail := nine_chain_tail f e bg bf be hbf
      (by simpa only [hgN] using rg) rf re
      (by simpa only [hgN] using gf) fe
    exact ⟨hh,hgN,tail.1,tail.2.1,hbi1,hbh1,
      tail.2.2.1,tail.2.2.2.1,tail.2.2.2.2⟩
  · intro hi7
    have hhNot : h≠9 := by omega
    have hl := hlinear hhNot
    have hbi0 : bi=0 := by omega
    have hh : h=14 := by omega
    have hbh1 : bh=1 := by
      by_cases hb : bh=1
      · exact hb
      have hb0 : bh=0 := by omega
      have hg8 : g=8 := by omega
      have hgn : g≠9 := by omega
      have hfs := fgLinear hgn
      have hfn : f≠9 := by omega
      have hf19 : f≤19 := by omega
      have hes := feLinear hfn hf19
      omega
    have hgN : g=9 := by omega
    have tail := nine_chain_tail f e bg bf be hbf
      (by simpa only [hgN] using rg) rf re
      (by simpa only [hgN] using gf) fe
    exact ⟨hh,hgN,tail.1,tail.2.1,hbi0,hbh1,
      tail.2.2.1,tail.2.2.2.1,tail.2.2.2.2⟩

private theorem high_reverse_small_output
    (i h g f e bi bh bg bf be : Nat)
    (hi11 : i≤11) (hbi : bi<2) (hbh : bh<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=1)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=1)
    (re : SevenColumn.carry e be=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f bf) :
    i=9 ∧ h=9 ∧ g=9 ∧ f=9 ∧ e=9 ∧ be=0 := by
  have hi9 : 9≤i := by
    unfold SevenColumn.carry at ri
    omega
  have hh9 : 9≤h := by
    unfold SevenColumn.carry at rh
    omega
  have hi : i=9 := by
    by_cases hn : i=9
    · exact hn
    have hqi0 : SevenColumn.carry i 0=1 := by
      unfold SevenColumn.carry
      omega
    have di0 := (sixteenSixWidth% digit_balance) i 0
    have dib := (sixteenSixWidth% digit_balance) i bi
    rw [hqi0] at di0
    rw [ri] at dib
    omega
  have hbi1 : bi=1 := by
    rw [hi] at ri
    unfold SevenColumn.carry at ri
    omega
  have hh : h=9 := by
    simpa only [hi,hbi1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using ih
  have hbh1 : bh=1 := by
    rw [hh] at rh
    unfold SevenColumn.carry at rh
    omega
  have hgN : g=9 := by
    simpa only [hh,hbh1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hg
  have tail := nine_chain_tail f e bg bf be hbf
    (by simpa only [hgN] using rg) rf re
    (by simpa only [hgN] using gf) fe
  exact ⟨hi,hh,hgN,tail.1,tail.2.1,tail.2.2.2.2⟩


private theorem same_four_following
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=7) (he17 : E 17=9) (he18 : E 18=9)
    (he19 : E 19=9) (he20 : E 20=9) (hi21 : I 21=4) :
    25<L ∧ H 21=9 ∧ G 21=9 ∧ F 21=9 ∧ E 21=9 ∧
    DecimalDigits.carry I (L-22)=0 ∧ DecimalDigits.carry H (L-22)=1 ∧
    DecimalDigits.carry G (L-22)=0 ∧ DecimalDigits.carry F (L-22)=1 ∧
    DecimalDigits.carry E (L-22)=0 ∧
    (I 22=4 ∨ I 22=6 ∨ I 22=7) ∧
    (I 22=4 → E 22=9 ∧ E 23=9 ∧ DecimalDigits.carry E (L-24)=0) ∧
    (I 22=7 →
      H 22=14 ∧ G 22=9 ∧ F 22=9 ∧ E 22=9 ∧
      DecimalDigits.carry I (L-23)=0 ∧ DecimalDigits.carry H (L-23)=1 ∧
      DecimalDigits.carry G (L-23)=0 ∧ DecimalDigits.carry F (L-23)=1 ∧
      DecimalDigits.carry E (L-23)=0) := by
  have exit := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunExit.refine_sixteen_thirteen_seven_nine_run_exit
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  obtain ⟨k,hk21,hkL,_hodd,_hchoices,hIl21,hHl21,hGl21,hFl21,
    _hIR21,hHR21,hGR21,hFR21,hER21,run⟩ :=
    exit.2 hi17 he17 he18 he19 he20
  have hk : k=21 := by
    by_cases heq : k=21
    · exact heq
    have hnine := (run 21 (by decide) (by omega)).1
    omega
  subst k
  have h22L : 22<L := by omega
  have h21L : 21<L := by omega
  have hi20 : I 20=9 := (run 20 (by decide) (by decide)).1
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
  have hHr21 := (eThreeSevenFolded% reverse_frame) H L 21
    base.admissible_H h21L
  simp only [Nat.reduceAdd] at hHr21
  rw [hHR21] at hHr21
  have hGr21 := (eThreeSevenFolded% reverse_frame) G L 21
    base.admissible_G h21L
  simp only [Nat.reduceAdd] at hGr21
  rw [hGR21] at hGr21
  have hFr21 := (eThreeSevenFolded% reverse_frame) F L 21
    base.admissible_F h21L
  simp only [Nat.reduceAdd] at hFr21
  rw [hFR21] at hFr21
  have hEr21 := (eThreeSevenFolded% reverse_frame) E L 21
    base.admissible_E h21L
  simp only [Nat.reduceAdd] at hEr21
  rw [hER21] at hEr21
  have hIH21 := (eThreeSevenFolded% nongrowing_emission) I L 21
    base.admissible_I h21L base.mode_I
  simp only [Nat.reduceAdd] at hIH21
  rw [base.map_IH 21 h21L,hIl21] at hIH21
  have hHG21 := (eThreeSevenFolded% nongrowing_emission) H L 21
    base.admissible_H h21L base.mode_H
  simp only [Nat.reduceAdd] at hHG21
  rw [base.map_HG 21 h21L,hHl21] at hHG21
  have hGF21 := (eThreeSevenFolded% nongrowing_emission) G L 21
    base.admissible_G h21L base.mode_G
  simp only [Nat.reduceAdd] at hGF21
  rw [base.map_GF 21 h21L,hGl21] at hGF21
  have hFE21 := (eThreeSevenFolded% nongrowing_emission) F L 21
    base.admissible_F h21L base.mode_F
  simp only [Nat.reduceAdd] at hFE21
  rw [base.map_FE 21 h21L,hFl21] at hFE21
  rw [hi21] at hIH21
  obtain ⟨hh21,hg21,hf21,he21,hIR22,hHR22,hGR22,hFR22,hER22⟩ :=
    four_row (H 21) (G 21) (F 21) (E 21)
      (DecimalDigits.carry I (L-22)) (DecimalDigits.carry H (L-22))
      (DecimalDigits.carry G (L-22)) (DecimalDigits.carry F (L-22))
      (DecimalDigits.carry E (L-22))
      ((eThreeSevenFolded% port_bit) I L 22 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 22 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 22 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 22 base.admissible_F)
      hHr21 hGr21 hFr21 hEr21 hIH21 hHG21 hGF21 hFE21
  have hIl22 : DecimalDigits.carry I 22=0 := by
    change SevenColumn.carry (I 21) (DecimalDigits.carry I 21)=0
    rw [hi21,hIl21]
    decide +kernel
  have hHl22 : DecimalDigits.carry H 22=0 := by
    change SevenColumn.carry (H 21) (DecimalDigits.carry H 21)=0
    rw [hh21,hHl21]
    decide +kernel
  have hGl22 : DecimalDigits.carry G 22=1 := by
    change SevenColumn.carry (G 21) (DecimalDigits.carry G 21)=1
    rw [hg21,hGl21]
    decide +kernel
  have hFl22 : DecimalDigits.carry F 22=0 := by
    change SevenColumn.carry (F 21) (DecimalDigits.carry F 21)=0
    rw [hf21,hFl21]
    decide +kernel
  have hIr22 := (eThreeSevenFolded% reverse_frame) I L 22
    base.admissible_I h22L
  simp only [Nat.reduceAdd] at hIr22
  rw [hIR22] at hIr22
  have hHr22 := (eThreeSevenFolded% reverse_frame) H L 22
    base.admissible_H h22L
  simp only [Nat.reduceAdd] at hHr22
  rw [hHR22] at hHr22
  have hGr22 := (eThreeSevenFolded% reverse_frame) G L 22
    base.admissible_G h22L
  simp only [Nat.reduceAdd] at hGr22
  rw [hGR22] at hGr22
  have hFr22 := (eThreeSevenFolded% reverse_frame) F L 22
    base.admissible_F h22L
  simp only [Nat.reduceAdd] at hFr22
  rw [hFR22] at hFr22
  have hEr22 := (eThreeSevenFolded% reverse_frame) E L 22
    base.admissible_E h22L
  simp only [Nat.reduceAdd] at hEr22
  rw [hER22] at hEr22
  have hIH22 := (eThreeSevenFolded% nongrowing_emission) I L 22
    base.admissible_I h22L base.mode_I
  simp only [Nat.reduceAdd] at hIH22
  rw [base.map_IH 22 h22L,hIl22] at hIH22
  have hHG22 := (eThreeSevenFolded% nongrowing_emission) H L 22
    base.admissible_H h22L base.mode_H
  simp only [Nat.reduceAdd] at hHG22
  rw [base.map_HG 22 h22L,hHl22] at hHG22
  have hGF22 := (eThreeSevenFolded% nongrowing_emission) G L 22
    base.admissible_G h22L base.mode_G
  simp only [Nat.reduceAdd] at hGF22
  rw [base.map_GF 22 h22L,hGl22] at hGF22
  have hFE22 := (eThreeSevenFolded% nongrowing_emission) F L 22
    base.admissible_F h22L base.mode_F
  simp only [Nat.reduceAdd] at hFE22
  rw [base.map_FE 22 h22L,hFl22] at hFE22
  obtain ⟨choices,caseFour,caseSeven⟩ :=
    following_choices (I 22) (H 22) (G 22) (F 22) (E 22)
      (DecimalDigits.carry I (L-23)) (DecimalDigits.carry H (L-23))
      (DecimalDigits.carry G (L-23)) (DecimalDigits.carry F (L-23))
      (DecimalDigits.carry E (L-23))
      ((eThreeSevenFolded% port_bit) I L 23 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 23 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 23 base.admissible_G)
      ((eThreeSevenFolded% port_bit) F L 23 base.admissible_F)
      hIr22 hHr22 hGr22 hFr22 hEr22 hIH22 hHG22 hGF22 hFE22
  have earlier := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation.refine_sixteen_thirteen_seven_nine_continuation
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  obtain ⟨hi18,_hHR18,_hGR18,_hFR18,_hER18,later⟩ := earlier.2 hi17 he17
  have hi19 : I 19=13 := (later he18).2.2.2.2.2.2.2.2
  obtain ⟨_h20S,hj19,hjl20⟩ := (twentyOneFourEntry% same_seven_incoming_eight_base)
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16 hi17 hi18 hi19
  have hSL := incoming.width_ji
  have h21S : 21<S := by omega
  obtain ⟨hj20,hjl21⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 20 8 1 (DecimalDigits.carry j (S-19)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible)
    hj19 hjl20 hi20
  obtain ⟨hj21,hjl22⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 21 1 3 (DecimalDigits.carry j (S-20)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) h21S (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 20 incoming.j_admissible)
    hj20 hjl21 hi21
  have hj0 : j 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) incoming.original_j_prefix
  have hj1 : j 1=2 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) incoming.original_j_prefix
  have hj2 : j 2=4 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) incoming.original_j_prefix
  have hjbit := (eThreeSevenFolded% port_bit) j S 21 incoming.j_admissible
  have mirror := incoming.j_admissible.2.2.2.1 21 h21S
  have hne22 : S≠22 := by
    intro hs
    have hm := mirror
    simp only [hs,Nat.reduceSub] at hm
    omega
  have hne23 : S≠23 := by
    intro hs
    have hm := mirror
    simp only [hs,Nat.reduceSub] at hm
    omega
  have hne24 : S≠24 := by
    intro hs
    have hm := mirror
    simp only [hs,Nat.reduceSub] at hm
    omega
  have h24S : 24<S := by omega
  have h25L : 25<L := by omega
  refine ⟨h25L,hh21,hg21,hf21,he21,hIR22,hHR22,hGR22,hFR22,hER22,
    choices,?_,caseSeven⟩
  intro hi22
  obtain ⟨hh22,hg22,hf22,he22,hIR23,hHR23,hGR23,hFR23,hER23⟩ := caseFour hi22
  have h23L : 23<L := by omega
  obtain ⟨hj22,hjl23⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 22 3 1 (DecimalDigits.carry j (S-21)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 21 incoming.j_admissible)
    hj21 hjl22 hi22
  have hjr22 := (eThreeSevenFolded% reverse_frame) j S 22
    incoming.j_admissible (by omega)
  simp only [Nat.reduceAdd] at hjr22
  rw [hj22] at hjr22
  have hJI23 := (eThreeSevenFolded% growing_emission) j S 23
    incoming.j_admissible (by omega) (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI23
  rw [incoming.map_ji 23 h23L,hjl23,hj22] at hJI23
  have hbound := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    1 (DecimalDigits.carry j (S-22)) (I 23) (j 23)
    (DecimalDigits.carry j (S-23))
    ((eThreeSevenFolded% port_bit) j S 22 incoming.j_admissible)
    ((eThreeSevenFolded% port_bit) j S 23 incoming.j_admissible)
    hjr22 hJI23
  have hi23bound : I 23≤11 := by simpa only [Nat.reduceAdd] using hbound.2
  have hIl23 : DecimalDigits.carry I 23=0 := by
    change SevenColumn.carry (I 22) (DecimalDigits.carry I 22)=0
    rw [hi22,hIl22]
    decide +kernel
  have hHl23 : DecimalDigits.carry H 23=0 := by
    change SevenColumn.carry (H 22) (DecimalDigits.carry H 22)=0
    rw [hh22,hHl22]
    decide +kernel
  have hGl23 : DecimalDigits.carry G 23=1 := by
    change SevenColumn.carry (G 22) (DecimalDigits.carry G 22)=1
    rw [hg22,hGl22]
    decide +kernel
  have hFl23 : DecimalDigits.carry F 23=0 := by
    change SevenColumn.carry (F 22) (DecimalDigits.carry F 22)=0
    rw [hf22,hFl22]
    decide +kernel
  have hIr23 := (eThreeSevenFolded% reverse_frame) I L 23
    base.admissible_I h23L
  simp only [Nat.reduceAdd] at hIr23
  rw [hIR23] at hIr23
  have hHr23 := (eThreeSevenFolded% reverse_frame) H L 23
    base.admissible_H h23L
  simp only [Nat.reduceAdd] at hHr23
  rw [hHR23] at hHr23
  have hGr23 := (eThreeSevenFolded% reverse_frame) G L 23
    base.admissible_G h23L
  simp only [Nat.reduceAdd] at hGr23
  rw [hGR23] at hGr23
  have hFr23 := (eThreeSevenFolded% reverse_frame) F L 23
    base.admissible_F h23L
  simp only [Nat.reduceAdd] at hFr23
  rw [hFR23] at hFr23
  have hEr23 := (eThreeSevenFolded% reverse_frame) E L 23
    base.admissible_E h23L
  simp only [Nat.reduceAdd] at hEr23
  rw [hER23] at hEr23
  have hIH23 := (eThreeSevenFolded% nongrowing_emission) I L 23
    base.admissible_I h23L base.mode_I
  simp only [Nat.reduceAdd] at hIH23
  rw [base.map_IH 23 h23L,hIl23] at hIH23
  have hHG23 := (eThreeSevenFolded% nongrowing_emission) H L 23
    base.admissible_H h23L base.mode_H
  simp only [Nat.reduceAdd] at hHG23
  rw [base.map_HG 23 h23L,hHl23] at hHG23
  have hGF23 := (eThreeSevenFolded% nongrowing_emission) G L 23
    base.admissible_G h23L base.mode_G
  simp only [Nat.reduceAdd] at hGF23
  rw [base.map_GF 23 h23L,hGl23] at hGF23
  have hFE23 := (eThreeSevenFolded% nongrowing_emission) F L 23
    base.admissible_F h23L base.mode_F
  simp only [Nat.reduceAdd] at hFE23
  rw [base.map_FE 23 h23L,hFl23] at hFE23
  obtain ⟨_hi23,_hh23,_hg23,_hf23,he23,hER24⟩ :=
    high_reverse_small_output (I 23) (H 23) (G 23) (F 23) (E 23)
      (DecimalDigits.carry I (L-24)) (DecimalDigits.carry H (L-24))
      (DecimalDigits.carry G (L-24)) (DecimalDigits.carry F (L-24))
      (DecimalDigits.carry E (L-24)) hi23bound
      ((eThreeSevenFolded% port_bit) I L 24 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 24 base.admissible_H)
      ((eThreeSevenFolded% port_bit) F L 24 base.admissible_F)
      hIr23 hHr23 hGr23 hFr23 hEr23 hIH23 hHG23 hGF23 hFE23
  exact ⟨he22,he23,hER24⟩

theorem original_sixteen_thirteen_seven_twenty_one_four_restriction
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : Actual196C2BOneJZeroFirstGrowingEighthActual.FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13) :
(((((((((    ((((((((
   (
(
FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    (columnSum i L 17=7 ∨ columnSum i L 17=8 ∨ columnSum i L 17=9) ∧
    (columnSum i L 17=8 →
      columnSum h L 17=17 ∧ columnSum g L 17=14 ∧
      columnSum f L 17=9 ∧ columnSum e L 17=9 ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      columnSum i L 18=4 ∧ columnSum h L 18=9 ∧
      columnSum g L 18=9 ∧ columnSum f L 18=9 ∧ columnSum e L 18=9 ∧
      DecimalDigits.carry (columnSum i L) (L-19)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-19)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-19)=0)
    ) ∧
    (columnSum i L 17=7 →
      columnSum h L 17=15 ∧ columnSum g L 17=10+DecimalDigits.carry (columnSum h L) (L-18) ∧
      columnSum f L 17=1+2*DecimalDigits.carry (columnSum h L) (L-18)+DecimalDigits.carry (columnSum g L) (L-18) ∧
      columnSum e L 17=3+4*DecimalDigits.carry (columnSum h L) (L-18)+2*DecimalDigits.carry (columnSum g L) (L-18)+
        DecimalDigits.carry (columnSum f L) (L-18) ∧
      DecimalDigits.carry (columnSum i L) (L-18)=0 ∧ columnSum i L 18≤9 ∧
      (DecimalDigits.carry (columnSum h L) (L-18)=1 → DecimalDigits.carry (columnSum g L) (L-18)=1 →
        DecimalDigits.carry (columnSum f L) (L-18)=0 ∧ DecimalDigits.carry (columnSum e L) (L-18)=0))
    ) ∧
    (columnSum i L 17=7 → DecimalDigits.carry (columnSum h L) (L-18)=1 →
      DecimalDigits.carry (columnSum g L) (L-18)=1 → columnSum i L 18=7)
    ) ∧
    (columnSum i L 17=7 → columnSum i L 18≤7)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum i L 18=7 ∧ DecimalDigits.carry (columnSum h L) (L-18)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-18)=1 ∧ DecimalDigits.carry (columnSum f L) (L-18)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-18)=0 ∧
      (columnSum e L 18=9 →
        columnSum h L 18=15 ∧ columnSum g L 18=11 ∧ columnSum f L 18=4 ∧
        DecimalDigits.carry (columnSum i L) (L-19)=1 ∧ DecimalDigits.carry (columnSum h L) (L-19)=0 ∧
        DecimalDigits.carry (columnSum g L) (L-19)=1 ∧ DecimalDigits.carry (columnSum f L) (L-19)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-19)=0 ∧ columnSum i L 19=13))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      21<L ∧ columnSum i L 20=9 ∧ columnSum h L 20=9 ∧ columnSum g L 20=9 ∧ columnSum f L 20=9 ∧
      DecimalDigits.carry (columnSum i L) (L-21)=0 ∧ DecimalDigits.carry (columnSum h L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-21)=0 ∧ DecimalDigits.carry (columnSum f L) (L-21)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-21)=0)) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      (columnSum i L 21=4 ∨ columnSum i L 21=5 ∨ columnSum i L 21=6 ∨ columnSum i L 21=9) ∧
      (columnSum e L 21=9 →
        (columnSum i L 21=4 ∧ columnSum h L 21=9 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=5 ∧ columnSum h L 21=12 ∧ columnSum g L 21=4 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=1 ∧ DecimalDigits.carry (columnSum h L) (L-22)=0 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=6 ∧ columnSum h L 21=13 ∧ columnSum g L 21=6 ∧ columnSum f L 21=14 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=0 ∧ DecimalDigits.carry (columnSum g L) (L-22)=1 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=6 ∧ columnSum h L 21=14 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=1 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0) ∨
        (columnSum i L 21=9 ∧ columnSum h L 21=9 ∧ columnSum g L 21=9 ∧ columnSum f L 21=9 ∧ DecimalDigits.carry (columnSum i L) (L-22)=0 ∧ DecimalDigits.carry (columnSum h L) (L-22)=1 ∧ DecimalDigits.carry (columnSum g L) (L-22)=0 ∧ DecimalDigits.carry (columnSum f L) (L-22)=1 ∧ DecimalDigits.carry (columnSum e L) (L-22)=0)))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∀ k, 21≤k → k+1<L →
        (∀ m, 20≤m → m<k → columnSum i L m=9) → columnSum i L k≠9 →
        k%2=1 ∧ (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧ (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧ DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧ DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧ DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧ DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧ columnSum f L m=9 ∧ columnSum e L m=9))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧
          columnSum g L m=9 ∧ columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23≤1))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23≤1) ∧
        (k=23 → columnSum i L 23=5 → columnSum i L 24=9 →
          columnSum e L 23=0 ∧ columnSum e L 24=9 ∧
          columnSum h L 24=9 ∧ columnSum g L 24=9 ∧ columnSum f L 24=9 ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23≤1) ∧
        (k=23 → columnSum i L 23=5 → columnSum i L 24=9 →
          columnSum e L 23=0 ∧ columnSum e L 24=9 ∧
          columnSum h L 24=9 ∧ columnSum g L 24=9 ∧ columnSum f L 24=9 ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=0))) ∧
    (columnSum i L 17=7 → columnSum e L 17=9 →
      columnSum e L 18=9 → columnSum e L 19=9 → columnSum e L 20=9 →
      ∃ k, 21≤k ∧ k+1<L ∧ k%2=1 ∧
        (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
        DecimalDigits.carry (columnSum i L) k=1 ∧
        DecimalDigits.carry (columnSum h L) k=0 ∧
        DecimalDigits.carry (columnSum g L) k=1 ∧
        DecimalDigits.carry (columnSum f L) k=0 ∧
        DecimalDigits.carry (columnSum i L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
        (∀ m, 20≤m → m<k →
          columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
          columnSum f L m=9 ∧ columnSum e L m=9) ∧
        (k=21 ∨ k=23) ∧
        (k=23 → columnSum e L 23=9 → columnSum e L 24=0) ∧
        (k=23 → columnSum e L 23≠9) ∧
        (k=23 → (columnSum i L 23=5 ∧ columnSum h L 23=12 ∧
            (columnSum g L 23=4 ∨ columnSum g L 23=5) ∧
            10≤columnSum f L 23 ∧ columnSum f L 23≤12 ∧
            columnSum e L 23≤5 ∧ DecimalDigits.carry (columnSum i L) (L-24)=1) ∨
          (columnSum i L 23=6 ∧ columnSum h L 23=13 ∧ columnSum g L 23=6 ∧
            13≤columnSum f L 23 ∧ columnSum f L 23≤14 ∧
            6≤columnSum e L 23 ∧ columnSum e L 23≤8 ∧
            DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
            DecimalDigits.carry (columnSum h L) (L-24)=0)) ∧
        (k=23 → columnSum i L 23=5 →
          (columnSum i L 24=9 ∨ columnSum i L 24=12 ∨ columnSum i L 24=13 ∨ columnSum i L 24=14) ∧
          (columnSum i L 24=14 → DecimalDigits.carry (columnSum i L) (L-25)=0) ∧
          columnSum e L 23≤2 ∧ (columnSum e L 23=2 → columnSum i L 24=9)) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=2 →
          columnSum i L 24=9 ∧ columnSum h L 24=9 ∧
          columnSum g L 24=0 ∧ columnSum f L 24=0 ∧ columnSum e L 24=1 ∧
          (columnSum i L 25=9 ∨ columnSum i L 25=14 ∨ columnSum i L 25=15) ∧
          (columnSum i L 25=15 → DecimalDigits.carry (columnSum i L) (L-26)=0) ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23≤1) ∧
        (k=23 → columnSum i L 23=5 → columnSum i L 24=9 →
          columnSum e L 23=0 ∧ columnSum e L 24=9 ∧
          columnSum h L 24=9 ∧ columnSum g L 24=9 ∧ columnSum f L 24=9 ∧
          DecimalDigits.carry (columnSum i L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum h L) (L-25)=0 ∧
          DecimalDigits.carry (columnSum g L) (L-25)=1 ∧
          DecimalDigits.carry (columnSum f L) (L-25)=0) ∧
        (k=23 → columnSum i L 23=5 → columnSum e L 23=0) ∧
        k=21)) ∧
    (columnSum i L 17=7 →
      columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      columnSum i L 21=4 →
      25<L ∧
      columnSum h L 21=9 ∧ columnSum g L 21=9 ∧
      columnSum f L 21=9 ∧ columnSum e L 21=9 ∧
      DecimalDigits.carry (columnSum i L) (L-22)=0 ∧
      DecimalDigits.carry (columnSum h L) (L-22)=1 ∧
      DecimalDigits.carry (columnSum g L) (L-22)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-22)=1 ∧
      DecimalDigits.carry (columnSum e L) (L-22)=0 ∧
      (columnSum i L 22=6 ∨ columnSum i L 22=7) ∧
      (columnSum i L 22=7 →
        columnSum h L 22=14 ∧ columnSum g L 22=9 ∧
        columnSum f L 22=9 ∧ columnSum e L 22=9 ∧
        DecimalDigits.carry (columnSum i L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-23)=1 ∧
        DecimalDigits.carry (columnSum g L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-23)=1 ∧
        DecimalDigits.carry (columnSum e L) (L-23)=0)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenLaterTwentyOne.original_sixteen_thirteen_seven_later_twenty_one
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20 hi21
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
  obtain ⟨hwide,hh21,hg21,hf21,he21,hIR22,hHR22,hGR22,hFR22,hER22,
    choices,caseFour,caseSeven⟩ := same_four_following
    R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13 hi16
    hi17 he17 he18 he19 he20 hi21
  have he16 : columnSum e L 16=9 := by
    have first :=
      Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact.refine_fourteen_ten_nine_run_twelve_contact
        R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
    obtain ⟨_kept,_hi14,_hj14,_hh14,_hg14,_hf14,_he14,
      _hi15,_hh15,_hg15,_hf15,_he15,
      _hir16,_hhr16,_hgr16,_hfr16,_her16,_h16L,_choices,
      k0,hk016,_hk0L,_values0,_il0,_hl0,_gl0,_fl0,
      _ir0,_hr0,_gr0,_fr0,_er0,run0,_even0,contact13,_contact14,_contact12⟩ := first
    have hfirst : k0=16 := by
      by_cases heq : k0=16
      · exact heq
      · have hnine := (run0 16 (by decide) (by omega)).1
        omega
    subst k0
    exact (contact13 hi16).2.2.2.1
  have notFour : columnSum i L 22≠4 := by
    intro hi22
    obtain ⟨he22,he23,hER24⟩ := caseFour hi22
    have interval : ∀ m, 16≤m → m<24 → columnSum e L m=9 := by
      intro m hm hm24
      by_cases h16 : m=16
      · simpa only [h16] using he16
      by_cases h17 : m=17
      · simpa only [h17] using he17
      by_cases h18 : m=18
      · simpa only [h18] using he18
      by_cases h19 : m=19
      · simpa only [h19] using he19
      by_cases h20 : m=20
      · simpa only [h20] using he20
      by_cases h21 : m=21
      · simpa only [h21] using he21
      by_cases h22 : m=22
      · simpa only [h22] using he22
      have h23 : m=23 := by omega
      simpa only [h23] using he23
    exact Actual196OriginalTwentyFourBufferObstruction.original_twenty_four_nine_buffer_impossible
      tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
      segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hwide interval hER24
  have remaining : columnSum i L 22=6 ∨ columnSum i L 22=7 := by omega
  exact ⟨hwide,hh21,hg21,hf21,he21,hIR22,hHR22,hGR22,hFR22,hER22,
    remaining,caseSeven⟩

#print axioms original_sixteen_thirteen_seven_twenty_one_four_restriction

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourRestriction
