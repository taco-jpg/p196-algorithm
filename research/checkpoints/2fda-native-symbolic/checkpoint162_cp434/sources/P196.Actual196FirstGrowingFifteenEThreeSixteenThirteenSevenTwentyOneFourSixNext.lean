import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixRestriction
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext
import P196.CapActualFirstHitNineRunTwentyTwoEightContactRestriction
import P196.CapActualFirstHitNineRunTwentyTwoEightFourteenExclusion

/-!
The SAME later k21/I21=4 history retains its original I22=6 and E22<=8 result.
The actual growing J-to-I map bounds I23 between2 and13. E22=6 forces I23=10.
E22=8 retains I23=9,12,13; in the13 case, the original middle-weight and
seventeen callbacks leave the exact H/G/F/E rows6/14/8/18 or6/14/9/9,
with their distinct actual reverse ports. The source-nine row is retained.
The entire previous actual result, all original maps, modes, widths and time
join remain first. Tracked growth, digit balancing, the earlier scalar choice
lemma and both original-time obstructions retain their existing proof credit.
No shifted FirstHit, earlier GrowingLow, fresh occurrence or whole-arm claim.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixNext

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneGrowingHighReturnOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open CapActualFirstHitFirstFamilyZeroSixthLink
open CapActualFirstHitNineRunLengthBound CapActualFirstHitNineRunWidthBudget
open Actual196C2BOneJZeroPositiveBoundaryCoupling Actual196C2BOneSameCOriginalSuccessor
open CapActualFirstHitNineRunTopExitObstruction
open CapActualFirstHitNineRunFortyExitObstruction
open CapActualFirstHitNineRunThirtyEightExitObstruction
open CapActualFirstHitNineRunThirtyFourExitObstruction
open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open CapActualFirstHitNineRunTwentyFourContactObstruction
open CapActualFirstHitNineRunTwentyFourExitObstruction
open Actual196OneGrowthFirstHitPreimage
open CapActualFirstHitNineRunTwentyTwoContactMode
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196OneGrowthFirstHitNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fourSixNextChoices%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeFiveNext ++ n.getId)))

macro "fourSixMiddlePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoEightContactRestriction
    (`CapActualFirstHitNineRunTwentyTwoEightContactRestriction ++ n.getId)))

macro "fourSixSeventeenPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoEightFourteenExclusion
    (`CapActualFirstHitNineRunTwentyTwoEightFourteenExclusion ++ n.getId)))

private theorem six_column_row
    (h g f e ai ah ag af : Nat)
    (hai : ai<2) (hah : ah<2) (hag : ag<2) (haf : af<2)
    (he : e≤8)
    (ih : h=SevenColumn.lowDigit 6 0+SevenColumn.lowDigit 6 ai)
    (hgEq : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h ah)
    (hfEq : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g ag)
    (heEq : e=SevenColumn.lowDigit f 0+SevenColumn.lowDigit f af) :
    h=12+ai ∧ g=4+2*ai+ah ∧ f=9+4*ai+2*ah+ag ∧
    e+2=8*ai+4*ah+2*ag+af ∧
    SevenColumn.carry h 0=1 ∧ SevenColumn.carry g 1=0 ∧
    SevenColumn.carry f 0=1 := by
  have hm : (6+ai)%10=6+ai := Nat.mod_eq_of_lt (by omega)
  have hh : h=12+ai := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hm] at ih
    omega
  have ch0 : SevenColumn.carry h 0=1 := by
    unfold SevenColumn.carry
    omega
  have chb : SevenColumn.carry h ah=1 := by
    unfold SevenColumn.carry
    omega
  have dh0 := (sixteenSixWidth% digit_balance) h 0
  have dhb := (sixteenSixWidth% digit_balance) h ah
  rw [ch0] at dh0
  rw [chb] at dhb
  have hg : g=4+2*ai+ah := by omega
  have cg1 : SevenColumn.carry g 1=0 := by
    unfold SevenColumn.carry
    omega
  have cgb : SevenColumn.carry g ag=0 := by
    unfold SevenColumn.carry
    omega
  have dg1 := (sixteenSixWidth% digit_balance) g 1
  have dgb := (sixteenSixWidth% digit_balance) g ag
  rw [cg1] at dg1
  rw [cgb] at dgb
  have hf : f=9+4*ai+2*ah+ag := by omega
  have hfnine : f≠9 := by
    intro hf9
    have acases : af=0 ∨ af=1 := by omega
    rcases acases with ha0 | ha1
    · have he18 : e=18 := by
        simpa only [hf9,ha0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using heEq
      omega
    · have he9 : e=9 := by
        simpa only [hf9,ha1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using heEq
      omega
  have cf0 : SevenColumn.carry f 0=1 := by
    unfold SevenColumn.carry
    omega
  have cfb : SevenColumn.carry f af=1 := by
    unfold SevenColumn.carry
    omega
  have df0 := (sixteenSixWidth% digit_balance) f 0
  have dfb := (sixteenSixWidth% digit_balance) f af
  rw [cf0] at df0
  rw [cfb] at dfb
  exact ⟨hh,hg,hf,by omega,ch0,cg1,cf0⟩

private theorem six_exit_next_ten
    (i h g f bi bh bg bf : Nat)
    (hi : i≤13) (hbi : bi<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hgEq : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (hfEq : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg) :
    i=10 := by
  have hil : 9≤i := by
    unfold SevenColumn.carry at ri
    omega
  have hhsum : h+bh<10 := by
    unfold SevenColumn.carry at rh
    omega
  have hgsum : g+bg<10 := by
    unfold SevenColumn.carry at rg
    omega
  have hfsum : f+bf<10 := by
    unfold SevenColumn.carry at rf
    omega
  by_cases hi9 : i=9
  · have hbi1 : bi=1 := by
      rw [hi9] at ri
      unfold SevenColumn.carry at ri
      omega
    have hh9 : h=9 := by
      simpa only [hi9,hbi1,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using ih
    have hbh0 : bh=0 := by omega
    have hg9 : g=9 := by
      simpa only [hh9,hbh0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hgEq
    have hbg0 : bg=0 := by omega
    have hf18 : f=18 := by
      simpa only [hg9,hbg0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hfEq
    omega
  have ci0 : SevenColumn.carry i 0=1 := by
    unfold SevenColumn.carry
    omega
  have di0 := (sixteenSixWidth% digit_balance) i 0
  have dib := (sixteenSixWidth% digit_balance) i bi
  rw [ci0] at di0
  rw [ri] at dib
  have hshape : h+20=2*i+bi := by omega
  have hh7 : h≤7 := by omega
  have ch1 : SevenColumn.carry h 1=0 := by
    unfold SevenColumn.carry
    omega
  have dh1 := (sixteenSixWidth% digit_balance) h 1
  have dhb := (sixteenSixWidth% digit_balance) h bh
  rw [ch1] at dh1
  rw [rh] at dhb
  have gshape : g=2*h+1+bh := by omega
  have cg0 : SevenColumn.carry g 0=0 := by
    unfold SevenColumn.carry
    omega
  have dg0 := (sixteenSixWidth% digit_balance) g 0
  have dgb := (sixteenSixWidth% digit_balance) g bg
  rw [cg0] at dg0
  rw [rg] at dgb
  have fshape : f=2*g+bg := by omega
  omega

private theorem eight_thirteen_row
    (h g f e bi bh bg bf : Nat)
    (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=1)
    (rf : SevenColumn.carry f bf=0)
    (ih : h=SevenColumn.lowDigit 13 0+SevenColumn.lowDigit 13 bi)
    (hgEq : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (hfEq : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (heEq : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    bi=0 ∧ h=6 ∧
    ((bh=0 ∧ g=13 ∧ 4≤digitWeight e ∧ digitWeight e≤7) ∨
      (bh=1 ∧ g=14 ∧
        ((bg=0 ∧ f=8 ∧ e=17+bf) ∨
          (bg=1 ∧ f=9 ∧ e=9 ∧ bf=0)))) := by
  have hm : (13+bi)%10=3+bi := by omega
  have hh : h=6+bi := by
    simp only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod,hm] at ih
    omega
  have ch1 : SevenColumn.carry h 1=0 := by
    unfold SevenColumn.carry
    omega
  have dh1 := (sixteenSixWidth% digit_balance) h 1
  have dhb := (sixteenSixWidth% digit_balance) h bh
  rw [ch1] at dh1
  rw [rh] at dhb
  have hg : g=2*h+1+bh := by omega
  have cg0 : SevenColumn.carry g 0=1 := by
    unfold SevenColumn.carry
    omega
  have dg0 := (sixteenSixWidth% digit_balance) g 0
  have dgb := (sixteenSixWidth% digit_balance) g bg
  rw [cg0] at dg0
  rw [rg] at dgb
  have hf : f+20=2*g+bg := by omega
  have hfsum : f+bf<10 := by
    unfold SevenColumn.carry at rf
    omega
  have hbi0 : bi=0 := by omega
  have hh6 : h=6 := by omega
  refine ⟨hbi0,hh6,?_⟩
  have bhcases : bh=0 ∨ bh=1 := by omega
  rcases bhcases with hbh0 | hbh1
  · have hg13 : g=13 := by omega
    have hf67 : 6≤f ∧ f≤7 := by omega
    have cf1 : SevenColumn.carry f 1=0 := by
      unfold SevenColumn.carry
      omega
    have df1 := (sixteenSixWidth% digit_balance) f 1
    have dfb := (sixteenSixWidth% digit_balance) f bf
    rw [cf1] at df1
    rw [rf] at dfb
    have he : e=2*f+1+bf := by omega
    have heBound : 13≤e ∧ e≤16 := by omega
    have hwlo : 4≤digitWeight e := by
      unfold digitWeight
      omega
    have hwhi : digitWeight e≤7 := by
      unfold digitWeight
      omega
    exact Or.inl ⟨hbh0,hg13,hwlo,hwhi⟩
  · have hg14 : g=14 := by omega
    refine Or.inr ⟨hbh1,hg14,?_⟩
    have bgcases : bg=0 ∨ bg=1 := by omega
    rcases bgcases with hbg0 | hbg1
    · have hf8 : f=8 := by omega
      have cf1 : SevenColumn.carry f 1=0 := by
        rw [hf8]
        decide +kernel
      have df1 := (sixteenSixWidth% digit_balance) f 1
      have dfb := (sixteenSixWidth% digit_balance) f bf
      rw [cf1] at df1
      rw [rf] at dfb
      have he : e=17+bf := by omega
      exact Or.inl ⟨hbg0,hf8,he⟩
    · have hf9 : f=9 := by omega
      have hbf0 : bf=0 := by omega
      have he9 : e=9 := by
        simpa only [hf9,hbf0,SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using heEq
      exact Or.inr ⟨hbg1,hf9,he9,hbf0⟩

private theorem same_four_six_following
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=7) (he17 : E 17=9) (he18 : E 18=9)
    (he19 : E 19=9) (he20 : E 20=9) (hi21 : I 21=4)
    (hwide : 25<L) (hh21 : H 21=9) (hg21 : G 21=9) (hf21 : F 21=9)
    (hi22 : I 22=6) (he22 : E 22≤8) :
    2≤I 23 ∧ I 23≤13 ∧
    DecimalDigits.carry I 23=0 ∧ DecimalDigits.carry H 23=1 ∧
    DecimalDigits.carry G 23=0 ∧ DecimalDigits.carry F 23=1 ∧
    (E 22=6 → I 23=10 ∧
      DecimalDigits.carry I (L-23)=1 ∧ DecimalDigits.carry H (L-23)=0 ∧
      DecimalDigits.carry G (L-23)=0 ∧ DecimalDigits.carry F (L-23)=0) ∧
    (E 22=8 →
      DecimalDigits.carry I (L-23)=1 ∧ DecimalDigits.carry H (L-23)=0 ∧
      DecimalDigits.carry G (L-23)=1 ∧ DecimalDigits.carry F (L-23)=0 ∧
      (I 23=9 ∨ I 23=12 ∨ I 23=13) ∧
      (I 23=13 → DecimalDigits.carry I (L-24)=0 ∧ H 23=6 ∧
      ((DecimalDigits.carry H (L-24)=0 ∧ G 23=13 ∧
          4≤digitWeight (E 23) ∧ digitWeight (E 23)≤7) ∨
        (DecimalDigits.carry H (L-24)=1 ∧ G 23=14 ∧
          ((DecimalDigits.carry G (L-24)=0 ∧ F 23=8 ∧
              E 23=17+DecimalDigits.carry F (L-24)) ∨
            (DecimalDigits.carry G (L-24)=1 ∧ F 23=9 ∧
              E 23=9 ∧ DecimalDigits.carry F (L-24)=0)))))) := by
  have h22L : 22<L := by omega
  have h23L : 23<L := by omega
  have exit := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunExit.refine_sixteen_thirteen_seven_nine_run_exit
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  obtain ⟨k,hk21,_hkL,_hodd,_hchoices,hIl21,hHl21,hGl21,hFl21,
    _hIR21,_hHR21,_hGR21,_hFR21,_hER21,run⟩ :=
    exit.2 hi17 he17 he18 he19 he20
  have hk : k=21 := by
    by_cases heq : k=21
    · exact heq
    have hnine := (run 21 (by decide) (by omega)).1
    omega
  subst k
  have hi20 : I 20=9 := (run 20 (by decide) (by decide)).1
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have base := ports.previous_remaining.previous.previous.1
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
  rw [hi22] at hIH22
  have bitI23 := (eThreeSevenFolded% port_bit) I L 23 base.admissible_I
  have bitH23 := (eThreeSevenFolded% port_bit) H L 23 base.admissible_H
  have bitG23 := (eThreeSevenFolded% port_bit) G L 23 base.admissible_G
  have bitF23 := (eThreeSevenFolded% port_bit) F L 23 base.admissible_F
  obtain ⟨_hh22,_hg22,_hf22,weight,hHforward,hGforward,hFforward⟩ :=
    six_column_row (H 22) (G 22) (F 22) (E 22)
      (DecimalDigits.carry I (L-23)) (DecimalDigits.carry H (L-23))
      (DecimalDigits.carry G (L-23)) (DecimalDigits.carry F (L-23))
      bitI23 bitH23 bitG23 bitF23 he22 hIH22 hHG22 hGF22 hFE22
  have hIl23 : DecimalDigits.carry I 23=0 := by
    change SevenColumn.carry (I 22) (DecimalDigits.carry I 22)=0
    rw [hi22,hIl22]
    decide +kernel
  have hHl23 : DecimalDigits.carry H 23=1 := by
    change SevenColumn.carry (H 22) (DecimalDigits.carry H 22)=1
    rw [hHl22]
    exact hHforward
  have hGl23 : DecimalDigits.carry G 23=0 := by
    change SevenColumn.carry (G 22) (DecimalDigits.carry G 22)=0
    rw [hGl22]
    exact hGforward
  have hFl23 : DecimalDigits.carry F 23=1 := by
    change SevenColumn.carry (F 22) (DecimalDigits.carry F 22)=1
    rw [hFl22]
    exact hFforward
  have earlier := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineContinuation.refine_sixteen_thirteen_seven_nine_continuation
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  obtain ⟨hi18,_hHR18,_hGR18,_hFR18,_hER18,later⟩ := earlier.2 hi17 he17
  have hi19 : I 19=13 := (later he18).2.2.2.2.2.2.2.2
  obtain ⟨_h20S,hj19,hjl20⟩ := (twentyOneFourEntry% same_seven_incoming_eight_base)
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16 hi17 hi18 hi19
  have hSL := incoming.width_ji
  obtain ⟨hj20,hjl21⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 20 8 1 (DecimalDigits.carry j (S-19)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible)
    hj19 hjl20 hi20
  obtain ⟨hj21,hjl22⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 21 1 3 (DecimalDigits.carry j (S-20)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 20 incoming.j_admissible)
    hj20 hjl21 hi21
  obtain ⟨hj22,hjl23⟩ := (sevenNineRunIncoming% tracked_growing_step)
    S L 22 3 3 (DecimalDigits.carry j (S-21)) j I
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
    3 (DecimalDigits.carry j (S-22)) (I 23) (j 23)
    (DecimalDigits.carry j (S-23))
    ((eThreeSevenFolded% port_bit) j S 22 incoming.j_admissible)
    ((eThreeSevenFolded% port_bit) j S 23 incoming.j_admissible)
    hjr22 hJI23
  have hlower := hbound.1
  have hlo : 2≤I 23 := by omega
  have hhi : I 23≤13 := by simpa only [Nat.reduceAdd] using hbound.2
  have hIr23 := (eThreeSevenFolded% reverse_frame) I L 23
    base.admissible_I h23L
  simp only [Nat.reduceAdd] at hIr23
  have hHr23 := (eThreeSevenFolded% reverse_frame) H L 23
    base.admissible_H h23L
  simp only [Nat.reduceAdd] at hHr23
  have hGr23 := (eThreeSevenFolded% reverse_frame) G L 23
    base.admissible_G h23L
  simp only [Nat.reduceAdd] at hGr23
  have hFr23 := (eThreeSevenFolded% reverse_frame) F L 23
    base.admissible_F h23L
  simp only [Nat.reduceAdd] at hFr23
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
  have bitI24 := (eThreeSevenFolded% port_bit) I L 24 base.admissible_I
  have bitH24 := (eThreeSevenFolded% port_bit) H L 24 base.admissible_H
  have bitG24 := (eThreeSevenFolded% port_bit) G L 24 base.admissible_G
  have bitF24 := (eThreeSevenFolded% port_bit) F L 24 base.admissible_F
  refine ⟨hlo,hhi,hIl23,hHl23,hGl23,hFl23,?_,?_⟩
  · intro he6
    have hIback : DecimalDigits.carry I (L-23)=1 := by omega
    have hHback : DecimalDigits.carry H (L-23)=0 := by omega
    have hGback : DecimalDigits.carry G (L-23)=0 := by omega
    have hFback : DecimalDigits.carry F (L-23)=0 := by omega
    have hiTen := six_exit_next_ten (I 23) (H 23) (G 23) (F 23)
      (DecimalDigits.carry I (L-24)) (DecimalDigits.carry H (L-24))
      (DecimalDigits.carry G (L-24)) (DecimalDigits.carry F (L-24))
      hhi bitI24
      (by simpa only [hIback] using hIr23)
      (by simpa only [hHback] using hHr23)
      (by simpa only [hGback] using hGr23)
      (by simpa only [hFback] using hFr23)
      hIH23 hHG23 hGF23
    exact ⟨hiTen,hIback,hHback,hGback,hFback⟩
  · intro he8
    have hIback : DecimalDigits.carry I (L-23)=1 := by omega
    have hHback : DecimalDigits.carry H (L-23)=0 := by omega
    have hGback : DecimalDigits.carry G (L-23)=1 := by omega
    have hFback : DecimalDigits.carry F (L-23)=0 := by omega
    have broadChoices := (fourSixNextChoices% five_next_choices)
      (I 23) (H 23) (G 23) 10 0 1
      (DecimalDigits.carry I (L-24)) (DecimalDigits.carry H (L-24))
      (DecimalDigits.carry G (L-24))
      (by omega) (by decide) bitI24 bitH24 bitG24
      (by simpa only [hIback] using hIr23)
      (by simpa only [hHback] using hHr23)
      (by simpa only [hGback] using hGr23)
      hIH23 hHG23 (by decide)
    have choices : I 23=9 ∨ I 23=12 ∨ I 23=13 := by
      rcases broadChoices with h9 | h12 | h13 | h14
      · exact Or.inl h9
      · exact Or.inr (Or.inl h12)
      · exact Or.inr (Or.inr h13)
      · omega
    refine ⟨hIback,hHback,hGback,hFback,choices,?_⟩
    intro hi23
    exact eight_thirteen_row (H 23) (G 23) (F 23) (E 23)
      (DecimalDigits.carry I (L-24)) (DecimalDigits.carry H (L-24))
      (DecimalDigits.carry G (L-24)) (DecimalDigits.carry F (L-24))
      bitI24 bitH24 bitG24 bitF24
      (by simpa only [hHback] using hHr23)
      (by simpa only [hGback] using hGr23)
      (by simpa only [hFback] using hFr23)
      (by simpa only [hi23] using hIH23) hHG23 hGF23 hFE23

theorem original_sixteen_thirteen_seven_twenty_one_four_six_next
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
(((((((((((    ((((((((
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
        DecimalDigits.carry (columnSum e L) (L-23)=0))) ∧
    (columnSum i L 17=7 →
      columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      columnSum i L 21=4 →
      columnSum i L 22=6 ∧ columnSum e L 22≤8)) ∧
    (columnSum i L 17=7 →
      columnSum e L 17=9 → columnSum e L 18=9 →
      columnSum e L 19=9 → columnSum e L 20=9 →
      columnSum i L 21=4 →
      2≤columnSum i L 23 ∧ columnSum i L 23≤13 ∧
      DecimalDigits.carry (columnSum i L) 23=0 ∧
      DecimalDigits.carry (columnSum h L) 23=1 ∧
      DecimalDigits.carry (columnSum g L) 23=0 ∧
      DecimalDigits.carry (columnSum f L) 23=1 ∧
      (columnSum e L 22=6 →
        columnSum i L 23=10 ∧
        DecimalDigits.carry (columnSum i L) (L-23)=1 ∧
        DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum g L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-23)=0) ∧
      (columnSum e L 22=8 →
        DecimalDigits.carry (columnSum i L) (L-23)=1 ∧
        DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum g L) (L-23)=1 ∧
        DecimalDigits.carry (columnSum f L) (L-23)=0 ∧
        (columnSum i L 23=9 ∨ columnSum i L 23=12 ∨ columnSum i L 23=13) ∧
        (columnSum i L 23=13 →
          columnSum h L 23=6 ∧ columnSum g L 23=14 ∧
          DecimalDigits.carry (columnSum i L) (L-24)=0 ∧
          DecimalDigits.carry (columnSum h L) (L-24)=1 ∧
          ((columnSum f L 23=8 ∧ columnSum e L 23=18 ∧
              DecimalDigits.carry (columnSum g L) (L-24)=0 ∧
              DecimalDigits.carry (columnSum f L) (L-24)=1) ∨
            (columnSum f L 23=9 ∧ columnSum e L 23=9 ∧
              DecimalDigits.carry (columnSum g L) (L-24)=1 ∧
              DecimalDigits.carry (columnSum f L) (L-24)=0))))) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixRestriction.original_sixteen_thirteen_seven_twenty_one_four_six_restriction
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16
  refine ⟨old,?_⟩
  intro hi17 he17 he18 he19 he20 hi21
  obtain ⟨hwide,hh21,hg21,hf21,he21,_hIR22,_hHR22,_hGR22,_hFR22,hER22,
    _choices,_caseSeven⟩ := old.1.2 hi17 he17 he18 he19 he20 hi21
  obtain ⟨hi22,he22bound⟩ := old.2 hi17 he17 he18 he19 he20 hi21
  have historyKept := history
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
  have base := twelve.previous.previous.previous.previous.previous_ninth.previous_ports.previous_remaining.previous.previous.1
  obtain ⟨hlo,hhi,hIl23,hHl23,hGl23,hFl23,six,eight⟩ :=
    same_four_six_following R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S)
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n twelve
      hi12 hi13 hi16 hi17 he17 he18 he19 he20 hi21
      hwide hh21 hg21 hf21 hi22 he22bound
  refine ⟨hlo,hhi,hIl23,hHl23,hGl23,hFl23,six,?_⟩
  intro heEight
  obtain ⟨hIR23,hHR23,hGR23,hFR23,choices,thirteen⟩ := eight heEight
  refine ⟨hIR23,hHR23,hGR23,hFR23,choices,?_⟩
  intro hiThirteen
  obtain ⟨hIR24,hh6,cases13⟩ := thirteen hiThirteen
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
  have interval : ∀ m, 16≤m → m<22 → columnSum e L m=9 := by
    intro m hm hm22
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
    have h21 : m=21 := by omega
    simpa only [h21] using he21
  rcases cases13 with ⟨_hHR24,_hg13,hwlo,hwhi⟩ | ⟨hHR24,hg14,following13⟩
  · exact False.elim ((fourSixMiddlePrior% original_eight_contact_middle_weight_impossible)
      tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
      segment0 frame time0 historyKept hi7 hi8 hi9 hi12 hi13
      (by omega) interval heEight hER22 hwlo hwhi)
  · refine ⟨hh6,hg14,hIR24,hHR24,?_⟩
    rcases following13 with ⟨hGR24,hf8,heShape⟩ | ⟨hGR24,hf9,he9,hFR24⟩
    · have hne17 : columnSum e L 23≠17 := by
        intro he17bad
        exact (fourSixSeventeenPrior% original_eight_seventeen_impossible)
          tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
          segment0 frame time0 historyKept hi7 hi8 hi9 hi12 hi13
          (by omega) interval heEight hER22 he17bad
      have hbit := (eThreeSevenFolded% port_bit) (columnSum f L) L 24 base.admissible_F
      have hFR24 : DecimalDigits.carry (columnSum f L) (L-24)=1 := by omega
      have he18out : columnSum e L 23=18 := by omega
      exact Or.inl ⟨hf8,he18out,hGR24,hFR24⟩
    · exact Or.inr ⟨hf9,he9,hGR24,hFR24⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixNext

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyOneFourSixNext.original_sixteen_thirteen_seven_twenty_one_four_six_next
