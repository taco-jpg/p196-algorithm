import Lean
import P196.Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual

/-!
Conditional successor of the SAME actual six exit. The row24 premise is
the exact unentered Native172 candidate, not an admitted result.
No original orbit, carry or width definitions are changed.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenSixSuccessorTwentyFive
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem successor_scalar
    (i h g f e bi bh bg bf : Nat)
    (hi : i≤18) (hbi : bi<2) (hbh : bh<2) (hbg : bg<2) (hbf : bf<2)
    (ri : SevenColumn.carry i bi=1)
    (rh : SevenColumn.carry h bh=0)
    (rg : SevenColumn.carry g bg=0)
    (rf : SevenColumn.carry f bf=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i bi)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h bh)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g bg)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f bf) :
    i=10 ∧ h=bi ∧ g=2*bi+1+bh ∧ f=2*g+bg ∧ f+bf<10 ∧
      e=(f+1)%10+f+bf := by
  have hib : 10≤i+bi := by unfold SevenColumn.carry at ri; omega
  have hhb : h+bh<10 := by unfold SevenColumn.carry at rh; omega
  have hgb : g+bg<10 := by unfold SevenColumn.carry at rg; omega
  have hfb : f+bf<10 := by unfold SevenColumn.carry at rf; omega
  have gf' : f=2*g+bg := by
    unfold SevenColumn.lowDigit at gf
    rw [Nat.add_zero, Nat.mod_eq_of_lt (show g<10 by omega),
      Nat.mod_eq_of_lt hgb] at gf
    omega
  have hg4 : g≤4 := by omega
  have hh9 : h≠9 := by
    intro hh
    have hb : bh=0 := by omega
    rw [hh,hb] at hg
    have hg9 : g=9 := by
      simpa only [SevenColumn.lowDigit,Nat.reduceAdd,Nat.reduceMod] using hg
    omega
  have hh1 : h+1<10 := by omega
  have hg' : g=2*h+1+bh := by
    unfold SevenColumn.lowDigit at hg
    rw [Nat.mod_eq_of_lt hh1,Nat.mod_eq_of_lt hhb] at hg
    omega
  have hhsmall : h≤1 := by omega
  have hi10 : i=10 := by
    unfold SevenColumn.lowDigit at ih
    omega
  have hhb' : h=bi := by
    rw [hi10] at ih
    unfold SevenColumn.lowDigit at ih
    omega
  have he' : e=(f+1)%10+f+bf := by
    unfold SevenColumn.lowDigit at fe
    rw [Nat.mod_eq_of_lt hfb] at fe
    omega
  exact ⟨hi10,hhb',by omega,gf',hfb,he'⟩

theorem original_six_successor_twenty_five
    (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hL : 25<L)
    (hi24 : columnSum i L 24=4)
    (hh24 : columnSum h L 24=9)
    (hg24 : columnSum g L 24=9)
    (hf24 : columnSum f L 24=18)
    (li24 : DecimalDigits.carry (columnSum i L) 24=0)
    (lh24 : DecimalDigits.carry (columnSum h L) 24=1)
    (lg24 : DecimalDigits.carry (columnSum g L) 24=0)
    (lf24 : DecimalDigits.carry (columnSum f L) 24=1)
    (ri25 : DecimalDigits.carry (columnSum i L) (L-25)=1)
    (rh25 : DecimalDigits.carry (columnSum h L) (L-25)=0)
    (rg25 : DecimalDigits.carry (columnSum g L) (L-25)=0)
    (rf25 : DecimalDigits.carry (columnSum f L) (L-25)=0) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum i L 25=10 ∧
    columnSum h L 25=DecimalDigits.carry (columnSum i L) (L-26) ∧
    columnSum g L 25=2*columnSum h L 25+1+DecimalDigits.carry (columnSum h L) (L-26) ∧
    columnSum f L 25=2*columnSum g L 25+DecimalDigits.carry (columnSum g L) (L-26) ∧
    columnSum f L 25+DecimalDigits.carry (columnSum f L) (L-26)<10 ∧
    columnSum e L 25=(columnSum f L 25+1)%10+columnSum f L 25+
      DecimalDigits.carry (columnSum f L) (L-26) := by
  refine ⟨history,?_⟩
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    _rest⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have li25 : DecimalDigits.carry (columnSum i L) 25=0 := by
    change SevenColumn.carry (columnSum i L 24) (DecimalDigits.carry (columnSum i L) 24)=_
    rw [hi24,li24]
    decide
  have lh25 : DecimalDigits.carry (columnSum h L) 25=1 := by
    change SevenColumn.carry (columnSum h L 24) (DecimalDigits.carry (columnSum h L) 24)=_
    rw [hh24,lh24]
    decide
  have lg25 : DecimalDigits.carry (columnSum g L) 25=0 := by
    change SevenColumn.carry (columnSum g L 24) (DecimalDigits.carry (columnSum g L) 24)=_
    rw [hg24,lg24]
    decide
  have lf25 : DecimalDigits.carry (columnSum f L) 25=1 := by
    change SevenColumn.carry (columnSum f L 24) (DecimalDigits.carry (columnSum f L) 24)=_
    rw [hf24,lf24]
    decide
  have ri := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 25 base.admissible_I hL
  have rh := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 25 base.admissible_H hL
  have rg := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 25 base.admissible_G hL
  have rf := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 25 base.admissible_F hL
  simp only [Nat.reduceAdd] at ri rh rg rf
  rw [ri25] at ri
  rw [rh25] at rh
  rw [rg25] at rg
  rw [rf25] at rf
  have ih := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 25 base.admissible_I hL base.mode_I
  have hg := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 25 base.admissible_H hL base.mode_H
  have gf := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 25 base.admissible_G hL base.mode_G
  have fe := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 25 base.admissible_F hL base.mode_F
  simp only [Nat.reduceAdd] at ih hg gf fe
  rw [base.map_IH 25 hL,li25] at ih
  rw [base.map_HG 25 hL,lh25] at hg
  rw [base.map_GF 25 hL,lg25] at gf
  rw [base.map_FE 25 hL,lf25] at fe
  obtain ⟨hi,hh,hg',hf,hbound,he⟩ := successor_scalar
    (columnSum i L 25) (columnSum h L 25) (columnSum g L 25)
    (columnSum f L 25) (columnSum e L 25)
    (DecimalDigits.carry (columnSum i L) (L-26))
    (DecimalDigits.carry (columnSum h L) (L-26))
    (DecimalDigits.carry (columnSum g L) (L-26))
    (DecimalDigits.carry (columnSum f L) (L-26))
    (base.admissible_I.2.2.1 25 hL)
    ((eThreeSevenFolded% port_bit) (columnSum i L) L 26 base.admissible_I)
    ((eThreeSevenFolded% port_bit) (columnSum h L) L 26 base.admissible_H)
    ((eThreeSevenFolded% port_bit) (columnSum g L) L 26 base.admissible_G)
    ((eThreeSevenFolded% port_bit) (columnSum f L) L 26 base.admissible_F)
    ri rh rg rf ih hg gf fe
  exact ⟨hi,hh,by omega,hf,hbound,he⟩

end Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenSixSuccessorTwentyFive

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenSixSuccessorTwentyFive.original_six_successor_twenty_five
