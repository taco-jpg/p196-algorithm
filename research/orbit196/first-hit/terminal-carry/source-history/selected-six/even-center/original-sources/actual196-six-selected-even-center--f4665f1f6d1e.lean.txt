import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenTwentyThreeSixExact

/-! Source-only conditional even center at width 52; exact same five-row history
and row-24 carry ports. No global conclusion or native admission. -/
namespace Actual196SixSelectedEvenCenter
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem even_center_scalar (i h g f e : Nat)
    (hi : i≤18)
    (ri : SevenColumn.carry i (SevenColumn.carry i 0)=1)
    (rh : SevenColumn.carry h (SevenColumn.carry h 1)=0)
    (rg : SevenColumn.carry g (SevenColumn.carry g 0)=0)
    (rf : SevenColumn.carry f (SevenColumn.carry f 1)=0)
    (ih : h=SevenColumn.lowDigit i 0+SevenColumn.lowDigit i (SevenColumn.carry i 0))
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h (SevenColumn.carry h 1))
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g (SevenColumn.carry g 0))
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f (SevenColumn.carry f 1)) :
    i=10 ∧ h=1 ∧ g=3 ∧ f=6 ∧ e=13 := by
  have hi10 : 10≤i := by unfold SevenColumn.carry at ri; omega
  have hh8 : h≤8 := by unfold SevenColumn.carry at rh; omega
  have hg9 : g≤9 := by unfold SevenColumn.carry at rg; omega
  have hf8 : f≤8 := by unfold SevenColumn.carry at rf; omega
  have ci : SevenColumn.carry i 0=1 := by unfold SevenColumn.carry; omega
  have ch : SevenColumn.carry h 1=0 := by unfold SevenColumn.carry; omega
  have cg : SevenColumn.carry g 0=0 := by unfold SevenColumn.carry; omega
  have cf : SevenColumn.carry f 1=0 := by unfold SevenColumn.carry; omega
  rw [ci] at ih
  rw [ch] at hg
  rw [cg] at gf
  rw [cf] at fe
  unfold SevenColumn.lowDigit at ih hg gf fe
  have hEq : h+19=2*i := by omega
  have gEq : g=2*h+1 := by omega
  have fEq : f=2*g := by omega
  have eEq : e=2*f+1 := by omega
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem original_six_even_center
    (t tI L N M V K0 W0 v : Nat)
    (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hw : L=52)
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
    columnSum i L 25=10 ∧ columnSum h L 25=1 ∧
    columnSum g L 25=3 ∧ columnSum f L 25=6 ∧ columnSum e L 25=13 := by
  refine ⟨history,?_⟩
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,_eleven⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have h25L : 25<L := by omega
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
  have hc : L-26=26 := by omega
  have rInI : DecimalDigits.carry (columnSum i L) (L-26)=SevenColumn.carry (columnSum i L 25) (DecimalDigits.carry (columnSum i L) 25) := by rw [hc]; rfl
  have rInH : DecimalDigits.carry (columnSum h L) (L-26)=SevenColumn.carry (columnSum h L 25) (DecimalDigits.carry (columnSum h L) 25) := by rw [hc]; rfl
  have rInG : DecimalDigits.carry (columnSum g L) (L-26)=SevenColumn.carry (columnSum g L 25) (DecimalDigits.carry (columnSum g L) 25) := by rw [hc]; rfl
  have rInF : DecimalDigits.carry (columnSum f L) (L-26)=SevenColumn.carry (columnSum f L 25) (DecimalDigits.carry (columnSum f L) 25) := by rw [hc]; rfl
  have ri := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 25 base.admissible_I h25L
  have rh := (eThreeSevenFolded% reverse_frame) (columnSum h L) L 25 base.admissible_H h25L
  have rg := (eThreeSevenFolded% reverse_frame) (columnSum g L) L 25 base.admissible_G h25L
  have rf := (eThreeSevenFolded% reverse_frame) (columnSum f L) L 25 base.admissible_F h25L
  simp only [Nat.reduceAdd] at ri rh rg rf
  rw [ri25,rInI,li25] at ri
  rw [rh25,rInH,lh25] at rh
  rw [rg25,rInG,lg25] at rg
  rw [rf25,rInF,lf25] at rf
  have ih := (eThreeSevenFolded% nongrowing_emission) (columnSum i L) L 25 base.admissible_I h25L base.mode_I
  have hg := (eThreeSevenFolded% nongrowing_emission) (columnSum h L) L 25 base.admissible_H h25L base.mode_H
  have gf := (eThreeSevenFolded% nongrowing_emission) (columnSum g L) L 25 base.admissible_G h25L base.mode_G
  have fe := (eThreeSevenFolded% nongrowing_emission) (columnSum f L) L 25 base.admissible_F h25L base.mode_F
  simp only [Nat.reduceAdd] at ih hg gf fe
  rw [base.map_IH 25 h25L,rInI,li25] at ih
  rw [base.map_HG 25 h25L,rInH,lh25] at hg
  rw [base.map_GF 25 h25L,rInG,lg25] at gf
  rw [base.map_FE 25 h25L,rInF,lf25] at fe
  exact even_center_scalar (columnSum i L 25) (columnSum h L 25)
    (columnSum g L 25) (columnSum f L 25) (columnSum e L 25)
    (base.admissible_I.2.2.1 25 h25L) ri rh rg rf ih hg gf fe

end Actual196SixSelectedEvenCenter
#print axioms Actual196SixSelectedEvenCenter.original_six_even_center
