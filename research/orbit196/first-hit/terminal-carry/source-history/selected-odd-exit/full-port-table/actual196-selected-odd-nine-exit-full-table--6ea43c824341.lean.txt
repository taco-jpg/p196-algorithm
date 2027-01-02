import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunExit

/-! Source-only candidate. Classifies the same selected odd exit without
assuming E=9. The actual history, selected k, complete run and original ports
are retained. The 22 tuples contain five weights and five next reverse bits.
No global conclusion; strict native gates pending. -/
namespace Actual196SelectedOddNineExitFullTable
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem scalar_table
    (i h g f e bi bh bg bf be : Nat)
    (hi : i=4 ∨ i=5 ∨ i=6)
    (bI : bi<2) (bH : bh<2) (bG : bg<2) (bF : bf<2) (bE : be<2)
    (eh : h=(i+1)%10+(i+bi)%10)
    (eg : g=(h+0)%10+(h+bh)%10)
    (ef : f=(g+1)%10+(g+bg)%10)
    (ee : e=(f+0)%10+(f+bf)%10)
    (ri : (i+bi)/10=0) (rh : (h+bh)/10=1)
    (rg : (g+bg)/10=0) (rf : (f+bf)/10=1) (re : (e+be)/10=0) :
    [i,h,g,f,e,bi,bh,bg,bf,be] ∈ [
    [4,9,9,9,9,0,1,0,1,0],
    [5,12,5,11,2,1,1,0,0,0],
    [5,12,4,10,0,1,0,1,0,0],
    [5,12,5,12,4,1,1,1,0,0],
    [5,12,4,9,9,1,0,0,1,0],
    [5,12,5,11,3,1,1,0,1,0],
    [5,12,4,10,1,1,0,1,1,0],
    [5,12,5,12,5,1,1,1,1,0],
    [5,12,5,11,2,1,1,0,0,1],
    [5,12,4,10,0,1,0,1,0,1],
    [5,12,5,12,4,1,1,1,0,1],
    [5,12,5,11,3,1,1,0,1,1],
    [5,12,4,10,1,1,0,1,1,1],
    [5,12,5,12,5,1,1,1,1,1],
    [6,13,6,13,6,0,0,0,0,0],
    [6,13,6,14,8,0,0,1,0,0],
    [6,13,6,13,7,0,0,0,1,0],
    [6,14,9,9,9,1,1,0,1,0],
    [6,13,6,14,9,0,0,1,1,0],
    [6,13,6,13,6,0,0,0,0,1],
    [6,13,6,14,8,0,0,1,0,1],
    [6,13,6,13,7,0,0,0,1,1]
  ] := by
  subst h
  subst g
  subst f
  subst e
  revert ri rh rg rf re
  have hiB : bi=0 ∨ bi=1 := by omega
  have hhB : bh=0 ∨ bh=1 := by omega
  have hgB : bg=0 ∨ bg=1 := by omega
  have hfB : bf=0 ∨ bf=1 := by omega
  have heB : be=0 ∨ be=1 := by omega
  rcases hi with rfl | rfl | rfl <;>
    rcases hiB with rfl | rfl <;>
    rcases hhB with rfl | rfl <;>
    rcases hgB with rfl | rfl <;>
    rcases hfB with rfl | rfl <;>
    rcases heB with rfl | rfl <;> decide +kernel

theorem actual_selected_odd_exit_table
    (t tI L N M V K0 W0 v k : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hk21 : 21≤k) (hkL : k+1<L) (hodd : k%2=1)
    (hvalues : columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6)
    (hIL : DecimalDigits.carry (columnSum i L) k=1)
    (hHL : DecimalDigits.carry (columnSum h L) k=0)
    (hGL : DecimalDigits.carry (columnSum g L) k=1)
    (hFL : DecimalDigits.carry (columnSum f L) k=0)
    (hIR : DecimalDigits.carry (columnSum i L) (L-k)=0)
    (hHR : DecimalDigits.carry (columnSum h L) (L-k)=1)
    (hGR : DecimalDigits.carry (columnSum g L) (L-k)=0)
    (hFR : DecimalDigits.carry (columnSum f L) (L-k)=1)
    (hER : DecimalDigits.carry (columnSum e L) (L-k)=0)
    (run : ∀ m, 20≤m → m<k →
      columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
      columnSum f L m=9 ∧ columnSum e L m=9) :
    FifteenEThreeTwelveSevenElevenActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    21≤k ∧ k+1<L ∧ k%2=1 ∧
    (columnSum i L k=4 ∨ columnSum i L k=5 ∨ columnSum i L k=6) ∧
    DecimalDigits.carry (columnSum i L) k=1 ∧ DecimalDigits.carry (columnSum h L) k=0 ∧
    DecimalDigits.carry (columnSum g L) k=1 ∧ DecimalDigits.carry (columnSum f L) k=0 ∧
    DecimalDigits.carry (columnSum i L) (L-k)=0 ∧ DecimalDigits.carry (columnSum h L) (L-k)=1 ∧
    DecimalDigits.carry (columnSum g L) (L-k)=0 ∧ DecimalDigits.carry (columnSum f L) (L-k)=1 ∧
    DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
    (∀ m, 20≤m → m<k → columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
      columnSum f L m=9 ∧ columnSum e L m=9) ∧
    [columnSum i L k,
      columnSum h L k,
      columnSum g L k,
      columnSum f L k,
      columnSum e L k,
      DecimalDigits.carry (columnSum i L) (L-(k+1)),
      DecimalDigits.carry (columnSum h L) (L-(k+1)),
      DecimalDigits.carry (columnSum g L) (L-(k+1)),
      DecimalDigits.carry (columnSum f L) (L-(k+1)),
      DecimalDigits.carry (columnSum e L) (L-(k+1))] ∈ [
    [4,9,9,9,9,0,1,0,1,0],
    [5,12,5,11,2,1,1,0,0,0],
    [5,12,4,10,0,1,0,1,0,0],
    [5,12,5,12,4,1,1,1,0,0],
    [5,12,4,9,9,1,0,0,1,0],
    [5,12,5,11,3,1,1,0,1,0],
    [5,12,4,10,1,1,0,1,1,0],
    [5,12,5,12,5,1,1,1,1,0],
    [5,12,5,11,2,1,1,0,0,1],
    [5,12,4,10,0,1,0,1,0,1],
    [5,12,5,12,4,1,1,1,0,1],
    [5,12,5,11,3,1,1,0,1,1],
    [5,12,4,10,1,1,0,1,1,1],
    [5,12,5,12,5,1,1,1,1,1],
    [6,13,6,13,6,0,0,0,0,0],
    [6,13,6,14,8,0,0,1,0,0],
    [6,13,6,13,7,0,0,0,1,0],
    [6,14,9,9,9,1,1,0,1,0],
    [6,13,6,14,9,0,0,1,1,0],
    [6,13,6,13,6,0,0,0,0,1],
    [6,13,6,14,8,0,0,1,0,1],
    [6,13,6,13,7,0,0,0,1,1]
  ] := by
  refine ⟨history,hk21,hkL,hodd,hvalues,hIL,hHL,hGL,hFL,hIR,hHR,hGR,hFR,hER,run,?_⟩
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,_eleven⟩ := history.2
  have base := ports.previous_remaining.previous.previous.1
  have hk : k<L := by omega
  have revI := (eThreeSevenFolded% reverse_frame)
    (columnSum i L) L k base.admissible_I hk
  rw [hIR] at revI
  have bitI := (eThreeSevenFolded% port_bit)
    (columnSum i L) L (k+1) base.admissible_I
  have revH := (eThreeSevenFolded% reverse_frame)
    (columnSum h L) L k base.admissible_H hk
  rw [hHR] at revH
  have bitH := (eThreeSevenFolded% port_bit)
    (columnSum h L) L (k+1) base.admissible_H
  have revG := (eThreeSevenFolded% reverse_frame)
    (columnSum g L) L k base.admissible_G hk
  rw [hGR] at revG
  have bitG := (eThreeSevenFolded% port_bit)
    (columnSum g L) L (k+1) base.admissible_G
  have revF := (eThreeSevenFolded% reverse_frame)
    (columnSum f L) L k base.admissible_F hk
  rw [hFR] at revF
  have bitF := (eThreeSevenFolded% port_bit)
    (columnSum f L) L (k+1) base.admissible_F
  have revE := (eThreeSevenFolded% reverse_frame)
    (columnSum e L) L k base.admissible_E hk
  rw [hER] at revE
  have bitE := (eThreeSevenFolded% port_bit)
    (columnSum e L) L (k+1) base.admissible_E
  have emI := (eThreeSevenFolded% nongrowing_emission)
    (columnSum i L) L k base.admissible_I hk base.mode_I
  rw [base.map_IH k hk,hIL] at emI
  have emH := (eThreeSevenFolded% nongrowing_emission)
    (columnSum h L) L k base.admissible_H hk base.mode_H
  rw [base.map_HG k hk,hHL] at emH
  have emG := (eThreeSevenFolded% nongrowing_emission)
    (columnSum g L) L k base.admissible_G hk base.mode_G
  rw [base.map_GF k hk,hGL] at emG
  have emF := (eThreeSevenFolded% nongrowing_emission)
    (columnSum f L) L k base.admissible_F hk base.mode_F
  rw [base.map_FE k hk,hFL] at emF
  exact scalar_table _ _ _ _ _ _ _ _ _ _ hvalues bitI bitH bitG bitF bitE
    emI emH emG emF revI revH revG revF revE

end Actual196SelectedOddNineExitFullTable

#print axioms Actual196SelectedOddNineExitFullTable.actual_selected_odd_exit_table
