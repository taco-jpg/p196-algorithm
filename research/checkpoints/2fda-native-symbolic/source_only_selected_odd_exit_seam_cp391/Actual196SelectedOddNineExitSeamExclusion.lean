import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenSevenNineRunExit

/-! Source-only exact central-seam exclusion for the same selected exit.
No new history, source execution, or global conclusion. -/
namespace Actual196SelectedOddNineExitSeamExclusion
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

private theorem seam_scalar
    (i h g f e bi bh bg bf be : Nat)
    (hi : i=4 ∨ i=5 ∨ i=6)
    (eh : h=(i+1)%10+(i+bi)%10)
    (eg : g=(h+0)%10+(h+bh)%10)
    (ef : f=(g+1)%10+(g+bg)%10)
    (ee : e=(f+0)%10+(f+bf)%10)
    (ri : (i+bi)/10=0) (rh : (h+bh)/10=1)
    (rg : (g+bg)/10=0) (rf : (f+bf)/10=1) (re : (e+be)/10=0)
    (seam :
      (i%2=0 ∧ bi=1 ∧ bh=0 ∧ bg=1 ∧ bf=0) ∨
      (bi=(i+1)/10 ∧ bh=(h+0)/10 ∧ bg=(g+1)/10 ∧ bf=(f+0)/10)) :
    False := by
  rcases hi with rfl | rfl | rfl <;>
    rcases seam with ⟨hp,hbi,hbh,hbg,hbf⟩ | ⟨hbi,hbh,hbg,hbf⟩ <;> omega

theorem actual_selected_odd_exit_seam_exclusion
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
    L≠2*k+1 ∧ L≠2*k+2 ∧ (k+21≤L → 2*k+3≤L) := by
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
  have revH := (eThreeSevenFolded% reverse_frame)
    (columnSum h L) L k base.admissible_H hk
  rw [hHR] at revH
  have revG := (eThreeSevenFolded% reverse_frame)
    (columnSum g L) L k base.admissible_G hk
  rw [hGR] at revG
  have revF := (eThreeSevenFolded% reverse_frame)
    (columnSum f L) L k base.admissible_F hk
  rw [hFR] at revF
  have revE := (eThreeSevenFolded% reverse_frame)
    (columnSum e L) L k base.admissible_E hk
  rw [hER] at revE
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
  have noSeam : (L=2*k+1 ∨ L=2*k+2) → False := by
    intro hs
    apply seam_scalar (columnSum i L k) (columnSum h L k)
      (columnSum g L k) (columnSum f L k) (columnSum e L k)
      (DecimalDigits.carry (columnSum i L) (L-(k+1)))
      (DecimalDigits.carry (columnSum h L) (L-(k+1)))
      (DecimalDigits.carry (columnSum g L) (L-(k+1)))
      (DecimalDigits.carry (columnSum f L) (L-(k+1)))
      (DecimalDigits.carry (columnSum e L) (L-(k+1)))
      hvalues emI emH emG emF revI revH revG revF revE
    rcases hs with hs | hs
    · left
      have hcenter : L-1-k=k := by omega
      have hpar : columnSum i L k%2=0 := by
        unfold columnSum reflected
        rw [hcenter]
        omega
      have hcut : L-(k+1)=k := by omega
      exact ⟨hpar,by rw [hcut,hIL],by rw [hcut,hHL],
        by rw [hcut,hGL],by rw [hcut,hFL]⟩
    · right
      have hcut : L-(k+1)=k+1 := by omega
      refine ⟨?_,?_,?_,?_⟩
      · rw [hcut]
        change (columnSum i L k+DecimalDigits.carry (columnSum i L) k)/10=_
        rw [hIL]
      · rw [hcut]
        change (columnSum h L k+DecimalDigits.carry (columnSum h L) k)/10=_
        rw [hHL]
      · rw [hcut]
        change (columnSum g L k+DecimalDigits.carry (columnSum g L) k)/10=_
        rw [hGL]
      · rw [hcut]
        change (columnSum f L k+DecimalDigits.carry (columnSum f L) k)/10=_
        rw [hFL]
  refine ⟨fun h => noSeam (Or.inl h),fun h => noSeam (Or.inr h),?_⟩
  intro hwidth
  by_contra hsmall
  have hL1 : L≠2*k+1 := fun h => noSeam (Or.inl h)
  have hL2 : L≠2*k+2 := fun h => noSeam (Or.inr h)
  have hm20 : 20≤L-1-k := by omega
  have hmk : L-1-k<k := by omega
  have hmirror := base.admissible_I.2.2.2.1 k hk
  have hmirrorNine := (run (L-1-k) hm20 hmk).1
  rw [hmirrorNine] at hmirror
  rcases hvalues with h4 | h5 | h6 <;> omega

end Actual196SelectedOddNineExitSeamExclusion

#print axioms Actual196SelectedOddNineExitSeamExclusion.actual_selected_odd_exit_seam_exclusion
