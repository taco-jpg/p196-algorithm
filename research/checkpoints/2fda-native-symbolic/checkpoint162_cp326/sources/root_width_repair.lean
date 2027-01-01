import Lean
import P196.CapActualFirstHitNineRunLengthBound

/-! A width-sensitive bound for the same original NineRunExit witness.
The earlier interval and canonical-join infrastructure retain their attribution.
Only growing steps change the right-end loss; original histories stay intact. -/
namespace CapActualFirstHitNineRunWidthBudget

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
open CapActualFirstHitNineRunLengthBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "widthBudgetPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunLengthBound
    (`CapActualFirstHitNineRunLengthBound ++ n.getId)))

private theorem eighteen_iter_width_interval
    (q : Nat → Nat) (L a b n : Nat) (ha : Admissible L q)
    (hb : b<L) (hblock : ∀ i, a≤i → i≤b → q i=18) :
    L≤(iterPairs q L n).1 ∧
    (∀ i, a+n≤i → i+n+L≤b+(iterPairs q L n).1 →
      (iterPairs q L n).2 i=18) := by
  induction n with
  | zero =>
      refine ⟨Nat.le_refl L,?_⟩
      intro i hia hib
      change i+L≤b+L at hib
      exact hblock i (by omega) (by omega)
  | succ n ih =>
      obtain ⟨hwidth,hprevious⟩ := ih
      let Q := (iterPairs q L n).2
      let K := (iterPairs q L n).1
      have hadm : Admissible K Q := iterPairs_admissible q L n ha
      have hprior : ∀ i, a+n≤i → i+n+L≤b+K → Q i=18 := hprevious
      have hLK : L≤K := hwidth
      change L≤nextWidth Q K ∧
        (∀ i, a+(n+1)≤i → i+(n+1)+L≤b+nextWidth Q K →
          nextColumns Q K i=18)
      by_cases hzero : carry Q K=0
      · have hw : nextWidth Q K=K := by
          simp only [nextWidth,hzero,if_pos]
        rw [hw]
        refine ⟨hLK,?_⟩
        intro i hia hib
        exact (widthBudgetPrior% eighteen_next_cell) Q K i hadm
          (by omega) (by omega)
          (hprior (i-1) (by omega) (by omega))
          (hprior i (by omega) (by omega))
          (hprior (i+1) (by omega) (by omega))
      · have htop := carry_bounded Q K hadm.2.2.1 K (by omega)
        have hone : carry Q K=1 := by omega
        have hw : nextWidth Q K=K+1 := by
          simp only [nextWidth,if_neg hzero]
        rw [hw]
        refine ⟨by omega,?_⟩
        intro i hia hib
        have hprev : Q (i-1)=18 := hprior (i-1) (by omega) (by omega)
        have hhere : Q i=18 := hprior i (by omega) (by omega)
        have hindex : (i-1)+1=i := by omega
        have hleft : Q (i-1)≠9 := by rw [hprev]; decide
        have hright : Q ((i-1)+1)≠9 := by rw [hindex,hhere]; decide
        have he := ordinary_adjacent_emission Q K (i-1) hadm hone
          (by omega) hleft hright
        rw [hindex,hprev,hhere] at he
        simpa only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] using he

private theorem original_seventeen_step_width_budget
    (tau W F t V k : Nat) (g final c : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (hc : Canonical (orbit 196 (t+3)) c V)
    (htime : t+21=tau) (hkV : k<V)
    (hblock : ∀ j, 12≤j → j<k → columnSum c V j=18) :
    V+4≤W ∧ k+W≤V+47 := by
  have incoming := segment0.incoming
  have htime' : tau-1=(t+3)+17 := by omega
  rw [htime',LychrelCertificates.orbit_add,← hc.2.2.2] at incoming
  have hcan : Canonical (value c V) c V :=
    ⟨hc.1,hc.2.1,hc.2.2.1,rfl⟩
  obtain ⟨e,he,hrep⟩ :=
    iterPairs_representation (value c V) c (columnSum c V) V 17 hcan
      (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ := canonical_unique he incoming
  have hrepW := hrep
  have hdigitsW := hdigits
  rw [hwidth] at hrepW hdigitsW
  have hcolumns : ∀ j, j<W →
      (iterPairs (columnSum c V) V 17).2 j=columnSum g W j := by
    intro j hj
    rw [← hrepW j hj]
    simp only [columnSum,reflected]
    rw [hdigitsW j hj,hdigitsW (W-1-j) (by omega)]
  have hGrowth := DecimalWidthGrowth.width_lower_bound (columnSum c V) V 17
    (canonical_admissible _ _ _ hc)
  rw [hwidth] at hGrowth
  have hGain : V+4≤W := by omega
  refine ⟨hGain,?_⟩
  by_cases hk : k+W≤V+47
  · exact hk
  have hprop := eighteen_iter_width_interval (columnSum c V) V 12 (k-1) 17
    (canonical_admissible _ _ _ hc) (by omega)
    (fun j hja hjb => hblock j hja (by omega))
  have hpropW := hprop
  rw [hwidth] at hpropW
  have hVW : V≤W := by
    have hw := hprop.1
    simpa only [hwidth] using hw
  have h29 : columnSum g W 29=18 := by
    rw [← hcolumns 29 (by omega)]
    exact hpropW.2 29 (by omega) (by omega)
  have h30 : columnSum g W 30=18 := by
    rw [← hcolumns 30 (by omega)]
    exact hpropW.2 30 (by omega) (by omega)
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  have hleft : columnSum g W 29≠9 := by rw [h29]; decide
  have hright : columnSum g W (29+1)≠9 := by
    simpa only [Nat.reduceAdd,h30] using (show (18:Nat)≠9 by decide)
  have hb := growing_low_ordinary_weight_bound (columnSum g W) W 29
    (canonical_admissible _ _ _ segment0.incoming) hlow (by omega) hleft hright
  simp only [Nat.reduceAdd,h29,h30,digitWeight,Nat.reduceMod,Nat.reduceDiv] at hb
  omega

def OriginalNineRunWidthHistory
    (W t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunBoundedHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
  ∀ k, 16≤k → k+1<L →
    DecimalDigits.carry (columnSum e L) (L-k)=0 →
    (∀ m, 16≤m → m<k → columnSum e L m=9) →
    V+4≤W ∧ k+W≤V+47 ∧ (k%2=0 → k≤42)

theorem original_nine_run_exit_width_budget
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) :
    OriginalNineRunWidthHistory W t tI L N M V K0 W0 v i h g f e a p c s := by
  have prior := original_nine_run_exit_bounded tau W F t tI L N M V K0 W0 v
    gFinal final i h g f e a p c s segment0 frame time0 history
    hi7 hi8 hi9 hi12 hi13
  refine ⟨prior,?_⟩
  intro k hk16 hkL hEr run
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
  have fourteen := refine_fourteen_arm R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12
  obtain ⟨_oldFourteen,_incomingFourteen,_hH12,_hG12,_hF12,hE12,hA12,hP12,hC12,hnext13⟩ := fourteen
  have hE13 : columnSum e L 13=9 := by
    rcases hnext13 with h9 | h10 | h11 | h14
    · have hv := h9.1
      omega
    · exact h10.2.2.2.2
    · have hv := h11.1
      omega
    · have hv := h14.1
      omega
  have parity := refine_fourteen_ten_nine_run_parity R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  obtain ⟨_kept,_hI14,_hJ14,_hH14,_hG14,_hF14,hE14,_hI15,
    _hH15,_hG15,_hF15,hE15,_hIR16,_hHR16,_hGR16,_hFR16,_hER16,
    _h16L,_hcases,_exit⟩ := parity
  have hErun : ∀ m, 12≤m → m<k → columnSum e L m=9 := by
    intro m hm hmk
    by_cases h12 : m=12
    · simpa only [h12] using hE12
    by_cases h13 : m=13
    · simpa only [h13] using hE13
    by_cases h14 : m=14
    · simpa only [h14] using hE14
    by_cases h15 : m=15
    · simpa only [h15] using hE15
    exact run m (by omega) hmk
  have hArun := (widthBudgetPrior% nine_interval_to_eighteen) (columnSum e L) (columnSum a N)
    L N k base.admissible_E frame.width_EA frame.mode_E frame.map_EA
    hk16 hkL hA12 hEr hErun
  have hPrun := (widthBudgetPrior% growing_eighteen_interval) (columnSum a N) (columnSum p M)
    N M k base.admissible_A frame.width_AP frame.mode_A frame.map_AP
    (by have hw := frame.width_EA; omega) hP12 hArun
  have hCrun := (widthBudgetPrior% growing_eighteen_interval) (columnSum p M) (columnSum c V)
    M V k base.admissible_P frame.width_PC frame.mode_P frame.map_PC
    (by have hw1 := frame.width_EA; have hw2 := frame.width_AP; omega) hC12 hPrun
  have hbound := original_seventeen_step_width_budget tau W F t V k
    gFinal final c segment0 frame.c_actual time0
    (by
      have hw1 := frame.width_EA
      have hw2 := frame.width_AP
      have hw3 := frame.width_PC
      omega) hCrun
  exact ⟨hbound.1,hbound.2,by intro heven; omega⟩

theorem original_firstp_nine_run_width_budget
    (tau W F P V R S v : Nat) (g final p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v p c s) :
    OriginalFirstHitFirstFamilyLink tau W F P V R S v g final p c s ∧
    ∃ e a U N,
      (2≤tau-19 ∧ (tau-19)-2<tau-19 ∧ ((tau-19)-2)+7=(tau-19)+5 ∧
        FirstGrowingActualFrame ((tau-19)-2) U N P V v e a p c ∧
        FirstGrowingActualEighthHistory ((tau-19)-2) U N P V v e a p c ∧
        OriginalFifthActualSuccessorHistory ((tau-19)-2) R S s) ∧
      (∀ (tI : Nat) (i h q f : Nat → Nat),
        FifteenEThreeTwelveSevenElevenActualHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s →
        columnSum i U 7=11 → columnSum i U 8=8 → columnSum i U 9=7 →
        columnSum i U 12=14 → columnSum i U 13=10 →
        OriginalNineRunWidthHistory W
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s) := by
  have linked := first_hit_first_family_original_link
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨e,a,U,N,ht,hage,htime,frame,eighth,successor⟩ := old.2
  refine ⟨linked,e,a,U,N,⟨ht,hage,htime,frame,eighth,successor⟩,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_exit_width_budget tau W F ((tau-19)-2) tI U N P V R S v
    g final i h q f e a p c s segment0 frame (by omega) history
    hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunWidthBudget

#print axioms CapActualFirstHitNineRunWidthBudget.original_nine_run_exit_width_budget
#print axioms CapActualFirstHitNineRunWidthBudget.original_firstp_nine_run_width_budget
