import P196.CapActualFirstHitFirstFamilyZeroSixthLink
import P196.Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
import P196.Actual196OneGrowthFirstHitWord

/-!
The SAME I12=14/I13=10 original branch already has a common finite nine
interval and an even first exit. Its E/A/P/C maps force an interval of
eighteens in the SAME C witness. C is seventeen ordinary steps before
the ORIGINAL growing-low incoming witness. An eighteen interval loses
at most one cell at each end per step; two surviving adjacent eighteens
contradict the accepted ordinary adjacent-weight bound.

The resulting exit bound is k<=46. No occurrence or minimum run-length
premise is added to the original branch, no earlier GrowingLow predicate
is asserted, and all exit values and the complete previous history remain.
The original FirstP wrapper derives its own time identity from the old
record and preserves the entire old witness tuple and original segment.
-/
namespace CapActualFirstHitNineRunLengthBound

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem carry_after_eighteen
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : i<L) (hq : q i=18) : carry q (i+1)=1 := by
  have hb := carry_bounded q L ha.2.2.1 i (by omega)
  change (q i+carry q i)/10=1
  rw [hq]
  omega

private theorem eighteen_next_cell
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi0 : 0<i) (hi : i+1<L)
    (hprev : q (i-1)=18) (hhere : q i=18) (hnext : q (i+1)=18) :
    nextColumns q L i=18 := by
  have htop := carry_bounded q L ha.2.2.1 L (by omega)
  by_cases hc : carry q L=0
  · have hlow := carry_after_eighteen q L (i-1) ha (by omega) hprev
    have hlowIndex : (i-1)+1=i := by omega
    rw [hlowIndex] at hlow
    have hmirror : q (L-2-i)=18 := by
      have hs := ha.2.2.2.1 (i+1) hi
      have hindex : L-1-(i+1)=L-2-i := by omega
      rw [hindex] at hs
      exact hs.symm.trans hnext
    have hhigh := carry_after_eighteen q L (L-2-i) ha (by omega) hmirror
    have hhighIndex : (L-2-i)+1=L-1-i := by omega
    rw [hhighIndex] at hhigh
    have he := folded_emission_no_overflow q L i (by omega) ha.2.2.2.1 hc
    rw [hhere,hlow,hhigh] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  · have hc1 : carry q L=1 := by omega
    have hindex : (i-1)+1=i := by omega
    have hleft : q (i-1)≠9 := by rw [hprev]; decide
    have hright : q ((i-1)+1)≠9 := by rw [hindex,hhere]; decide
    have he := ordinary_adjacent_emission q L (i-1) ha hc1
      (by omega) hleft hright
    rw [hindex,hprev,hhere] at he
    simpa only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] using he

private theorem eighteen_iter_interval
    (q : Nat → Nat) (L a b n : Nat) (ha : Admissible L q)
    (hb : b<L) (hblock : ∀ i, a≤i → i≤b → q i=18) :
    L≤(iterPairs q L n).1 ∧
    (∀ i, a+n≤i → i+n≤b → (iterPairs q L n).2 i=18) := by
  induction n with
  | zero =>
      refine ⟨Nat.le_refl L,?_⟩
      intro i hia hib
      exact hblock i (by omega) (by omega)
  | succ n ih =>
      obtain ⟨hwidth,hprevious⟩ := ih
      have hadm := iterPairs_admissible q L n ha
      have hnextWidth : (iterPairs q L n).1≤
          nextWidth (iterPairs q L n).2 (iterPairs q L n).1 := by
        unfold nextWidth
        split <;> omega
      change L≤nextWidth (iterPairs q L n).2 (iterPairs q L n).1 ∧
        (∀ i, a+(n+1)≤i → i+(n+1)≤b →
          nextColumns (iterPairs q L n).2 (iterPairs q L n).1 i=18)
      refine ⟨by omega,?_⟩
      intro i hia hib
      exact eighteen_next_cell (iterPairs q L n).2 (iterPairs q L n).1 i
        hadm (by omega) (by omega)
        (hprevious (i-1) (by omega) (by omega))
        (hprevious i (by omega) (by omega))
        (hprevious (i+1) (by omega) (by omega))

private theorem zero_carry_nine_interval
    (q : Nat → Nat) (a n : Nat) (hzero : carry q a=0)
    (h9 : ∀ j, j<n → q (a+j)=9) : carry q (a+n)=0 := by
  revert h9
  induction n with
  | zero =>
      intro _h9
      simpa only [Nat.add_zero] using hzero
  | succ n ih =>
      intro h9
      have hprevious := ih (fun j hj => h9 j (by omega))
      have hindex : a+(n+1)=(a+n)+1 := by omega
      rw [hindex]
      change (q (a+n)+carry q (a+n))/10=0
      rw [h9 n (by omega),hprevious]
      rfl

private theorem nine_interval_to_eighteen
    (E A : Nat → Nat) (L N k : Nat) (ha : Admissible L E)
    (hwidth : L+1=N) (hmode : carry E L=1)
    (hmap : ∀ j, j<N → nextColumns E L j=A j)
    (hk : 16≤k) (hinside : k+1<L)
    (hA12 : A 12=18) (hback : carry E (L-k)=0)
    (h9 : ∀ j, 12≤j → j<k → E j=9) :
    ∀ j, 12≤j → j<k → A j=18 := by
  have hforward : carry E 12=0 := by
    have hb := carry_bounded E L ha.2.2.1 12 (by omega)
    have he := folded_emission_overflow E L 12 (by omega) hmode
    rw [hmap 12 (by omega),hA12,h9 12 (by omega) (by omega)] at he
    have hdigit : extended E L (L-12)≤9 := by
      rw [extended,if_pos (by omega),output]
      have hm := Nat.mod_lt (E (L-12)+carry E (L-12)) (by decide : 0<10)
      omega
    by_cases hz : carry E 12=0
    · exact hz
    · have hone : carry E 12=1 := by omega
      rw [hone] at he
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega
  intro j hj hjk
  by_cases hj12 : j=12
  · simpa only [hj12] using hA12
  have hjgt : 12<j := by omega
  have hforwardj : carry E j=0 := by
    have hz := zero_carry_nine_interval E 12 (j-12) hforward
      (fun m hm => h9 (12+m) (by omega) (by omega))
    have hindex : 12+(j-12)=j := by omega
    simpa only [hindex] using hz
  have hreversej : carry E (L-j)=0 := by
    have hz := zero_carry_nine_interval E (L-k) ((L-j)-(L-k)) hback (by
      intro m hm
      have hidx : (L-k)+m<L := by omega
      rw [ha.2.2.2.1 ((L-k)+m) hidx]
      exact h9 (L-1-((L-k)+m)) (by omega) (by omega))
    have hindex : (L-k)+((L-j)-(L-k))=L-j := by omega
    simpa only [hindex] using hz
  have hmirror := ha.2.2.2.1 (j-1) (by omega)
  have hmirrorIndex : L-1-(j-1)=L-j := by omega
  rw [hmirrorIndex] at hmirror
  have he := folded_emission_overflow E L j (by omega) hmode
  rw [hmap j (by omega),h9 j hj hjk,hforwardj] at he
  rw [extended,if_pos (by omega),output,hreversej,← hmirror,
    h9 (j-1) (by omega) (by omega)] at he
  simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using he

private theorem growing_eighteen_interval
    (q r : Nat → Nat) (L N k : Nat) (ha : Admissible L q)
    (hwidth : L+1=N) (hmode : carry q L=1)
    (hmap : ∀ j, j<N → nextColumns q L j=r j)
    (hk : k<L) (hfirst : r 12=18)
    (hblock : ∀ j, 12≤j → j<k → q j=18) :
    ∀ j, 12≤j → j<k → r j=18 := by
  intro j hj hjk
  by_cases hj12 : j=12
  · simpa only [hj12] using hfirst
  have hprev := hblock (j-1) (by omega) (by omega)
  have hhere := hblock j hj hjk
  have hindex : (j-1)+1=j := by omega
  have hleft : q (j-1)≠9 := by rw [hprev]; decide
  have hright : q ((j-1)+1)≠9 := by rw [hindex,hhere]; decide
  have he := ordinary_adjacent_emission q L (j-1) ha hmode
    (by omega) hleft hright
  rw [hindex,hmap j (by omega),hprev,hhere] at he
  simpa only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] using he

private theorem original_seventeen_step_eighteen_bound
    (tau W F t V k : Nat) (g final c : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (hc : Canonical (orbit 196 (t+3)) c V)
    (htime : t+21=tau) (hkV : k<V)
    (hblock : ∀ j, 12≤j → j<k → columnSum c V j=18) :
    k≤47 := by
  by_cases hk : k≤47
  · exact hk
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
  have hprop := eighteen_iter_interval (columnSum c V) V 12 (k-1) 17
    (canonical_admissible _ _ _ hc) (by omega)
    (fun j hja hjb => hblock j hja (by omega))
  have hVW : V≤W := by
    have hw := hprop.1
    simpa only [hwidth] using hw
  have h29 : columnSum g W 29=18 := by
    rw [← hcolumns 29 (by omega)]
    exact hprop.2 29 (by omega) (by omega)
  have h30 : columnSum g W 30=18 := by
    rw [← hcolumns 30 (by omega)]
    exact hprop.2 30 (by omega) (by omega)
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  have hleft : columnSum g W 29≠9 := by rw [h29]; decide
  have hright : columnSum g W (29+1)≠9 := by
    simpa only [Nat.reduceAdd,h30] using (show (18:Nat)≠9 by decide)
  have hb := growing_low_ordinary_weight_bound (columnSum g W) W 29
    (canonical_admissible _ _ _ segment0.incoming) hlow (by omega) hleft hright
  simp only [Nat.reduceAdd,h29,h30,digitWeight,Nat.reduceMod,Nat.reduceDiv] at hb
  omega

/-- The entire accepted actual history and its complete even-exit tuple
remain, with only the bound k<=46 appended to that SAME exit witness. -/
def OriginalNineRunBoundedHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧ columnSum i L 14=5 ∧ columnSum i L 15=9 ∧
    16<L ∧ (columnSum i L 16=9 ∨ columnSum i L 16=12 ∨
      columnSum i L 16=13 ∨ columnSum i L 16=14) ∧
    (∃ k, 16≤k ∧ k+1<L ∧ ((columnSum i L) k=12 ∨ (columnSum i L) k=13 ∨ (columnSum i L) k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧ DecimalDigits.carry (columnSum h L) k=1 ∧ DecimalDigits.carry (columnSum g L) k=0 ∧ DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧ DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=1 ∧ DecimalDigits.carry (columnSum f L) (L-k)=0 ∧ DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 16≤m → m<k → (columnSum i L) m=9 ∧ (columnSum h L) m=9 ∧ (columnSum g L) m=9 ∧ (columnSum f L) m=9 ∧ (columnSum e L) m=9) ∧ k%2=0 ∧ k≤46)

theorem original_nine_run_exit_bounded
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
    OriginalNineRunBoundedHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  have saved := history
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
  obtain ⟨_kept,hI14,_hJ14,_hH14,_hG14,_hF14,hE14,hI15,
    _hH15,_hG15,_hF15,hE15,_hIR16,_hHR16,_hGR16,_hFR16,_hER16,
    h16L,hcases,exit⟩ := parity
  obtain ⟨k,hk16,hkL,hkcases,hIl,hHl,hGl,hFl,hIr,hHr,hGr,hFr,hEr,run,heven⟩ := exit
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
    exact (run m (by omega) hmk).2.2.2.2
  have hArun := nine_interval_to_eighteen (columnSum e L) (columnSum a N)
    L N k base.admissible_E frame.width_EA frame.mode_E frame.map_EA
    hk16 hkL hA12 hEr hErun
  have hPrun := growing_eighteen_interval (columnSum a N) (columnSum p M)
    N M k base.admissible_A frame.width_AP frame.mode_A frame.map_AP
    (by have hw := frame.width_EA; omega) hP12 hArun
  have hCrun := growing_eighteen_interval (columnSum p M) (columnSum c V)
    M V k base.admissible_P frame.width_PC frame.mode_P frame.map_PC
    (by have hw1 := frame.width_EA; have hw2 := frame.width_AP; omega) hC12 hPrun
  have hbound := original_seventeen_step_eighteen_bound tau W F t V k
    gFinal final c segment0 frame.c_actual time0
    (by
      have hw1 := frame.width_EA
      have hw2 := frame.width_AP
      have hw3 := frame.width_PC
      omega) hCrun
  refine ⟨saved,hI14,hI15,h16L,hcases,k,hk16,hkL,hkcases,
    hIl,hHl,hGl,hFl,hIr,hHr,hGr,hFr,hEr,run,heven,?_⟩
  omega

/-- The original FirstP entrance supplies both the SAME E/A/P/C witnesses
and the time t+21=tau. The original record and its whole old tuple remain;
the new callback only bounds the already selected actual I9=7 exit. -/
theorem original_firstp_nine_run_bounded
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
        OriginalNineRunBoundedHistory
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s) := by
  have linked := first_hit_first_family_original_link
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨e,a,U,N,ht,hage,htime,frame,eighth,successor⟩ := old.2
  refine ⟨linked,e,a,U,N,⟨ht,hage,htime,frame,eighth,successor⟩,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_exit_bounded tau W F ((tau-19)-2) tI U N P V R S v
    g final i h q f e a p c s segment0 frame (by omega) history
    hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunLengthBound

#print axioms CapActualFirstHitNineRunLengthBound.original_nine_run_exit_bounded
#print axioms CapActualFirstHitNineRunLengthBound.original_firstp_nine_run_bounded
