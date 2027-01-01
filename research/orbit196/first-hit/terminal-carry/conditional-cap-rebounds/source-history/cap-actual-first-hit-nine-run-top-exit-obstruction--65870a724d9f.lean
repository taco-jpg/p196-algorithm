import Lean
import P196.CapActualFirstHitNineRunWidthBudget

/-! The original k=42 exit is excluded using its fixed C11 boundary and
three forced nongrowing steps. Earlier generic interval and width results
are reused without new credit; every old original witness is retained. -/
namespace CapActualFirstHitNineRunTopExitObstruction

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "topExitWidthPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunWidthBudget
    (`CapActualFirstHitNineRunWidthBudget ++ n.getId)))

macro "topExitLengthPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunLengthBound
    (`CapActualFirstHitNineRunLengthBound ++ n.getId)))

private theorem nongrowing_small_head
    (q : Nat → Nat) (L b : Nat) (ha : Admissible L q)
    (hmode : carry q L=0) (hhead : q 0≤b) (hb : b≤8) :
    nextColumns q L 0≤2*b+1 := by
  have hr := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have he := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hmode
  simp only [carry,Nat.add_zero,Nat.sub_zero] at he
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
  omega

private theorem high_forward_carry
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hi : i<L) (hhigh : 10≤q i) : carry q (i+1)=1 := by
  change SevenColumn.carry (q i) (DecimalDigits.carry q i)=1
  exact (eThreeEightAccepted% high_column_carry) (q i) (DecimalDigits.carry q i)
    hhigh (ha.2.2.1 i hi)
    (Nat.lt_succ_of_le (carry_bounded q L ha.2.2.1 i (by omega)))

private theorem nongrowing_eighteen_cell
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hmode : carry q L=0) (hi0 : 0<i) (hi : i+1<L)
    (hprev : 10≤q (i-1)) (hhere : q i=18) (hnext : 10≤q (i+1)) :
    nextColumns q L i=18 := by
  have hlow := high_forward_carry q L (i-1) ha (by omega) hprev
  have hlowIndex : (i-1)+1=i := by omega
  rw [hlowIndex] at hlow
  have hmirror : 10≤q (L-2-i) := by
    have hs := ha.2.2.2.1 (i+1) hi
    have hindex : L-1-(i+1)=L-2-i := by omega
    rw [hindex] at hs
    rw [← hs]
    exact hnext
  have hhigh := high_forward_carry q L (L-2-i) ha (by omega) hmirror
  have hhighIndex : (L-2-i)+1=L-1-i := by omega
  rw [hhighIndex] at hhigh
  have he := folded_emission_no_overflow q L i (by omega) ha.2.2.2.1 hmode
  rw [hhere,hlow,hhigh] at he
  simpa only [Nat.reduceAdd,Nat.reduceMod] using he

private theorem nongrowing_eighteen_large
    (q : Nat → Nat) (L i : Nat) (ha : Admissible L q)
    (hmode : carry q L=0) (hi : i<L) (hhere : q i=18) :
    10≤nextColumns q L i := by
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hr := carry_bounded q L ha.2.2.1 (L-1-i) (by omega)
  have he := folded_emission_no_overflow q L i hi ha.2.2.2.1 hmode
  rw [hhere] at he
  have hlmod : (18+carry q i)%10=8+carry q i := by omega
  have hrmod : (18+carry q (L-1-i))%10=8+carry q (L-1-i) := by omega
  rw [hlmod,hrmod] at he
  omega

private theorem three_nongrowing_boundary_block
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 42<L) (hhead : q 0=1) (h11 : q 11=10)
    (hblock : ∀ i, 12≤i → i<42 → q i=18) :
    (iterPairs q L 3).1=L ∧
    (∀ i, 13≤i → i≤38 → (iterPairs q L 3).2 i=18) := by
  have hmode0 : carry q L=0 :=
    outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by
    simp only [nextWidth,hmode0,if_pos]
  let q1 := nextColumns q L
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0] at h
    exact h
  have hhead1 : q1 0≤3 := by
    exact nongrowing_small_head q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 :=
    outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by
    simp only [nextWidth,hmode1,if_pos]
  let q2 := nextColumns q1 L
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1] at h
    exact h
  have hhead2 : q2 0≤7 := by
    exact nongrowing_small_head q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 :=
    outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by
    simp only [nextWidth,hmode2,if_pos]
  let q3 := nextColumns q2 L
  have hblock1 : ∀ i, 12≤i → i≤40 → q1 i=18 := by
    intro i hi hi40
    apply nongrowing_eighteen_cell q L i ha hmode0 (by omega) (by omega)
    · by_cases hi12 : i=12
      · subst i
        simpa only [Nat.reduceSub,h11] using (show (10:Nat)≤10 by decide)
      · rw [hblock (i-1) (by omega) (by omega)]
        decide
    · exact hblock i hi (by omega)
    · rw [hblock (i+1) (by omega) (by omega)]
      decide
  have hblock2 : ∀ i, 13≤i → i≤39 → q2 i=18 := by
    intro i hi hi39
    apply nongrowing_eighteen_cell q1 L i ha1 hmode1 (by omega) (by omega)
    · rw [hblock1 (i-1) (by omega) (by omega)]
      decide
    · exact hblock1 i (by omega) (by omega)
    · rw [hblock1 (i+1) (by omega) (by omega)]
      decide
  have hlarge2 : 10≤q2 12 :=
    nongrowing_eighteen_large q1 L 12 ha1 hmode1 (by omega)
      (hblock1 12 (by decide) (by decide))
  have hblock3 : ∀ i, 13≤i → i≤38 → q3 i=18 := by
    intro i hi hi38
    apply nongrowing_eighteen_cell q2 L i ha2 hmode2 (by omega) (by omega)
    · by_cases hi13 : i=13
      · subst i
        simpa only [Nat.reduceSub] using hlarge2
      · rw [hblock2 (i-1) (by omega) (by omega)]
        decide
    · exact hblock2 i hi (by omega)
    · rw [hblock2 (i+1) (by omega) (by omega)]
      decide
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,q2)=(L,q2)
    rw [hw1]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,q3)=(L,q3)
    rw [hw2]
  rw [hi3]
  exact ⟨rfl,hblock3⟩

private theorem original_fortytwo_impossible
    (tau W F t V : Nat) (g final c : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (hc : Canonical (orbit 196 (t+3)) c V)
    (htime : t+21=tau) (hV : 42<V) (hGain : V+4≤W)
    (hhead : columnSum c V 0=1) (h11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j<42 → columnSum c V j=18) : False := by
  obtain ⟨hthreeWidth,hthreeBlock⟩ :=
    three_nongrowing_boundary_block (columnSum c V) V
      (canonical_admissible _ _ _ hc) hV hhead h11 hblock
  have hcan : Canonical (value c V) c V :=
    ⟨hc.1,hc.2.1,hc.2.2.1,rfl⟩
  obtain ⟨d,hd,hrep⟩ :=
    iterPairs_representation (value c V) c (columnSum c V) V 3 hcan
      (fun _ _ => rfl)
  rw [hthreeWidth] at hd hrep
  have hdActual : Canonical (orbit 196 (t+6)) d V := by
    have h := hd
    rw [hc.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have hdBlock : ∀ i, 13≤i → i≤38 → columnSum d V i=18 := by
    intro i hi hi38
    rw [hrep i (by omega)]
    exact hthreeBlock i hi hi38
  have incoming := segment0.incoming
  have htime' : tau-1=(t+6)+14 := by omega
  rw [htime',LychrelCertificates.orbit_add,← hdActual.2.2.2] at incoming
  have hdCan : Canonical (value d V) d V :=
    ⟨hdActual.1,hdActual.2.1,hdActual.2.2.1,rfl⟩
  obtain ⟨e,he,hfuture⟩ :=
    iterPairs_representation (value d V) d (columnSum d V) V 14 hdCan
      (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ := canonical_unique he incoming
  have hfutureW := hfuture
  have hdigitsW := hdigits
  rw [hwidth] at hfutureW hdigitsW
  have hcolumns : ∀ j, j<W →
      (iterPairs (columnSum d V) V 14).2 j=columnSum g W j := by
    intro j hj
    rw [← hfutureW j hj]
    simp only [columnSum,reflected]
    rw [hdigitsW j hj,hdigitsW (W-1-j) (by omega)]
  have hprop := (topExitWidthPrior% eighteen_iter_width_interval)
    (columnSum d V) V 13 38 14 (canonical_admissible _ _ _ hdActual)
    (by omega) hdBlock
  rw [hwidth] at hprop
  have h27 : columnSum g W 27=18 := by
    rw [← hcolumns 27 (by omega)]
    exact hprop.2 27 (by decide) (by omega)
  have h28 : columnSum g W 28=18 := by
    rw [← hcolumns 28 (by omega)]
    exact hprop.2 28 (by decide) (by omega)
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  have hleft : columnSum g W 27≠9 := by rw [h27]; decide
  have hright : columnSum g W (27+1)≠9 := by
    simpa only [Nat.reduceAdd,h28] using (show (18:Nat)≠9 by decide)
  have hb := growing_low_ordinary_weight_bound (columnSum g W) W 27
    (canonical_admissible _ _ _ segment0.incoming) hlow (by omega) hleft hright
  simp only [Nat.reduceAdd,h27,h28,digitWeight,Nat.reduceMod,Nat.reduceDiv] at hb
  omega


def OriginalNineRunLowerExitHistory
    (W t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  OriginalNineRunWidthHistory W t tI L N M V K0 W0 v i h g f e a p c s ∧
  ∀ k, 16≤k → k+1<L →
    DecimalDigits.carry (columnSum e L) (L-k)=0 →
    (∀ m, 16≤m → m<k → columnSum e L m=9) →
    k%2=0 → k≤40

theorem original_nine_run_exit_below_fortytwo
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
    OriginalNineRunLowerExitHistory W t tI L N M V K0 W0 v i h g f e a p c s := by
  have old := original_nine_run_exit_width_budget tau W F t tI L N M V K0 W0 v
    gFinal final i h g f e a p c s segment0 frame time0 history
    hi7 hi8 hi9 hi12 hi13
  refine ⟨old,?_⟩
  intro k hk16 hkL hEr run heven
  have bound := old.2 k hk16 hkL hEr run
  by_cases hk : k≤40
  · exact hk
  have hk42 : k=42 := by
    have hb := bound.2.2 heven
    omega
  subst k
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have hC11 : columnSum c V 11=10 :=
    (eleven hi7 hi8 hi9).terminal_eleventh.2.2.1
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
  have hErun : ∀ m, 12≤m → m<42 → columnSum e L m=9 := by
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
  have hArun := (topExitLengthPrior% nine_interval_to_eighteen) (columnSum e L) (columnSum a N)
    L N 42 base.admissible_E frame.width_EA frame.mode_E frame.map_EA
    hk16 hkL hA12 hEr hErun
  have hPrun := (topExitLengthPrior% growing_eighteen_interval) (columnSum a N) (columnSum p M)
    N M 42 base.admissible_A frame.width_AP frame.mode_A frame.map_AP
    (by have hw := frame.width_EA; omega) hP12 hArun
  have hCrun := (topExitLengthPrior% growing_eighteen_interval) (columnSum p M) (columnSum c V)
    M V 42 base.admissible_P frame.width_PC frame.mode_P frame.map_PC
    (by have hw1 := frame.width_EA; have hw2 := frame.width_AP; omega) hC12 hPrun
  have hC0 : columnSum c V 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) frame.prefix_C
  exact False.elim (original_fortytwo_impossible tau W F t V gFinal final c
    segment0 frame.c_actual time0
    (by
      have hw1 := frame.width_EA
      have hw2 := frame.width_AP
      have hw3 := frame.width_PC
      omega) bound.1 hC0 hC11 hCrun)

theorem original_firstp_nine_run_below_fortytwo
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
        OriginalNineRunLowerExitHistory W
          ((tau-19)-2) tI U N P V R S v i h q f e a p c s) := by
  have linked := first_hit_first_family_original_link
    tau W F P V R S v g final p c s segment0 old
  obtain ⟨e,a,U,N,ht,hage,htime,frame,eighth,successor⟩ := old.2
  refine ⟨linked,e,a,U,N,⟨ht,hage,htime,frame,eighth,successor⟩,?_⟩
  intro tI i h q f history hi7 hi8 hi9 hi12 hi13
  exact original_nine_run_exit_below_fortytwo tau W F ((tau-19)-2) tI U N P V R S v
    g final i h q f e a p c s segment0 frame (by omega) history
    hi7 hi8 hi9 hi12 hi13

end CapActualFirstHitNineRunTopExitObstruction

#print axioms CapActualFirstHitNineRunTopExitObstruction.original_nine_run_exit_below_fortytwo
#print axioms CapActualFirstHitNineRunTopExitObstruction.original_firstp_nine_run_below_fortytwo
