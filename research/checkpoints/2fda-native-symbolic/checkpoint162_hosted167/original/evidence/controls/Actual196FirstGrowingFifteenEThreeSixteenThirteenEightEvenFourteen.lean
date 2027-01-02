import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyTwo

/-!
Retain the SAME original post-run history and remove its fourteen-valued
exits19 and21 using the existing incoming growing map. The exact base1
output bound is reused; no source-nine case or terminal witness is dropped.
All ten-valued exits19..22 and fourteen-valued exits20/22 remain open.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightEvenFourteen

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit
open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenBeforeTwentyThree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "postTenIncoming%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyTwo
    (`Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyTwo ++ n.getId)))

private theorem growing_base_one_upper
    (S L k p : Nat) (j I : Nat → Nat)
    (hj : Admissible S j) (hSL : S+1=L)
    (hmap : ∀ i, i<L → nextColumns j S i=I i)
    (hmode : DecimalDigits.carry j S=1)
    (hk0 : 0<k) (hk : k<S) (hp : p<2)
    (hprevious : j (k-1)=1+9*p)
    (hlower : DecimalDigits.carry j k=p) :
    I k≤11 := by
  have hz := (eThreeSevenFolded% port_bit) j S k hj
  have hreverse : SevenColumn.carry (1+9*p)
      (DecimalDigits.carry j (S-k))=p := by
    have hp01 : p=0 ∨ p=1 := by omega
    rcases hp01 with rfl | rfl <;>
      unfold SevenColumn.carry <;> omega
  have he := (eThreeSevenFolded% growing_emission) j S k hj hk hk0 hmode
  rw [hmap k (by omega),hprevious,hlower] at he
  have bound := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    1 p (I k) (j k) (DecimalDigits.carry j (S-k)) hp hz hreverse he
  exact bound.2

private theorem middle_odd_exit_upper
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (k : Nat) (hkValues : k=19 ∨ k=21) (hkL : k+1<L)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=8)
    (run : ∀ m, 19≤m → m<k → I m=9) :
    I k≤11 := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have hSL := incoming.width_ji
  have hkS : k<S := by omega
  have h18S : 18<S := by
    rcases hkValues with h19 | h21 <;> omega
  have first := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  obtain ⟨_saved,_hi14,hj14,_hh14,_hg14,_hf14,_he14,hi15,_tail⟩ := first
  have next := refine_sixteen_thirteen_next
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  obtain ⟨_hh17,_hg17,_hf17,_he17,_hir18,_hhr18,_hgr18,_hfr18,_her18,
    hi18,_following⟩ := next.2.2 hi17
  have hjl15 : DecimalDigits.carry j 15=1 := by
    change SevenColumn.carry (j 14) (DecimalDigits.carry j 14)=1
    rw [hj14]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1
      14 (by omega)
    unfold SevenColumn.carry
    omega
  obtain ⟨hj15,hjl16⟩ := (postTenIncoming% tracked_growing_step) S L 15 1 8
    1 j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    hj14 hjl15 hi15
  obtain ⟨hj16,hjl17⟩ := (postTenIncoming% tracked_growing_step) S L 16 8 5
    (DecimalDigits.carry j (S-15)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible)
    hj15 hjl16 hi16
  obtain ⟨hj17,hjl18⟩ := (postTenIncoming% tracked_growing_step) S L 17 5 3
    (DecimalDigits.carry j (S-16)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible)
    hj16 hjl17 hi17
  obtain ⟨hj18,hjl19⟩ := (postTenIncoming% tracked_growing_step) S L 18 3 1
    (DecimalDigits.carry j (S-17)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible)
    hj17 hjl18 hi18
  rcases hkValues with h19 | h21
  · subst k
    exact growing_base_one_upper S L 19
      (DecimalDigits.carry j (S-18)) j I
      incoming.j_admissible hSL incoming.map_ji incoming.grow_j
      (by decide) hkS
      ((eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible)
      hj18 hjl19
  · subst k
    obtain ⟨hj19,hjl20⟩ := (postTenIncoming% tracked_growing_step) S L 19 1 8
      (DecimalDigits.carry j (S-18)) j I
      incoming.j_admissible hSL incoming.map_ji incoming.grow_j
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
      ((eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible)
      hj18 hjl19 (run 19 (by decide) (by decide))
    obtain ⟨hj20,hjl21⟩ := (postTenIncoming% tracked_growing_step) S L 20 8 1
      (DecimalDigits.carry j (S-19)) j I
      incoming.j_admissible hSL incoming.map_ji incoming.grow_j
      (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
      ((eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible)
      hj19 hjl20 (run 20 (by decide) (by decide))
    exact growing_base_one_upper S L 21
      (DecimalDigits.carry j (S-20)) j I
      incoming.j_admissible hSL incoming.map_ji incoming.grow_j
      (by decide) hkS
      ((eThreeSevenFolded% port_bit) j S 20 incoming.j_admissible)
      hj20 hjl21

theorem original_sixteen_thirteen_eight_even_fourteen
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=8) :
    OriginalNineRunTwentySixExcludedHistory W t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum e L 16=9 ∧ columnSum e L 17=9 ∧ columnSum e L 18=9 ∧
    ∃ k, 19≤k ∧ k≤22 ∧ k+1<L ∧
      (columnSum i L k=10 ∨ columnSum i L k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧
      DecimalDigits.carry (columnSum h L) k=1 ∧
      DecimalDigits.carry (columnSum g L) k=1 ∧
      DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 19≤m → m<k →
        columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
        columnSum f L m=9 ∧ columnSum e L m=9 ∧
        DecimalDigits.carry (columnSum e L) (L-m)=0)
      ∧ (columnSum i L k=14 → k≤22)
      ∧ (columnSum i L k=14 → k=20 ∨ k=22) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenEightExitTwentyTwo.original_sixteen_thirteen_eight_exit_twenty_two
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,hfourteenBefore⟩ := old
  have evenExit : columnSum i L k=14 → k=20 ∨ k=22 := by
    intro hfourteen
    by_cases h20 : k=20
    · exact Or.inl h20
    by_cases h22 : k=22
    · exact Or.inr h22
    have oddExit : k=19 ∨ k=21 := by omega
    have witnesses := kept.2
    obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
      r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
      _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := witnesses
    have twelve := refine_fifteen_e_three_twelve_seven_twelfth
      R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
      (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
    have bound := middle_odd_exit_upper
      R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
      (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n twelve
      k oddExit hkL hi12 hi13 hi16 hi17
      (fun m hm19 hmk => (run m hm19 hmk).1)
    rw [hfourteen] at bound
    omega
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,hfourteenBefore,evenExit⟩

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightEvenFourteen.original_sixteen_thirteen_eight_even_fourteen

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightEvenFourteen
