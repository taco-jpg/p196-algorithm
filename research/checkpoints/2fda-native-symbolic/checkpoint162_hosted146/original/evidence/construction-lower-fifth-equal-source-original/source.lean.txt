import P196.Actual196TwelveTwelveLowerFifthEqualSourceAncestry
import P196.Actual196FirstGrowingFifteenSelectedLowerSixth

/-!
The SAME selected lower-sixth ancestor retains its next two actual predecessors
with equal initial growing-source bits. Every complete preceding record body,
original witness, full map, width, strict age and unselected case is retained.
The old history copying and callback propagation receive zero arithmetic credit.
Both equal-bit cases and the other original residual family remain open.
-/
namespace Actual196FirstGrowingFifteenSelectedEqualSource

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196NineOneThirteenTwelveFourSixObstruction
open Actual196SixThirteenNineSevenSelectedSeventh
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeEightActual
open Actual196FirstGrowingFifteenEThreeEightFollowingCoupling
open Actual196FirstGrowingFifteenEThreeEightFollowingSuccessor
open Actual196FirstGrowingFifteenEThreeEightFollowingActual
open Actual196FirstGrowingFifteenEThreeEightNineExclusionActual
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual
open Actual196FirstGrowingFifteenSelectedSeventhAncestor
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenETwoOriginalAttachment
open Actual196FirstGrowingFifteenETwoHeadTailOriginal
open Actual196FirstGrowingFifteenETwoTenthOriginal
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenRemainingOriginal
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreePortsOriginal
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeNinthOriginal
open Actual196FirstGrowingFifteenEThreeSevenActual
open Actual196FirstGrowingFifteenEThreeSevenOriginal
open Actual196FirstGrowingFifteenEThreeEightOriginal
open Actual196FirstGrowingFifteenEThreeEightFollowingOriginal
open Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingOriginal
open Actual196FirstGrowingFifteenEThreeTwelvePositiveActual
open Actual196FirstGrowingFifteenEThreeTwelvePositiveOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationOriginal
open Actual196FirstGrowingFifteenSelectedSeventhActual
open Actual196SixThirteenEightTwelveSmallSeventhObstruction
open Actual196FirstGrowingFifteenSelectedSeventhAncestor
open Actual196FirstGrowingFifteenSelectedSeventhActual
open Actual196FirstGrowingFifteenSelectedSeventhOriginal
open Actual196TwelveTwelveUpperFifthThirdOneAncestry
open Actual196FirstGrowingFifteenSelectedUpperFifth
open Actual196SixThirteenFourEvenLowerBitIncoming
open Actual196FirstGrowingFifteenSelectedThreeFamily
open Actual196TwelveTwelveLowerBitUpperFifthAncestry
open Actual196FirstGrowingFifteenSelectedLowerBit
open Actual196FirstGrowingFifteenSelectedUpperFifthThirdOne
open Actual196FifteenZeroSixteenSixNineObstruction

open Actual196FirstGrowingFifteenSelectedLowerFifth
open Actual196TwelveTwelveLowerFifthSixthBound

open Actual196FirstGrowingFifteenSelectedLowerSixth
open Actual196TwelveTwelveLowerFifthEqualSourceAncestry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FourFifthEvenEqualSourceActualHistory
    (t L b : Nat) (d : Nat → Nat) : Prop :=
  FourFifthEvenLowerSixthActualHistory t L b d ∧
  FourFifthEvenLowerFifthActualHistory t L b d ∧
  FourFifthEvenUpperFifthThirdOneActualHistory t L b d ∧
  FourFifthEvenUpperFifthActualHistory t L b d ∧
  FourFifthEvenLowerBitActualHistory t L b d ∧
  ∃ u K e J g n,
    Canonical (orbit 196 (t-1)) u K ∧
    Canonical (orbit 196 ((t-1)-1)) e J ∧
    K=L ∧ J+1=K ∧ 8≤J ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum e J) J=K ∧
    (∀ j, j<L → nextColumns (columnSum u K) K j=columnSum d L j) ∧
    (∀ j, j<K → nextColumns (columnSum e J) J j=columnSum u K j) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧ g<2 ∧ n<2 ∧
    wordPrefix (columnSum u K) 6=[3,6,9,13,11,10+2*b] ∧
    wordPrefix (columnSum e J) 6=[12,12,15,7,4+9*g,6+2*b+9*n] ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    (g=1 → UpperFifthActualIncomingHistory ((t-1)-1) J b n e) ∧
    (g=1 → UpperFifthActualThirdOneHistory ((t-1)-1) J b n e) ∧
    g=0 ∧
    wordPrefix (columnSum e J) 6=[12,12,15,7,4,6+2*b+9*n] ∧
    n=0 ∧
    wordPrefix (columnSum e J) 6=[12,12,15,7,4,6+2*b] ∧
    LowerFifthEqualSourceActualHistory ((t-1)-1) J b e

theorem refine_four_fifth_even_equal_source_actual
    (t L b : Nat) (d : Nat → Nat)
    (old : FourFifthEvenLowerSixthActualHistory t L b d) :
    FourFifthEvenEqualSourceActualHistory t L b d := by
  obtain ⟨u,K,e,J,g,n,hu,he,hKL,hJK,hJ,hnextu,hnexte,hmapu,hmape,
    hng,hgrow,hg,hn,hup,hep,hageu,hagee,hupper,hthird,hg0,hep0,hn0,hep00⟩ :=
      old.2.2.2.2
  have hbase : FourFifthEvenLowerBitActualHistory t L b d := old.2.2.2.1
  have hb : b<2 := hbase.2.2.1
  have hequal := actual_lower_fifth_equal_source_history
    ((t-1)-1) J b e (by omega) hb he hep00
  exact ⟨old,old.1,old.2.1,old.2.2.1,hbase,u,K,e,J,g,n,hu,he,hKL,hJK,hJ,
    hnextu,hnexte,hmapu,hmape,hng,hgrow,hg,hn,hup,hep,hageu,hagee,
    hupper,hthird,hg0,hep0,hn0,hep00,hequal⟩

def SelectedSeventhEqualSourceActualAncestors
    (t L n : Nat) (r : Nat → Nat) : Prop :=
  SelectedSeventhLowerSixthActualAncestors t L n r ∧
  SelectedSeventhLowerFifthActualAncestors t L n r ∧
  SelectedSeventhUpperFifthThirdOneActualAncestors t L n r ∧
  SelectedSeventhUpperFifthActualAncestors t L n r ∧
  SelectedSeventhLowerBitActualAncestors t L n r ∧
  ∃ a A b B c C d D,
    Canonical (orbit 196 (t-1)) a A ∧
    Canonical (orbit 196 ((t-1)-1)) b B ∧
    Canonical (orbit 196 (((t-1)-1)-1)) c C ∧
    Canonical (orbit 196 ((((t-1)-1)-1)-1)) d D ∧
    A=L ∧ B=A ∧ C+1=B ∧ D=C ∧
    12≤A ∧ 12≤B ∧ 11≤C ∧ 11≤D ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    ((t-1)-1)-1<(t-1)-1 ∧
    (((t-1)-1)-1)-1<((t-1)-1)-1 ∧
    nextWidth (columnSum a A) A=L ∧
    nextWidth (columnSum b B) B=A ∧
    nextWidth (columnSum c C) C=B ∧
    nextWidth (columnSum d D) D=C ∧
    (∀ k, k<L → nextColumns (columnSum a A) A k=columnSum r L k) ∧
    (∀ k, k<A → nextColumns (columnSum b B) B k=columnSum a A k) ∧
    (∀ k, k<B → nextColumns (columnSum c C) C k=columnSum b B k) ∧
    (∀ k, k<C → nextColumns (columnSum d D) D k=columnSum c C k) ∧
    DecimalDigits.carry (columnSum a A) A=0 ∧
    DecimalDigits.carry (columnSum b B) B=0 ∧
    DecimalDigits.carry (columnSum c C) C=1 ∧
    DecimalDigits.carry (columnSum d D) D=0 ∧
    wordPrefix (columnSum a A) 7=[9,1,13,12,9,5,11+4*n] ∧
    (wordPrefix (columnSum b B) 7=[4,10,16,5,9,12,15+2*n] ∨
      wordPrefix (columnSum b B) 7=[4,10,16,5,14,12,5+2*n]) ∧
    SelectedGrowingSeventhCases n (columnSum c C) ∧
    SelectedRemainingSeventhCases n (columnSum d D) ∧
    SelectedRemainingThreeSeventhCases n (columnSum d D) ∧
    (∀ b0 : Nat, b0<2 →
      wordPrefix (columnSum d D) 6=[6,13,9,7,4,2+4*b0] →
      FourFifthEvenLowerBitActualHistory ((((t-1)-1)-1)-1) D b0 d) ∧
    (∀ b0 : Nat, b0<2 →
      wordPrefix (columnSum d D) 6=[6,13,9,7,4,2+4*b0] →
      FourFifthEvenUpperFifthActualHistory ((((t-1)-1)-1)-1) D b0 d) ∧
    (∀ b0 : Nat, b0<2 →
      wordPrefix (columnSum d D) 6=[6,13,9,7,4,2+4*b0] →
      FourFifthEvenUpperFifthThirdOneActualHistory ((((t-1)-1)-1)-1) D b0 d) ∧
    (∀ b0 : Nat, b0<2 →
      wordPrefix (columnSum d D) 6=[6,13,9,7,4,2+4*b0] →
      FourFifthEvenLowerFifthActualHistory ((((t-1)-1)-1)-1) D b0 d) ∧
    (∀ b0 : Nat, b0<2 →
      wordPrefix (columnSum d D) 6=[6,13,9,7,4,2+4*b0] →
      FourFifthEvenLowerSixthActualHistory ((((t-1)-1)-1)-1) D b0 d) ∧
    (∀ b0 : Nat, b0<2 →
      wordPrefix (columnSum d D) 6=[6,13,9,7,4,2+4*b0] →
      FourFifthEvenEqualSourceActualHistory ((((t-1)-1)-1)-1) D b0 d)

theorem refine_selected_seventh_equal_source_ancestors
    (t L n : Nat) (r : Nat → Nat)
    (old : SelectedSeventhLowerSixthActualAncestors t L n r) :
    SelectedSeventhEqualSourceActualAncestors t L n r := by
  obtain ⟨a,A,b,B,c,C,d,D,ha,hb,hc,hd,hAL,hBA,hCB,hDC,
    hA,hB,hC,hD,hagea,hageb,hagec,haged,hnexta,hnextb,hnextc,hnextd,
    hmapa,hmapb,hmapc,hmapd,hmodea,hmodeb,hmodec,hmoded,
    hpa,hpb,hpc,hpd,hthree,hlower,hupper,hthird,hlowerFifth,hlowerSixth⟩ :=
      old.2.2.2.2
  have hnew : ∀ b0 : Nat, b0<2 →
      wordPrefix (columnSum d D) 6=[6,13,9,7,4,2+4*b0] →
      FourFifthEvenEqualSourceActualHistory ((((t-1)-1)-1)-1) D b0 d := by
    intro b0 hb0 hp
    exact refine_four_fifth_even_equal_source_actual
      ((((t-1)-1)-1)-1) D b0 d (hlowerSixth b0 hb0 hp)
  exact ⟨old,old.1,old.2.1,old.2.2.1,old.2.2.2.1,a,A,b,B,c,C,d,D,ha,hb,hc,hd,
    hAL,hBA,hCB,hDC,hA,hB,hC,hD,hagea,hageb,hagec,haged,
    hnexta,hnextb,hnextc,hnextd,hmapa,hmapb,hmapc,hmapd,
    hmodea,hmodeb,hmodec,hmoded,hpa,hpb,hpc,hpd,hthree,
    hlower,hupper,hthird,hlowerFifth,hlowerSixth,hnew⟩

def FifteenSelectedEqualSourceActualHistory
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat) : Prop :=
  FifteenSelectedLowerSixthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
  FifteenSelectedLowerFifthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
  FifteenSelectedUpperFifthThirdOneActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
  FifteenSelectedUpperFifthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
  FifteenSelectedLowerBitActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
  ∃ j S q K ba bb bc bd be bf bg bh,
    Canonical (orbit 196 (tI-1)) j S ∧
    Canonical (orbit 196 ((tI-1)-1)) q K ∧
    14≤S ∧ 13≤K ∧ tI-1<tI ∧ (tI-1)-1<tI-1 ∧
    S+1=L ∧ K+1=S ∧
    nextWidth (columnSum j S) S=L ∧
    nextWidth (columnSum q K) K=S ∧
    (∀ k, k<L → nextColumns (columnSum j S) S k=columnSum i L k) ∧
    (∀ k, k<S → nextColumns (columnSum q K) K k=columnSum j S k) ∧
    DecimalDigits.carry (columnSum j S) S=1 ∧
    DecimalDigits.carry (columnSum q K) K=1 ∧
    FifteenTwoGrowingFrame K S L
      (columnSum q K) (columnSum j S) (columnSum i L) ba bb bc bd be bf bg bh ∧
    FifteenHeadEighteenActualExtension ((tI-1)-1) K S L
      q j i ba bb bc bd be bf bg bh ∧
    FifteenEThreePortsFrame K S L N M V v
      (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh ∧
    ∃ r R x y z v0 w n,
      Canonical (orbit 196 (((tI-1)-1)-1)) r R ∧ 12≤R ∧
      ((tI-1)-1)-1<(tI-1)-1 ∧
      R+1=K ∧ nextWidth (columnSum r R) R=K ∧
      (∀ k, k<K → nextColumns (columnSum r R) R k=columnSum q K k) ∧
      DecimalDigits.carry (columnSum r R) R=1 ∧
      FifteenHeadEighteenNextFrame R K S L
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        ba bb bc bd be bf bg bh x y z v0 w n ∧
      (bc=0 → bd=0 → w=0 → y+v0=1) ∧
      FifteenEThreeNinthFrame R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n ∧
      (columnSum i L 7=11 → columnSum i L 8=8 →
        FifteenEThreeEightFollowingFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n) ∧
      (columnSum i L 7=11 → columnSum i L 8=8 → columnSum c V 8=9 →
        columnSum i L 9=9 ∧ columnSum h L 9=9 ∧ columnSum g L 9=0 ∧
        columnSum f L 9=1 ∧ columnSum e L 9=4 ∧ columnSum a N 9=14 ∧
        columnSum p M 9=11 ∧ columnSum c V 9=9 ∧
        DecimalDigits.carry (columnSum g L) (L-10)=0 ∧
        DecimalDigits.carry (columnSum f L) (L-10)=1) ∧
      (columnSum i L 7=11 → columnSum i L 8=8 →
        FifteenEThreeEightTwelveIncomingFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n) ∧
      (columnSum i L 7=11 → columnSum i L 8=8 → columnSum i L 9=5 →
        DecimalDigits.carry (columnSum i L) (L-10)=1 →
        FifteenEThreeTwelveFiveEleventhFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n) ∧
      (columnSum i L 7=11 → columnSum i L 8=8 → columnSum i L 9=5 →
        DecimalDigits.carry (columnSum i L) (L-10)=1 →
        FifteenEThreeTwelveFiveDownstreamFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n) ∧
      (columnSum i L 7=11 → columnSum i L 8=8 → columnSum i L 9=5 →
        DecimalDigits.carry (columnSum i L) (L-10)=1 →
        columnSum c V 9=9 → columnSum c V 11=9 →
        FifteenEThreeTwelveFiveNineContinuationFrame R K S L N M V v
          (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
          (columnSum h L) (columnSum g L) (columnSum f L)
          (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
          ba bb bc bd be bf bg bh x y z v0 w n) ∧
      (bc=1 → bd=0 → x=0 → y=0 →
        SelectedSeventhActualAncestors (((tI-1)-1)-1) R n r) ∧
      (bc=1 → bd=0 → x=0 → y=0 →
        SelectedSeventhThreeFamilyActualAncestors (((tI-1)-1)-1) R n r) ∧
      (bc=1 → bd=0 → x=0 → y=0 →
        SelectedSeventhLowerBitActualAncestors (((tI-1)-1)-1) R n r) ∧
      (bc=1 → bd=0 → x=0 → y=0 →
        SelectedSeventhUpperFifthActualAncestors (((tI-1)-1)-1) R n r) ∧
      (bc=1 → bd=0 → x=0 → y=0 →
        SelectedSeventhUpperFifthThirdOneActualAncestors (((tI-1)-1)-1) R n r) ∧
      (bc=1 → bd=0 → x=0 → y=0 →
        SelectedSeventhLowerFifthActualAncestors (((tI-1)-1)-1) R n r) ∧
      (bc=1 → bd=0 → x=0 → y=0 →
        SelectedSeventhLowerSixthActualAncestors (((tI-1)-1)-1) R n r) ∧
      (bc=1 → bd=0 → x=0 → y=0 →
        SelectedSeventhEqualSourceActualAncestors (((tI-1)-1)-1) R n r)

theorem refine_fifteen_selected_equal_source_actual
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (old : FifteenSelectedLowerSixthActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s) :
    FifteenSelectedEqualSourceActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s := by
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    frame,extension,ports,r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,hguard,ninth,following,hnext,incoming,eleventh,downstream,
    continuation,ancestors,threeAncestors,lowerAncestors,upperAncestors,
    thirdAncestors,lowerFifthAncestors,lowerSixthAncestors⟩ := old.2.2.2.2
  have hnew : bc=1 → bd=0 → x=0 → y=0 →
      SelectedSeventhEqualSourceActualAncestors (((tI-1)-1)-1) R n r := by
    intro hbc hbd hx hy
    exact refine_selected_seventh_equal_source_ancestors
      (((tI-1)-1)-1) R n r (lowerSixthAncestors hbc hbd hx hy)
  exact ⟨old,old.1,old.2.1,old.2.2.1,old.2.2.2.1,j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    hj,hq,hS,hK,hagej,hageq,hSL,hKS,hnextj,hnextq,hmapj,hmapq,hgrowj,hgrowq,
    frame,extension,ports,r,R,x,y,z,v0,w,n,hr,hR,hager,hRK,hnextr,hmapr,
    hgrowr,head,hguard,ninth,following,hnext,incoming,eleventh,downstream,
    continuation,ancestors,threeAncestors,lowerAncestors,upperAncestors,
    thirdAncestors,lowerFifthAncestors,lowerSixthAncestors,hnew⟩

def FirstGrowingFifteenSelectedEqualSourceHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingFifteenSelectedLowerSixthHistory t L N M V v e a p c ∧
  FirstGrowingFifteenSelectedLowerFifthHistory t L N M V v e a p c ∧
  FirstGrowingFifteenSelectedUpperFifthThirdOneHistory t L N M V v e a p c ∧
  FirstGrowingFifteenSelectedUpperFifthHistory t L N M V v e a p c ∧
  FirstGrowingFifteenSelectedLowerBitHistory t L N M V v e a p c ∧
  ∃ f g h i,
    SameNongrowingSixStep t L e f
      [18,13,5,4,9,16+v] [9,6,12,11,14,7+v] ∧
    SameNongrowingSixStep (t-1) L f g
      [9,6,12,11,14,7+v] [4,13,5,15,16,13] ∧
    SameNongrowingSixStep (t-2) L g h
      [4,13,5,15,16,13] [2,6,12,17,7,16] ∧
    SameNongrowingSixStep (t-3) L h i
      [2,6,12,17,7,16] [1,3,6,8,13,17] ∧
    FirstGrowingEighthRestriction L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    ((v=0 ∧ columnSum i L 6=15 ∧
        9≤columnSum i L 7 ∧ columnSum i L 7≤14) ∨
     (v=0 ∧ columnSum i L 6=16 ∧ columnSum i L 7=9) ∨
     (v=1 ∧ columnSum i L 6=16 ∧ 9≤columnSum i L 7) ∨
     (v=1 ∧ columnSum i L 6=17 ∧
       (columnSum i L 7=8 ∨ columnSum i L 7=9 ∨ 14≤columnSum i L 7))) ∧
    (columnSum i L 6=15 → FifteenIncomingHistory (t-3-1) L i) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoBranchAttachment (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoHeadTailBranch (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoTenthBranch (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6≠2) ∧
    (columnSum i L 6=15 →
      FifteenRemainingFrame L N M V v
        (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)) ∧
    (columnSum i L 6=15 →
      FifteenRemainingTerminalFrame L N M V v
        (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      columnSum e L 6=3 ∧ (columnSum i L 7=10 ∨ columnSum i L 7=11)) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeActualIncomingHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeNinthActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeSevenActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeEightActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeEightFollowingActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeEightTwelveActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeEightTwelveIncomingActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeTwelvePositiveActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeTwelveFivePortsActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeTwelveFiveEleventhActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeTwelveFiveDownstreamActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeTwelveFiveNineContinuationActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenSelectedSeventhActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenSelectedThreeFamilyActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenSelectedLowerBitActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenSelectedUpperFifthActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenSelectedUpperFifthThirdOneActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenSelectedLowerFifthActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenSelectedLowerSixthActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenSelectedEqualSourceActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s)

theorem refine_first_growing_fifteen_selected_equal_source
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (old : FirstGrowingFifteenSelectedLowerSixthHistory t L N M V v e a p c) :
    FirstGrowingFifteenSelectedEqualSourceHistory t L N M V v e a p c := by
  obtain ⟨f,g,h,i,hF,hG,hH,hI,restriction,hcases,
    hin,he2,hhead,htenth,hnot,hremaining,hterminal,hactualcases,hports,hninth,hseven,
    height,hfollowing,htwelve,hincoming,hpositive,hfive,heleventh,hdownstream,
    hnine,hselected,hthree,hlower,hupper,hthird,hlowerFifth,hlowerSixth⟩ :=
      old.2.2.2.2
  have hnew : ∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenSelectedEqualSourceActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s := by
    intro K W s original hi15
    exact refine_fifteen_selected_equal_source_actual
      t (t-3-1) L N M V K W v i h g f e a p c s
      (hlowerSixth K W s original hi15)
  exact ⟨old,old.1,old.2.1,old.2.2.1,old.2.2.2.1,f,g,h,i,hF,hG,hH,hI,restriction,hcases,
    hin,he2,hhead,htenth,hnot,hremaining,hterminal,hactualcases,hports,hninth,hseven,
    height,hfollowing,htwelve,hincoming,hpositive,hfive,heleventh,hdownstream,
    hnine,hselected,hthree,hlower,hupper,hthird,hlowerFifth,hlowerSixth,hnew⟩

end Actual196FirstGrowingFifteenSelectedEqualSource

#print axioms Actual196FirstGrowingFifteenSelectedEqualSource.refine_four_fifth_even_equal_source_actual
#print axioms Actual196FirstGrowingFifteenSelectedEqualSource.refine_selected_seventh_equal_source_ancestors
#print axioms Actual196FirstGrowingFifteenSelectedEqualSource.refine_fifteen_selected_equal_source_actual
#print axioms Actual196FirstGrowingFifteenSelectedEqualSource.refine_first_growing_fifteen_selected_equal_source
