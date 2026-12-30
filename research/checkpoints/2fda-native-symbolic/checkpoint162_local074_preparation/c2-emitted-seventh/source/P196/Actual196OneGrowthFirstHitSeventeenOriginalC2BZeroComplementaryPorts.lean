import P196.Actual196C2BZeroComplementaryPorts
import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEmittedWindow

/-!
Retain the complete original emitted-word history and remove only its
simultaneous-one delta/epsilon case through the SAME seventh-column maps.
The original FirstHitSegment remains the only final premise. All four
remaining port tuples, earlier witnesses and all b-one alternatives remain.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroComplementaryPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage
open Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroIncoming
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSixths
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneIncoming
open Actual196OneGrowthFirstHitSeventeenOriginalC2OuterBit
open Actual196C2BOneGrowingRestriction
open Actual196C2NineFourteenNineRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier
open Actual196C2TwoEightFourteenGrowing
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroGrowing
open Actual196C2BZeroGrowingTerminalRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroCoupled
open Actual196C2BZeroEmittedNine Actual196C2BZeroEmittedWindow
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEmittedNine
open Actual196OneGrowthFirstHitSeventeenRestriction
open Actual196OneGrowthFirstHitSeventeenWordCoupling

open Actual196C2BZeroComplementaryPorts
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEmittedWindow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def C2TerminalBZeroComplementarySource
    (t V j J L : Nat) (z y bd v u q r h arow p erow frow : Nat → Nat) : Prop :=
  ∃ digits K a b c n m,
    Canonical (orbit 196 (t-1)) digits K ∧
    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ m<2 ∧ 5≤K ∧ K+1=V ∧
    nextWidth (columnSum digits K) K=V ∧
    (∀ i, i<V → nextColumns (columnSum digits K) K i=columnSum z V i) ∧
    DecimalDigits.carry (columnSum digits K) K=1 ∧
    wordPrefix (columnSum digits K) 5=
      [10,4+9*a,5+9*b,7+9*c,2+j+9*n] ∧
    a=0 ∧ (b=0 → c=0 ∧ n=1) ∧
    DecimalDigits.carry (columnSum digits K) 1=1 ∧
    DecimalDigits.carry (columnSum digits K) 2=a ∧
    DecimalDigits.carry (columnSum digits K) 3=b ∧
    DecimalDigits.carry (columnSum digits K) 4=c ∧
    DecimalDigits.carry (columnSum digits K) 5=n ∧
    DecimalDigits.carry (columnSum digits K) (K-1)=a ∧
    DecimalDigits.carry (columnSum digits K) (K-2)=b ∧
    DecimalDigits.carry (columnSum digits K) (K-3)=c ∧
    DecimalDigits.carry (columnSum digits K) (K-4)=n ∧
    DecimalDigits.carry (columnSum digits K) (K-5)=m ∧
    SevenColumn.carry (columnSum digits K 4) m=n ∧
    9≤K ∧
    wordPrefix (columnSum digits K) 6 ∉
      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots ∧
    (b=0 → BZeroGrowingEarlier (t-1) K j digits) ∧
    (b=0 → BZeroSixthCases j (columnSum digits K 5)) ∧
    (b=1 → BOneIncomingHistory (t-1) K c digits) ∧
    (b=0 → BZeroGrowingEarlierReduced (t-1) K j digits) ∧
    (b=0 → BZeroGrowingEarlierForced (t-1) K j digits) ∧
    (b=0 → BZeroGrowingEarlierCoupled (t-1) K j digits) ∧
    (b=0 →
      EmittedNineFrame K V J (columnSum digits K) (columnSum z V)
        (columnSum y V) (columnSum bd V) (columnSum v V) (columnSum u J) ∧
      EmittedNineOuterFrame J (columnSum u J) (columnSum q J)
        (columnSum r J) (columnSum h J) (columnSum arow (J+1))) ∧
    (b=0 →
      EmittedNineWordFrame L J (columnSum p L) (columnSum erow L)
        (columnSum frow L) (columnSum arow L) (columnSum h J)
        (columnSum r J) (columnSum q J) (columnSum u J)) ∧
    (b=0 →
      EmittedComplementaryPortCases (columnSum u J 5)
        (DecimalDigits.carry (columnSum u J) (J-6))
        (DecimalDigits.carry (columnSum q J) (J-6))
        (DecimalDigits.carry (columnSum r J) (J-6)))

def OriginalC2BZeroComplementaryHistory
    (t L V J : Nat) (p erow frow arow h r q u v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalBZeroComplementarySource (t-11) V j J L z y b v u q r h arow p erow frow

theorem refine_original_c2_bzero_complementary_ports
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (outer : OriginalC2OuterBitFrame L s J a h r q u)
    (old : OriginalC2BZeroEmittedWindowHistory t L V J p e f a h r q u v) :
    OriginalC2BZeroComplementaryHistory t L V J p e f a h r q u v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow⟩ := hsource
  refine ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow,?_⟩
  intro hb0
  obtain ⟨_hs1,ha3,hh3,hr3,hq3,_huLower,_huUpper,_hqLower,_hqUpper,
    _hrLower,_hurev4,_hqrev4,_hrrev4⟩ := outer
  have hqp : wordPrefix (columnSum q J) 4=[2,13,9,3] := by
    simpa only [hq3] using history.second_prefix
  have hrp : wordPrefix (columnSum r J) 4=[5,6,9,7] := by
    simpa only [hr3] using history.first_prefix
  have hhp : wordPrefix (columnSum h J) 4=[10,12,18,15] := by
    simpa only [hh3] using history.current_large
  have hap : wordPrefix (columnSum a L) 4=[1,4,12,15] := by
    obtain ⟨ha0,ha1,ha2⟩ := history.previous.third_prefix
    change [columnSum a L 0,columnSum a L 1,columnSum a L 2,columnSum a L 3]=
      [1,4,12,15]
    rw [ha0,ha1,ha2,ha3]
  have hVJ := history.fourth_step
  exact emitted_four_port_cases K V J L (by omega) (by omega)
    hVJ history.boundary.width_step
    (columnSum digits K) (columnSum z V) (columnSum y V) (columnSum bd V)
    (columnSum v V) (columnSum u J) (columnSum q J) (columnSum r J)
    (columnSum h J) (columnSum a L) (columnSum f L) (columnSum e L) (columnSum p L)
    (hemitted hb0).1 (hwindow hb0)
    (canonical_admissible _ _ _ history.fourth)
    (canonical_admissible _ _ _ history.third)
    (canonical_admissible _ _ _ history.second)
    (canonical_admissible _ _ _ history.first)
    (canonical_admissible _ _ _ history.boundary.earlier)
    (canonical_admissible _ _ _ history.previous.third)
    (canonical_admissible _ _ _ history.previous.second)
    hqp hrp hhp hap history.fourth_mode history.third_mode history.second_mode
    history.first_mode history.boundary.mode history.previous.third_mode
    history.fourth_columns history.third_columns history.second_columns
    history.first_columns history.boundary.columns history.previous.third_columns

theorem original_c2_bzero_complementary_preserves_history
    (t L V J : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalC2BZeroComplementaryHistory t L V J p e f a h r q u v) :
    OriginalC2BZeroEmittedWindowHistory t L V J p e f a h r q u v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow,_hnew⟩ := hsource
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow⟩

structure IncomingSeventeenC2BZeroComplementary
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BZeroEmittedWindow t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BZeroComplementaryHistory (t-2) K V J p e f a h r q u v

theorem incoming_seventeen_c2_bzero_complementary
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BZeroEmittedWindow t W L K g d p) :
    IncomingSeventeenC2BZeroComplementary t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  have houter : IncomingSeventeenC2OuterBit t W L K g d p :=
    old.previous.previous.previous.previous.previous
  exact refine_original_c2_bzero_complementary_ports
    (t-2) K s J V p e f a h r q u v history
    (houter.original_c2_outer hg s J V e f a h r q u v history)
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bzero_complementary_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BZeroComplementary t W L K g d p) :
    IncomingSeventeenC2BZeroEmittedWindow t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bzero_complementary_ports
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BZeroComplementary t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bzero_emitted_window t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bzero_complementary t W L K g d p old⟩

#print axioms refine_original_c2_bzero_complementary_ports
#print axioms original_c2_bzero_complementary_preserves_history
#print axioms incoming_seventeen_c2_bzero_complementary
#print axioms incoming_seventeen_c2_bzero_complementary_preserves_history
#print axioms first_hit_k1_c2_bzero_complementary_ports

end Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroComplementaryPorts
