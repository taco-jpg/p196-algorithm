import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneFixedReturnOuter
import P196.Actual196C2BOneFixedReturnBitZero

/-!
The complete original first-hit record and SAME g,d,p witnesses remain.
In the selected inner b0 fixed return, the SAME sixth/seventh-column maps
exclude only the sixth14 and upper reverse-sixth1 combination. The returning
sixth is therefore1 or2 and its original outer bit j is0.
The sixth14 witness with the other upper port remains; both original incoming
modes and all other earlier cases remain in the full previous record.
No original entrance, age or width assumption is added.
Native verification has not started.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BOneFixedReturnBitZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage
open Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion
open Actual196OneGrowthFirstHitSeventeenOriginalC2SourceRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroIncoming
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSixths
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneIncoming
open Actual196OneGrowthFirstHitSeventeenOriginalC2OuterBit
open Actual196C2BOneGrowingRestriction
open Actual196C2NineFourteenNineRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier
open Actual196C2TwoEightFourteenGrowing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroGrowing
open Actual196C2BOneFifthCoupling

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneFifths
open Actual196C2BOneSixthCoupling

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixths
open Actual196C2BOneGrowingEarlier

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlier
open Actual196C2BOneNongrowingEarlier

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneBothEarlier
open Actual196C2BOneNongrowingFirstPort

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneFirstPort
open Actual196C2BOneNongrowingSecondPort

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSecondPort
open Actual196C2BOneNongrowingLowFourth



open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneLowFourth
open Actual196C2BOneNongrowingFixedReturn


open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneFixedReturn
open Actual196C2BOneFixedReturnLowerMode

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneFixedReturnLower
open Actual196C2BOneFixedReturnOuterCoupling

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneFixedReturnOuter
open Actual196C2BOneFixedReturnBitZero

def C2TerminalBOneFixedReturnBitZeroSource (t V j : Nat) (z : Nat → Nat) : Prop :=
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
    (b=1 → BOneFifthHistory (t-1) K j c n digits) ∧
    (b=1 → BOneSixthCases j c n (columnSum digits K 5) ∧
      DecimalDigits.carry (columnSum z V) (V-5)=1 ∧
      9+2*j≤columnSum z V 5) ∧
    (b=1 → BOneFifthEarlierHistory (t-1) K j c n digits)
    ∧ (b=1 → BOneBothEarlierHistory (t-1) K j c n digits)
    ∧ (b=1 → BOneFirstPortHistory (t-1) K j c n digits)
    ∧ (b=1 → BOneSecondPortHistory (t-1) K j c n digits)
    ∧ (b=1 → BOneLowFourthHistory (t-1) K j c n digits)
    ∧ (b=1 → BOneFixedReturnHistory (t-1) K j c n digits)
    ∧ (b=1 → BOneFixedReturnLowerHistory (t-1) K j c n digits) ∧
    (b=1 → BOneFixedReturnOuterHistory (t-1) K j c n digits) ∧
    (b=1 → BOneFixedReturnBitZeroHistory (t-1) K j c n digits)

def OriginalC2BOneFixedReturnBitZeroHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalBOneFixedReturnBitZeroSource (t-11) V j z

private theorem refine_terminal_bone_fixed_return_bit_zero
    (t V j : Nat) (z : Nat → Nat)
    (old : C2TerminalBOneFixedReturnOuterSource t V j z) :
    C2TerminalBOneFixedReturnBitZeroSource t V j z := by
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,hboth,
    hfirst,hsecond,hlowfourth,hfixedreturn,hfixedlower,hfixedouter⟩ := old
  refine ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,hboth,
    hfirst,hsecond,hlowfourth,hfixedreturn,hfixedlower,hfixedouter,?_⟩
  intro hb1
  exact refine_bone_fixed_return_bit_zero_history (t-1) K j c n digits
    (hfixedouter hb1)

theorem refine_original_c2_bone_fixed_return_bit_zero
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneFixedReturnOuterHistory t V v) :
    OriginalC2BOneFixedReturnBitZeroHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    refine_terminal_bone_fixed_return_bit_zero (t-11) V j z hsource⟩

theorem original_c2_bone_fixed_return_bit_zero_preserves_history
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2BOneFixedReturnBitZeroHistory t V v) :
    OriginalC2BOneFixedReturnOuterHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,hboth,
    hfirst,hsecond,hlowfourth,hfixedreturn,hfixedlower,hfixedouter,_hnew⟩ := hsource
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,hboth,
    hfirst,hsecond,hlowfourth,hfixedreturn,hfixedlower,hfixedouter⟩

structure IncomingSeventeenC2BOneFixedReturnBitZero
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BOneFixedReturnOuter t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BOneFixedReturnBitZeroHistory (t-2) V v

theorem incoming_seventeen_c2_bone_fixed_return_bit_zero
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneFixedReturnOuter t W L K g d p) :
    IncomingSeventeenC2BOneFixedReturnBitZero t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  exact refine_original_c2_bone_fixed_return_bit_zero (t-2) V v
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bone_fixed_return_bit_zero_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BOneFixedReturnBitZero t W L K g d p) :
    IncomingSeventeenC2BOneFixedReturnOuter t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bone_fixed_return_bit_zero
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneFixedReturnBitZero t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bone_fixed_return_outer t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bone_fixed_return_bit_zero t W L K g d p old⟩

#print axioms refine_original_c2_bone_fixed_return_bit_zero
#print axioms original_c2_bone_fixed_return_bit_zero_preserves_history
#print axioms incoming_seventeen_c2_bone_fixed_return_bit_zero
#print axioms incoming_seventeen_c2_bone_fixed_return_bit_zero_preserves_history
#print axioms first_hit_k1_c2_bone_fixed_return_bit_zero

end Actual196OneGrowthFirstHitSeventeenOriginalC2BOneFixedReturnBitZero
