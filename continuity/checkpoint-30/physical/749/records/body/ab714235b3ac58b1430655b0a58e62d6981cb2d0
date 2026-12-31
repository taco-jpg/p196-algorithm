import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth
import P196.Actual196C2BOneHNineOuterLowNinthHistory

/-!
Preserve the entire original small-ninth FirstHitSegment result.
The same nested parent's ninth column is now at most two under the
unchanged three zero-return ports and the same two zero parent bits.
Every old record, witness, map, incoming alternative and port case is
retained. These lifts are exact identifier adaptations of the preceding
SmallNinth wrapper with zero independent helper credit.
The original-history prerequisites remain separately pending.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth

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
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneInnerSixthNine
open Actual196C2BOneInnerNineSeventhHistory
open Actual196C2BOneHFourteenExcludedHistory
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineSeventh
open Actual196C2BOneHNineOuterSeventhHistory
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSeventh
open Actual196C2BOneHNineOuterEighthHistory
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterEighth
open Actual196C2BOneHNineOuterEighthParentHistory
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterEighthParent
open Actual196C2BOneHNineOuterNinthHistory
open Actual196C2BOneHNineOuterLowNinthHistory
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterSmallNinth

set_option autoImplicit false
set_option Elab.async false

def C2TerminalBOneHNineOuterLowNinthSource (t V j : Nat) (z : Nat → Nat) : Prop :=
  C2TerminalBOneHNineOuterSmallNinthSource t V j z ∧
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
    (b=1 → BOneFixedReturnBitZeroHistory (t-1) K j c n digits) ∧
    (b=1 → BOneFixedReturnFourteenHistory (t-1) K j c n digits) ∧
    (b=1 → BOneFixedReturnNineHistory (t-1) K j c n digits) ∧
    (b=1 → BOneNineParentLowNinthHistory (t-1) K j c n digits)

def OriginalC2BOneHNineOuterLowNinthHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2BOneHNineOuterSmallNinthHistory t V v ∧
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalBOneHNineOuterLowNinthSource (t-11) V j z

structure IncomingSeventeenC2BOneHNineOuterLowNinth
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BOneHNineOuterSmallNinth t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BOneHNineOuterLowNinthHistory (t-2) V v

private theorem refine_terminal_bone_hnine_outer_low_ninth
    (t V j : Nat) (z : Nat → Nat)
    (old : C2TerminalBOneHNineOuterSmallNinthSource t V j z) :
    C2TerminalBOneHNineOuterLowNinthSource t V j z := by
  have hSaved := old
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,hboth,
    hfirst,hsecond,hlowfourth,hfixedreturn,hfixedlower,hfixedouter,hfixedbitzero,
    hfixedfourteen,hfixednine,hseventh⟩ := old.2
  refine ⟨hSaved,digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,hboth,
    hfirst,hsecond,hlowfourth,hfixedreturn,hfixedlower,hfixedouter,hfixedbitzero,
    hfixedfourteen,hfixednine,?_⟩
  intro hb1
  exact refine_bone_nine_parent_low_ninth_history (t-1) K j c n digits
    (hseventh hb1)

theorem refine_original_c2_bone_hnine_outer_low_ninth
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneHNineOuterSmallNinthHistory t V v) :
    OriginalC2BOneHNineOuterLowNinthHistory t V v := by
  have hSaved := old
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old.2
  exact ⟨hSaved,hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    refine_terminal_bone_hnine_outer_low_ninth (t-11) V j z hsource⟩

theorem original_c2_bone_hnine_outer_low_ninth_preserves_history
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2BOneHNineOuterLowNinthHistory t V v) :
    OriginalC2BOneHNineOuterSmallNinthHistory t V v :=
  history.1

theorem incoming_seventeen_c2_bone_hnine_outer_low_ninth
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneHNineOuterSmallNinth t W L K g d p) :
    IncomingSeventeenC2BOneHNineOuterLowNinth t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  exact refine_original_c2_bone_hnine_outer_low_ninth (t-2) V v
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bone_hnine_outer_low_ninth_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BOneHNineOuterLowNinth t W L K g d p) :
    IncomingSeventeenC2BOneHNineOuterSmallNinth t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bone_hnine_outer_low_ninth
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneHNineOuterLowNinth t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bone_hnine_outer_small_ninth t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bone_hnine_outer_low_ninth t W L K g d p old⟩

#print axioms refine_original_c2_bone_hnine_outer_low_ninth
#print axioms original_c2_bone_hnine_outer_low_ninth_preserves_history
#print axioms incoming_seventeen_c2_bone_hnine_outer_low_ninth
#print axioms incoming_seventeen_c2_bone_hnine_outer_low_ninth_preserves_history
#print axioms first_hit_k1_c2_bone_hnine_outer_low_ninth

end Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHNineOuterLowNinth
