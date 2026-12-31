import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn
import P196.Actual196C2BOneOriginalTerminalHighReturnSuccessor

/-! Original FirstHit-only composition. Preserve the complete preceding
record and join the original SAME S to the retained actual high-return frame.
All outer alternatives and incoming modes remain. No earlier FirstHit is asserted. -/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor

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
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroGrowing
open Actual196C2BOneFifthCoupling
open Actual196C2BOneSixthCoupling
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneAcceptedMaps
open Actual196C2BOneGrowingEarlier
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEarlierMaps
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualSuccessor
open Actual196C2BOneJZeroEarlierActualSixth
open Actual196C2BOneOriginalTerminalSixthZero
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthZero
open Actual196C2BOneOriginalTerminalSixthGrowing

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixthGrowing
open Actual196C2BOneOriginalTerminalGrowingSecondBit

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingSecondBit
open Actual196C2BOneOriginalTerminalGrowingHighReturn

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingHighReturn
open Actual196C2BOneOriginalTerminalActualHighReturn

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneActualHighReturn
open Actual196C2BOneOriginalTerminalHighReturnSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BOneFifthHighReturnSuccessorCases
    (t L j c n : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    6≤K ∧ t-1<t ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
      wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n K (columnSum e K)) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
      wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
      BOneGrowingEarlierFrame (t-1) K j n e ∧
      (j=0 → ∀ tau, t=tau+7 →
        OriginalFifthActualSuccessorHistory tau K L d) ∧
      (j=0 → ∀ u, BOneGrowingEarlierHistory (t-1) K 0 u e → u=0 →
        OriginalGrowingSixthZeroHistory (t-1) K 0 0 e)))
    ∧ (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
      ∀ u, BOneGrowingEarlierHistory (t-1) K 0 u e → u=0 →
        OriginalGrowingSixthGrowingHistory (t-1) K 0 0 e)
    ∧ (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
      ∀ u, BOneGrowingEarlierHistory (t-1) K 0 u e → u=0 →
        OriginalGrowingSecondBitHistory (t-1) K 0 0 e)
    ∧ (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
      ∀ u, BOneGrowingEarlierHistory (t-1) K 0 u e → u=0 →
        OriginalGrowingHighReturnHistory (t-1) K 0 0 e)
    ∧ (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
      ∀ u, BOneGrowingEarlierHistory (t-1) K 0 u e → u=0 →
        OriginalGrowingActualHighReturnHistory (t-1) K 0 0 e)
    ∧ (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
      ∀ u, BOneGrowingEarlierHistory (t-1) K 0 u e → u=0 →
        OriginalGrowingActualSuccessorHistory (t-1) K L 0 0 e d)

theorem refine_bone_fifth_high_return_successor_cases
    (t L j c n : Nat) (d : Nat → Nat)
    (old : BOneFifthActualHighReturnCases t L j c n d) :
    BOneFifthHighReturnSuccessorCases t L j c n d := by
  obtain ⟨e,K,he,hK,hage,hw,hcols,hmodes,hgrowing,hsecond,hreturn,hactual⟩ := old
  have hnew : DecimalDigits.carry (columnSum e K) K=1 → j=0 →
      ∀ u, BOneGrowingEarlierHistory (t-1) K 0 u e → u=0 →
        OriginalGrowingActualSuccessorHistory (t-1) K L 0 0 e d := by
    intro hmode hj0 u hearlier hu0
    have hsuccessor : ∀ tau, (t-1)+1=tau+7 →
        OriginalFifthActualSuccessorHistory tau K L d := by
      intro tau htime
      rcases hmodes with hng | hgr
      · have hng0 := hng.1
        omega
      · obtain ⟨_hc,_hg,_hKL,_hp,_hframe,hsucc,_hsixth⟩ := hgr
        apply hsucc hj0 tau
        omega
    exact refine_original_growing_actual_successor (t-1) K L 0 0 e d
      (hactual hmode hj0 u hearlier hu0) hsuccessor
  exact ⟨e,K,he,hK,hage,hw,hcols,hmodes,hgrowing,hsecond,hreturn,hactual,hnew⟩

theorem bone_fifth_high_return_successor_cases_preserves
    (t L j c n : Nat) (d : Nat → Nat)
    (h : BOneFifthHighReturnSuccessorCases t L j c n d) :
    BOneFifthActualHighReturnCases t L j c n d := by
  obtain ⟨e,K,he,hK,hage,hw,hcols,hmodes,hgrowing,hsecond,hreturn,hactual,_hnew⟩ := h
  exact ⟨e,K,he,hK,hage,hw,hcols,hmodes,hgrowing,hsecond,hreturn,hactual⟩

def C2TerminalBOneHighReturnSuccessorSource (t V j : Nat) (z : Nat → Nat) : Prop :=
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
    ∧ (b=1 → BOneFifthActualSuccessorCases (t-1) K j c n digits)
    ∧ (b=1 → BOneFifthSixthZeroCases (t-1) K j c n digits)
    ∧ (b=1 → BOneFifthSixthGrowingCases (t-1) K j c n digits)
    ∧ (b=1 → BOneFifthGrowingSecondBitCases (t-1) K j c n digits)
    ∧ (b=1 → BOneFifthGrowingHighReturnCases (t-1) K j c n digits)
    ∧ (b=1 → BOneFifthActualHighReturnCases (t-1) K j c n digits)
    ∧ (b=1 → BOneFifthHighReturnSuccessorCases (t-1) K j c n digits)

def OriginalC2BOneHighReturnSuccessorHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalBOneSixthZeroSource (t-11) V j z
    ∧ C2TerminalBOneSixthGrowingSource (t-11) V j z
    ∧ C2TerminalBOneGrowingSecondBitSource (t-11) V j z
    ∧ C2TerminalBOneGrowingHighReturnSource (t-11) V j z
    ∧ C2TerminalBOneActualHighReturnSource (t-11) V j z
    ∧ C2TerminalBOneHighReturnSuccessorSource (t-11) V j z

private theorem refine_terminal_bone_high_return_successor
    (t V j : Nat) (z : Nat → Nat)
    (old : C2TerminalBOneActualHighReturnSource t V j z) :
    C2TerminalBOneHighReturnSuccessorSource t V j z := by
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hsixthBone,hfifthsEarlier,
    hsuccessor,hlow,hgrowing,hsecond,hreturn,hactual⟩ := old
  refine ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hsixthBone,hfifthsEarlier,
    hsuccessor,hlow,hgrowing,hsecond,hreturn,hactual,?_⟩
  intro hb1
  exact refine_bone_fifth_high_return_successor_cases
    (t-1) K j c n digits (hactual hb1)

private theorem terminal_bone_high_return_successor_preserves
    (t V j : Nat) (z : Nat → Nat)
    (h : C2TerminalBOneHighReturnSuccessorSource t V j z) :
    C2TerminalBOneActualHighReturnSource t V j z := by
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hsixthBone,hfifthsEarlier,
    hsuccessor,hlow,hgrowing,hsecond,hreturn,hactual,_hnew⟩ := h
  exact ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hsixthBone,hfifthsEarlier,
    hsuccessor,hlow,hgrowing,hsecond,hreturn,hactual⟩

theorem refine_original_c2_bone_high_return_successor
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneActualHighReturnHistory t V v) :
    OriginalC2BOneHighReturnSuccessorHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource,hgrowing,hsecond,hreturn,hactual⟩ := old
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource,hgrowing,hsecond,hreturn,hactual,
    refine_terminal_bone_high_return_successor (t-11) V j z hactual⟩

theorem original_c2_bone_high_return_successor_preserves
    (t V : Nat) (v : Nat → Nat)
    (h : OriginalC2BOneHighReturnSuccessorHistory t V v) :
    OriginalC2BOneActualHighReturnHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource,hgrowing,hsecond,hreturn,hactual,_hnew⟩ := h
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource,hgrowing,hsecond,hreturn,hactual⟩

structure IncomingSeventeenC2BOneHighReturnSuccessor
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BOneActualHighReturn t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BOneHighReturnSuccessorHistory (t-2) V v

theorem incoming_seventeen_c2_bone_high_return_successor
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneActualHighReturn t W L K g d p) :
    IncomingSeventeenC2BOneHighReturnSuccessor t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  exact refine_original_c2_bone_high_return_successor (t-2) V v
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bone_high_return_successor_preserves
    (t W L K : Nat) (g d p : Nat → Nat)
    (h : IncomingSeventeenC2BOneHighReturnSuccessor t W L K g d p) :
    IncomingSeventeenC2BOneActualHighReturn t W L K g d p :=
  h.previous

theorem first_hit_k1_c2_bone_high_return_successor
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneHighReturnSuccessor t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bone_actual_high_return t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bone_high_return_successor t W L K g d p old⟩

#print axioms refine_bone_fifth_high_return_successor_cases
#print axioms bone_fifth_high_return_successor_cases_preserves
#print axioms refine_original_c2_bone_high_return_successor
#print axioms original_c2_bone_high_return_successor_preserves
#print axioms incoming_seventeen_c2_bone_high_return_successor
#print axioms incoming_seventeen_c2_bone_high_return_successor_preserves
#print axioms first_hit_k1_c2_bone_high_return_successor

end Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor
