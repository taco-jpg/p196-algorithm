import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneFifths
import P196.Actual196C2BOneSixthCoupling

/-!
Attach the b-one sixth-column restriction to the complete original
FirstHitSegment history. The original source bits and both genuine
incoming modes remain, together with every earlier b-zero refinement.
The existing original outer frame supplies the reverse ports and the
intermediate fifth bound; no new original age, width, or entrance
assumption is introduced. The fifteen root exclusions are consumed from
the existing record. This source has not entered native verification.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixths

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

def C2TerminalBOneSixthSource (t V j : Nat) (z : Nat → Nat) : Prop :=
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
      9+2*j≤columnSum z V 5)

def OriginalC2BOneSixthHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalBOneSixthSource (t-11) V j z

theorem refine_original_c2_bone_sixths
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (outer : OriginalC2OuterBitFrame L s J a h r q u)
    (old : OriginalC2BOneFifthHistory t V v) :
    OriginalC2BOneSixthHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths⟩ := hsource
  refine ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,?_⟩
  intro hb1
  have hshape : wordPrefix (columnSum digits K) 5=
      [10,4,14,7+9*c,2+j+9*n] := by
    simpa only [ha0,hb1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hs
  obtain ⟨_hs1,_ha3,_hh3,_hr3,_hq3,_huLower,huUpper,_hqLower,_hqUpper,
    _hrLower,hurev4,hqrev4,_hrrev4⟩ := outer
  exact bone_sixth_from_original_maps
    K V J j c n hK9 hKV history.fourth_step hj hn
    (columnSum digits K) (columnSum z V) (columnSum y V) (columnSum bd V)
    (columnSum v V) (columnSum u J) (columnSum q J)
    (canonical_admissible _ _ _ hd)
    (canonical_admissible _ _ _ hz.1)
    (canonical_admissible _ _ _ hy.1)
    (canonical_admissible _ _ _ hbd.1)
    (canonical_admissible _ _ _ history.fourth)
    (canonical_admissible _ _ _ history.third)
    (canonical_admissible _ _ _ history.second)
    hshape hzp hy.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.1
    history.fourth_prefix history.third_prefix
    hl5 hzr hurev4 hqrev4 hg
    hz.2.2.2.2.1 hy.2.2.2.2.1 hbd.2.2.2.2.1
    history.fourth_mode history.third_mode
    hcols hz.2.2.2.1 hy.2.2.2.1 hbd.2.2.2.1
    history.fourth_columns history.third_columns
    (by omega) hnot

theorem original_c2_bone_sixths_preserves_history
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2BOneSixthHistory t V v) :
    OriginalC2BOneFifthHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,_hsixthBone⟩ := hsource
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths⟩

structure IncomingSeventeenC2BOneSixths
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BOneFifths t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BOneSixthHistory (t-2) V v

theorem incoming_seventeen_c2_bone_sixths
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneFifths t W L K g d p) :
    IncomingSeventeenC2BOneSixths t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  have houter : IncomingSeventeenC2OuterBit t W L K g d p :=
    old.previous.previous.previous
  exact refine_original_c2_bone_sixths
    (t-2) K s J V p e f a h r q u v history
    (houter.original_c2_outer hg s J V e f a h r q u v history)
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bone_sixths_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BOneSixths t W L K g d p) :
    IncomingSeventeenC2BOneFifths t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bone_sixths
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneSixths t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bone_fifths t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bone_sixths t W L K g d p old⟩

#print axioms refine_original_c2_bone_sixths
#print axioms original_c2_bone_sixths_preserves_history
#print axioms incoming_seventeen_c2_bone_sixths
#print axioms incoming_seventeen_c2_bone_sixths_preserves_history
#print axioms first_hit_k1_c2_bone_sixths

end Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSixths
