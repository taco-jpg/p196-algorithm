import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingJZero
import P196.Actual196C2BOneJZeroDownstream

/-!
A same-witness original B1 growing j-zero refinement.
Every original source, incoming mode, full map and historical field remains.
Only the retained growing arm gains the exact downstream fifths and the
separate source-sixth 7/8 consequences. No original branch is excluded
by this module, and the final entrance remains solely FirstHitSegment.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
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
open Actual196C2BOneGrowingSixths

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingSixths
open Actual196C2BOneGrowingTerminalIncoming

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingIncoming
open Actual196C2BZeroEmittedNine Actual196C2BOneEmittedBridge

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted
open Actual196C2BOneJOneGrowingObstruction Actual196C2BZeroEmittedWindow

open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingJZero
open Actual196C2BOneJZeroDownstream

def BOneFifthJZeroDownstreamHistory
    (t K V J j c n : Nat) (digits z y bd v u q r h arow : Nat → Nat) : Prop :=
  ∃ earlier H, Canonical (orbit 196 (t-1)) earlier H ∧
    6≤H ∧ t-1<t ∧
    nextWidth (columnSum earlier H) H=K ∧
    (∀ i, i<K → nextColumns (columnSum earlier H) H i=columnSum digits K i) ∧
    ((DecimalDigits.carry (columnSum earlier H) H=0 ∧ H=K ∧
      wordPrefix (columnSum earlier H) 4=[5,2,7,3+5*c] ∧
      BOneNongrowingFifthFrame j c n H (columnSum earlier H)) ∨
     (c=1 ∧ DecimalDigits.carry (columnSum earlier H) H=1 ∧ H+1=K ∧
      wordPrefix (columnSum earlier H) 4=[9,14,18,16] ∧
      BOneGrowingTerminalFrame (t-1) H j n earlier ∧
      j=0 ∧
      BOneJZeroDownstreamFrame K V J
        (columnSum digits K) (columnSum z V) (columnSum y V)
        (columnSum bd V) (columnSum v V) (columnSum u J) (columnSum q J) ∧
      (j=1 →
        EmittedNineFrame K V J (columnSum digits K) (columnSum z V)
          (columnSum y V) (columnSum bd V) (columnSum v V) (columnSum u J) ∧
        EmittedNineOuterFrame J (columnSum u J) (columnSum q J)
          (columnSum r J) (columnSum h J) (columnSum arow (J+1)))))

def C2TerminalBOneJZeroDownstreamSource
    (t V j J : Nat) (z y bd v u q r h arow : Nat → Nat) : Prop :=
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
    (b=1 → BOneFifthEarlierHistory (t-1) K j c n digits) ∧
    (b=1 → BOneFifthGrowingSixthHistory (t-1) K j c n digits) ∧
    (b=1 → BOneFifthGrowingTerminalHistory (t-1) K j c n digits) ∧
    (b=1 → BOneFifthJZeroDownstreamHistory (t-1) K V J j c n
      digits z y bd v u q r h arow)

def OriginalC2BOneJZeroDownstreamHistory
    (t V J : Nat) (v u q r h arow : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalBOneJZeroDownstreamSource (t-11) V j J z y b v u q r h arow

theorem refine_original_c2_bone_jzero_downstream
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (outer : OriginalC2OuterBitFrame L s J a h r q u)
    (old : OriginalC2BOneGrowingJZeroHistory t V J v u q r h a) :
    OriginalC2BOneJZeroDownstreamHistory t V J v u q r h a := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,
    hbsixthgrowing,hterminal,hnew⟩ := hsource
  refine ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,
    hbsixthgrowing,hterminal,?_⟩
  intro hb1
  obtain ⟨earlier,H,hearlierActual,hH6,htEarlier,hwEarlier,hmapEarlier,hmodes⟩ :=
    hnew hb1
  refine ⟨earlier,H,hearlierActual,hH6,htEarlier,hwEarlier,hmapEarlier,?_⟩
  rcases hmodes with hngEarlier |
      ⟨hc1,hgEarlier,hHK,hpEarlier,hframeEarlier,hj0,hemitted⟩
  · exact Or.inl hngEarlier
  · refine Or.inr ⟨hc1,hgEarlier,hHK,hpEarlier,hframeEarlier,hj0,?_,hemitted⟩
    have hn1 : n=1 := hframeEarlier.1
    have hs6 : columnSum digits K 5=7 ∨ columnSum digits K 5=8 := by
      have hcases := (hbsixths hb1).1.2 hc1
      rcases hcases with ⟨hn0,_hcases⟩ | ⟨_hn1,hcases⟩
      · omega
      · rcases hcases with ⟨_hj0,hvalues⟩ | ⟨hj1,_hvalues⟩
        · exact hvalues
        · omega
    have hsp : wordPrefix (columnSum digits K) 5=[10,4,14,16,11] := by
      simpa only [ha0,hb1,hc1,hn1,hj0,Nat.mul_zero,Nat.mul_one,
        Nat.zero_add,Nat.add_zero,Nat.reduceAdd] using hs
    have hzp0 : wordPrefix (columnSum z V) 5=[1,5,9,12,9] := by
      simpa only [hj0,Nat.add_zero] using hzp
    have hyp : wordPrefix (columnSum y V) 4=[2,11,9,5] :=
      hy.2.2.2.2.2.2.1
    have hbdp : wordPrefix (columnSum bd V) 4=[5,2,9,11] :=
      hbd.2.2.2.2.2.2.1
    obtain ⟨_hsOuter,_ha3,_hh3,_hr3,_hq3,_huLower,_huUpper,_hqLower,hqUpper,
      _hrLower,_hurev4,_hqrev4,_hrrev4⟩ := outer
    exact bone_jzero_downstream_from_same_maps K V J hK9 hKV history.fourth_step
      (columnSum digits K) (columnSum z V) (columnSum y V) (columnSum bd V)
      (columnSum v V) (columnSum u J) (columnSum q J)
      (canonical_admissible _ _ _ hd)
      (canonical_admissible _ _ _ hz.1)
      (canonical_admissible _ _ _ hy.1)
      (canonical_admissible _ _ _ hbd.1)
      (canonical_admissible _ _ _ history.fourth)
      (canonical_admissible _ _ _ history.third)
      hsp hs6 hzp0 hyp hbdp history.fourth_prefix history.third_prefix hzr hqUpper
      hg hz.2.2.2.2.1 hy.2.2.2.2.1 hbd.2.2.2.2.1
      history.fourth_mode history.third_mode
      hcols hz.2.2.2.1 hy.2.2.2.1 hbd.2.2.2.1
      history.fourth_columns history.third_columns

theorem bone_fifth_jzero_downstream_preserves_history
    (t K V J j c n : Nat) (digits z y bd v u q r h arow : Nat → Nat)
    (history : BOneFifthJZeroDownstreamHistory t K V J j c n
      digits z y bd v u q r h arow) :
    BOneFifthJZeroHistory t K V J j c n
      digits z y bd v u q r h arow := by
  obtain ⟨earlier,H,he,hH6,ht,hw,hmap,hmodes⟩ := history
  refine ⟨earlier,H,he,hH6,ht,hw,hmap,?_⟩
  rcases hmodes with hng | ⟨hc1,hg,hHK,hp,hframe,hj0,_hdownstream,hemitted⟩
  · exact Or.inl hng
  · exact Or.inr ⟨hc1,hg,hHK,hp,hframe,hj0,hemitted⟩

theorem original_c2_bone_jzero_downstream_preserves_history
    (t V J : Nat) (v u q r h arow : Nat → Nat)
    (history : OriginalC2BOneJZeroDownstreamHistory t V J v u q r h arow) :
    OriginalC2BOneGrowingJZeroHistory t V J v u q r h arow := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,
    hbsixthgrowing,hterminal,hnew⟩ := hsource
  refine ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,
    hbsixthgrowing,hterminal,?_⟩
  intro hb1
  exact bone_fifth_jzero_downstream_preserves_history ((t-11)-1) K V J j c n
    digits z y bd v u q r h arow (hnew hb1)

structure IncomingSeventeenC2BOneJZeroDownstream
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BOneGrowingJZero t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BOneJZeroDownstreamHistory (t-2) V J v u q r h a

theorem incoming_seventeen_c2_bone_jzero_downstream
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneGrowingJZero t W L K g d p) :
    IncomingSeventeenC2BOneJZeroDownstream t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  have hemitted := old.previous
  have hgrowingIncoming := hemitted.previous
  have hsixths : IncomingSeventeenC2BOneSixths t W L K g d p :=
    hgrowingIncoming.previous.previous.previous
  have hfifths : IncomingSeventeenC2BOneFifths t W L K g d p :=
    hsixths.previous
  have houter : IncomingSeventeenC2OuterBit t W L K g d p :=
    hfifths.previous.previous.previous
  exact refine_original_c2_bone_jzero_downstream
    (t-2) K s J V p e f a h r q u v history
    (houter.original_c2_outer hg s J V e f a h r q u v history)
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bone_jzero_downstream_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BOneJZeroDownstream t W L K g d p) :
    IncomingSeventeenC2BOneGrowingJZero t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bone_jzero_downstream
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneJZeroDownstream t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bone_growing_jzero t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bone_jzero_downstream t W L K g d p old⟩

#print axioms refine_original_c2_bone_jzero_downstream
#print axioms bone_fifth_jzero_downstream_preserves_history
#print axioms original_c2_bone_jzero_downstream_preserves_history
#print axioms incoming_seventeen_c2_bone_jzero_downstream
#print axioms incoming_seventeen_c2_bone_jzero_downstream_preserves_history
#print axioms first_hit_k1_c2_bone_jzero_downstream

end Actual196OneGrowthFirstHitSeventeenOriginalC2BOneJZeroDownstream
