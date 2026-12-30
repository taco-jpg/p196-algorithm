import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneGrowingIncoming
import P196.Actual196C2BOneEmittedBridge

/-!
Retain the complete original first-hit history and every incoming alternative.
Only the SAME b-one growing predecessor, under its original j=1 choice,
gains the existing emitted-nine and outer frames. The earlier witness,
its full maps, its terminal incoming history, and every independent carry
remain explicit. The b-zero, b-one nongrowing, and j=0 arms are unchanged.
The source fifth/sixth/lower-five inputs are derived from the original
growing witness and existing BOneSixthCases, without a new entrance premise.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted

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

def BOneFifthEmittedHistory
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
      (j=1 →
        EmittedNineFrame K V J (columnSum digits K) (columnSum z V)
          (columnSum y V) (columnSum bd V) (columnSum v V) (columnSum u J) ∧
        EmittedNineOuterFrame J (columnSum u J) (columnSum q J)
          (columnSum r J) (columnSum h J) (columnSum arow (J+1)))))

def C2TerminalBOneEmittedSource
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
    (b=1 → BOneFifthEmittedHistory (t-1) K V J j c n
      digits z y bd v u q r h arow)

def OriginalC2BOneEmittedHistory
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
    C2TerminalBOneEmittedSource (t-11) V j J z y b v u q r h arow

theorem refine_original_c2_bone_emitted
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (outer : OriginalC2OuterBitFrame L s J a h r q u)
    (old : OriginalC2BOneGrowingIncomingHistory t V v) :
    OriginalC2BOneEmittedHistory t V J v u q r h a := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,
    hbsixthgrowing,hterminal⟩ := hsource
  refine ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,
    hbsixthgrowing,hterminal,?_⟩
  intro hb1
  obtain ⟨earlier,H,hearlierActual,hH6,htEarlier,hwEarlier,hmapEarlier,
    hmodes⟩ := hterminal hb1
  refine ⟨earlier,H,hearlierActual,hH6,htEarlier,hwEarlier,hmapEarlier,?_⟩
  rcases hmodes with hngEarlier | ⟨hc1,hgEarlier,hHK,hpEarlier,hframeEarlier⟩
  · exact Or.inl hngEarlier
  · refine Or.inr ⟨hc1,hgEarlier,hHK,hpEarlier,hframeEarlier,?_⟩
    intro hj1
    have hn1 : n=1 := hframeEarlier.1
    have hs5 : columnSum digits K 5=8 := by
      have hcases := (hbsixths hb1).1.2 hc1
      rcases hcases with ⟨hn0,_hcases⟩ | ⟨_hn1,hcases⟩
      · omega
      · rcases hcases with ⟨hj0,_hvalues⟩ | ⟨_hj1,hvalue⟩
        · omega
        · exact hvalue
    have hs4 : columnSum digits K 4=12 := by
      have hfour := congrArg (fun xs : List Nat => xs.getD 4 0) hs
      change columnSum digits K 4=2+j+9*n at hfour
      simpa only [hj1,hn1,Nat.mul_one] using hfour
    have hsl5 : DecimalDigits.carry (columnSum digits K) 5=1 := by
      simpa only [hn1] using hl5
    have hzshape : wordPrefix (columnSum z V) 5=[1,5,9,12,10] := by
      simpa only [hj1] using hzp
    obtain ⟨_hs1,_ha3,hh3,hr3,hq3,_huLower,huUpper,_hqLower,_hqUpper,
      _hrLower,_hurev4,_hqrev4,_hrrev4⟩ := outer
    have hVJ := history.fourth_step
    have hframe := emitted_nine_from_same_fifth_maps K V J hK9 hKV hVJ
      (columnSum digits K) (columnSum z V) (columnSum y V) (columnSum bd V)
      (columnSum v V) (columnSum u J)
      (canonical_admissible _ _ _ hd)
      (canonical_admissible _ _ _ hz.1)
      (canonical_admissible _ _ _ hy.1)
      (canonical_admissible _ _ _ hbd.1)
      (canonical_admissible _ _ _ history.fourth)
      (canonical_admissible _ _ _ history.third)
      hs4 hs5 hsl5 hzshape hy.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.1
      history.fourth_prefix history.third_prefix huUpper
      hg hz.2.2.2.2.1 hy.2.2.2.2.1 hbd.2.2.2.2.1 history.fourth_mode
      hcols hz.2.2.2.1 hy.2.2.2.1 hbd.2.2.2.1 history.fourth_columns
    have hqp : wordPrefix (columnSum q J) 4=[2,13,9,3] := by
      simpa only [hq3] using history.second_prefix
    have hrp : wordPrefix (columnSum r J) 4=[5,6,9,7] := by
      simpa only [hr3] using history.first_prefix
    have hhp : wordPrefix (columnSum h J) 4=[10,12,18,15] := by
      simpa only [hh3] using history.current_large
    have houter := emitted_nine_outer_from_same_maps K V J L (by omega)
      history.boundary.width_step
      (columnSum digits K) (columnSum z V) (columnSum y V) (columnSum bd V)
      (columnSum v V) (columnSum u J) (columnSum q J) (columnSum r J)
      (columnSum h J) (columnSum a L)
      hframe
      (canonical_admissible _ _ _ history.third)
      (canonical_admissible _ _ _ history.second)
      (canonical_admissible _ _ _ history.first)
      (canonical_admissible _ _ _ history.boundary.earlier)
      hqp hrp hhp history.third_mode history.second_mode history.first_mode
      history.boundary.mode history.third_columns history.second_columns
      history.first_columns history.boundary.columns
    refine ⟨hframe,?_⟩
    simpa only [history.boundary.width_step] using houter

theorem bone_fifth_emitted_preserves_terminal
    (t K V J j c n : Nat) (digits z y bd v u q r h arow : Nat → Nat)
    (history : BOneFifthEmittedHistory t K V J j c n
      digits z y bd v u q r h arow) :
    BOneFifthGrowingTerminalHistory t K j c n digits := by
  obtain ⟨earlier,H,he,hH6,ht,hw,hmap,hmodes⟩ := history
  refine ⟨earlier,H,he,hH6,ht,hw,hmap,?_⟩
  rcases hmodes with hng | ⟨hc1,hg,hHK,hp,hframe,_hemitted⟩
  · exact Or.inl hng
  · exact Or.inr ⟨hc1,hg,hHK,hp,hframe⟩

theorem original_c2_bone_emitted_preserves_history
    (t V J : Nat) (v u q r h arow : Nat → Nat)
    (history : OriginalC2BOneEmittedHistory t V J v u q r h arow) :
    OriginalC2BOneGrowingIncomingHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,
    hbsixthgrowing,hterminal,_hnew⟩ := hsource
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hfifths,hbsixths,hbegrowing,
    hbsixthgrowing,hterminal⟩

structure IncomingSeventeenC2BOneEmitted
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BOneGrowingIncoming t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BOneEmittedHistory (t-2) V J v u q r h a

theorem incoming_seventeen_c2_bone_emitted
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BOneGrowingIncoming t W L K g d p) :
    IncomingSeventeenC2BOneEmitted t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  have hsixths : IncomingSeventeenC2BOneSixths t W L K g d p :=
    old.previous.previous.previous
  have hfifths : IncomingSeventeenC2BOneFifths t W L K g d p :=
    hsixths.previous
  have houter : IncomingSeventeenC2OuterBit t W L K g d p :=
    hfifths.previous.previous.previous
  exact refine_original_c2_bone_emitted
    (t-2) K s J V p e f a h r q u v history
    (houter.original_c2_outer hg s J V e f a h r q u v history)
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bone_emitted_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BOneEmitted t W L K g d p) :
    IncomingSeventeenC2BOneGrowingIncoming t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bone_emitted
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BOneEmitted t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bone_growing_incoming t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bone_emitted t W L K g d p old⟩

#print axioms refine_original_c2_bone_emitted
#print axioms bone_fifth_emitted_preserves_terminal
#print axioms original_c2_bone_emitted_preserves_history
#print axioms incoming_seventeen_c2_bone_emitted
#print axioms incoming_seventeen_c2_bone_emitted_preserves_history
#print axioms first_hit_k1_c2_bone_emitted

end Actual196OneGrowthFirstHitSeventeenOriginalC2BOneEmitted
