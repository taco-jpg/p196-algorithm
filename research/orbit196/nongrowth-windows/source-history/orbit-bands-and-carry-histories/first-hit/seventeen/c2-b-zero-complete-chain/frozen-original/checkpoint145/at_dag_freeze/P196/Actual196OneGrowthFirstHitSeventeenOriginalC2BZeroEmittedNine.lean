import P196.Actual196C2BZeroEmittedNine
import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroCoupled

/-!
Attach the emitted-nine continuation to the SAME original b-zero record.
Every old witness, full map, width, incoming mode and b-one alternative is
retained. The original outer frame supplies the required fifth bound.
The new downstream fifths and sixth relations are attached to the original
u/q/r/h/a rows. The two independent next reverse ports remain explicit.
This is a necessary restriction only, with no new original hypothesis.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEmittedNine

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
open Actual196C2BZeroEmittedNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem coupled_source_sixth
    (t L j : Nat) (digits : Nat → Nat)
    (old : BZeroGrowingEarlierCoupled t L j digits) :
    j=1 ∧ columnSum digits L 5=8 := by
  obtain ⟨earlier,K,u,_he,_hK5,_hKL,_ht,_hwidth,_hu,_hw,_hcols,_hg,_hp,_htail,
    _hK8,_hmore,_hforced,hcoupled⟩ := old
  obtain ⟨a,b,_ha,_hb,_hwA,_hmapA,_hnA,_hpA,_hrA,_hAlo,_hAhi,
    _hwB,_hmapB,_hnB,_hpB,_hrB,_hBlo,_hBhi,e,H,_hd,_hH6,_hHK,_hwD,
    _hmapD,_hgD,hnew⟩ := hcoupled
  exact ⟨hnew.1,hnew.2.2.1⟩

def C2TerminalBZeroEmittedNineSource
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
    (b=0 → BZeroGrowingEarlierCoupled (t-1) K j digits) ∧
    (b=0 →
      EmittedNineFrame K V J (columnSum digits K) (columnSum z V)
        (columnSum y V) (columnSum bd V) (columnSum v V) (columnSum u J) ∧
      EmittedNineOuterFrame J (columnSum u J) (columnSum q J)
        (columnSum r J) (columnSum h J) (columnSum arow (J+1)))

def OriginalC2BZeroEmittedNineHistory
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
    C2TerminalBZeroEmittedNineSource (t-11) V j J z y b v u q r h arow

theorem refine_original_c2_bzero_emitted_nine
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (outer : OriginalC2OuterBitFrame L s J a h r q u)
    (old : OriginalC2BZeroCoupledHistory t V v) :
    OriginalC2BZeroEmittedNineHistory t V J v u q r h a := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled⟩ := hsource
  refine ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,?_⟩
  intro hb0
  obtain ⟨hj1,hs5⟩ := coupled_source_sixth (t-11-1) K j digits (hcoupled hb0)
  obtain ⟨hc0,hn1⟩ := hbc hb0
  have hshape5 : wordPrefix (columnSum digits K) 5=[10,4,5,7,12] := by
    simpa only [ha0,hb0,hc0,hn1,hj1,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hs
  have hshape6 : wordPrefix (columnSum digits K) 6=[10,4,5,7,12,8] := by
    have hshape := congrArg (fun xs : List Nat => xs++[columnSum digits K 5]) hshape5
    change wordPrefix (columnSum digits K) 6=[10,4,5,7,12,columnSum digits K 5] at hshape
    simpa only [hs5] using hshape
  have hzshape : wordPrefix (columnSum z V) 5=[1,5,9,12,10] := by
    simpa only [hj1] using hzp
  obtain ⟨_hs1,_ha3,hh3,hr3,hq3,_huLower,huUpper,_hqLower,_hqUpper,
    _hrLower,_hurev4,_hqrev4,_hrrev4⟩ := outer
  have hVJ := history.fourth_step
  have hframe := emitted_nine_from_same_maps K V J hK9 hKV hVJ
    (columnSum digits K) (columnSum z V) (columnSum y V) (columnSum bd V)
    (columnSum v V) (columnSum u J)
    (canonical_admissible _ _ _ hd)
    (canonical_admissible _ _ _ hz.1)
    (canonical_admissible _ _ _ hy.1)
    (canonical_admissible _ _ _ hbd.1)
    (canonical_admissible _ _ _ history.fourth)
    (canonical_admissible _ _ _ history.third)
    hshape6 hzshape hy.2.2.2.2.2.2.1 hbd.2.2.2.2.2.2.1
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

theorem original_c2_bzero_emitted_nine_preserves_history
    (t V J : Nat) (v u q r h arow : Nat → Nat)
    (history : OriginalC2BZeroEmittedNineHistory t V J v u q r h arow) :
    OriginalC2BZeroCoupledHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,_hnew⟩ := hsource
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled⟩

structure IncomingSeventeenC2BZeroEmittedNine
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BZeroCoupled t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BZeroEmittedNineHistory (t-2) V J v u q r h a

theorem incoming_seventeen_c2_bzero_emitted_nine
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BZeroCoupled t W L K g d p) :
    IncomingSeventeenC2BZeroEmittedNine t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  have houter : IncomingSeventeenC2OuterBit t W L K g d p :=
    old.previous.previous.previous
  exact refine_original_c2_bzero_emitted_nine
    (t-2) K s J V p e f a h r q u v history
    (houter.original_c2_outer hg s J V e f a h r q u v history)
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bzero_emitted_nine_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BZeroEmittedNine t W L K g d p) :
    IncomingSeventeenC2BZeroCoupled t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bzero_emitted_nine
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BZeroEmittedNine t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bzero_coupled t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bzero_emitted_nine t W L K g d p old⟩

#print axioms refine_original_c2_bzero_emitted_nine
#print axioms original_c2_bzero_emitted_nine_preserves_history
#print axioms incoming_seventeen_c2_bzero_emitted_nine
#print axioms incoming_seventeen_c2_bzero_emitted_nine_preserves_history
#print axioms first_hit_k1_c2_bzero_emitted_nine

end Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEmittedNine
