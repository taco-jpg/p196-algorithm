import P196.Actual196C2BZeroEmittedWindow
import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEmittedNine

/-!
Retain the complete emitted-nine record and append the SAME original-word
window consequence only to its original b-zero arm. The complete-word guard
is recovered from the retained original incoming record. No new first-hit,
width, age, chosen row, or branch hypothesis is supplied by the caller.
All five surviving port combinations and the complete b-one arm remain.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEmittedWindow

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def C2TerminalBZeroEmittedWindowSource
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
        (columnSum r J) (columnSum q J) (columnSum u J))

def OriginalC2BZeroEmittedWindowHistory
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
    C2TerminalBZeroEmittedWindowSource (t-11) V j J L z y b v u q r h arow p erow frow

theorem refine_original_c2_bzero_emitted_window
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (outer : OriginalC2OuterBitFrame L s J a h r q u)
    (hpg : DecimalDigits.carry (columnSum p L) L=1)
    (hword : LowGrowthWord (nextColumns (columnSum p L) L) (L+1))
    (old : OriginalC2BZeroEmittedNineHistory t V J v u q r h a) :
    OriginalC2BZeroEmittedWindowHistory t L V J p e f a h r q u v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted⟩ := hsource
  refine ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,?_⟩
  intro hb0
  have hJL := history.boundary.width_step
  have hVJ := history.fourth_step
  have hs1 := outer.1
  have ha3 := outer.2.1
  have hpp : wordPrefix (columnSum p L) 3=[9,17,3] := by
    obtain ⟨hp0,hp1,hp2⟩ := history.previous.current_prefix
    change [columnSum p L 0,columnSum p L 1,columnSum p L 2]=[9,17,3]
    rw [hp0,hp1,hp2,hs1]
  have hep : wordPrefix (columnSum e L) 3=[4,18,11] := by
    obtain ⟨he0,he1,he2⟩ := history.previous.first_prefix
    change [columnSum e L 0,columnSum e L 1,columnSum e L 2]=[4,18,11]
    rw [he0,he1,he2,hs1]
  have hfp : wordPrefix (columnSum f L) 3=[2,9,5] := by
    obtain ⟨hf0,hf1,hf2⟩ := history.previous.second_prefix
    change [columnSum f L 0,columnSum f L 1,columnSum f L 2]=[2,9,5]
    rw [hf0,hf1,hf2]
  have hap : wordPrefix (columnSum a L) 4=[1,4,12,15] := by
    obtain ⟨ha0,ha1,ha2⟩ := history.previous.third_prefix
    change [columnSum a L 0,columnSum a L 1,columnSum a L 2,columnSum a L 3]=
      [1,4,12,15]
    rw [ha0,ha1,ha2,ha3]
  have hold : EmittedNineOuterFrame J (columnSum u J) (columnSum q J)
      (columnSum r J) (columnSum h J) (columnSum a L) := by
    simpa only [hJL] using (hemitted hb0).2
  exact emitted_word_from_outer_and_maps L J (by omega) hJL
    (columnSum p L) (columnSum e L) (columnSum f L) (columnSum a L)
    (columnSum h J) (columnSum r J) (columnSum q J) (columnSum u J)
    (canonical_admissible _ _ _ history.previous.current)
    (canonical_admissible _ _ _ history.previous.first)
    (canonical_admissible _ _ _ history.previous.second)
    (canonical_admissible _ _ _ history.previous.third)
    (canonical_admissible _ _ _ history.boundary.earlier)
    hpp hep hfp hap history.previous.third_mode history.previous.second_mode
    history.previous.first_mode hpg history.previous.third_columns
    history.previous.second_columns history.previous.first_columns hword hold

theorem original_c2_bzero_emitted_window_preserves_history
    (t L V J : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalC2BZeroEmittedWindowHistory t L V J p e f a h r q u v) :
    OriginalC2BZeroEmittedNineHistory t V J v u q r h a := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,_hwindow⟩ := hsource
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted⟩

structure IncomingSeventeenC2BZeroEmittedWindow
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BZeroEmittedNine t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BZeroEmittedWindowHistory (t-2) K V J p e f a h r q u v

theorem incoming_seventeen_c2_bzero_emitted_window
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BZeroEmittedNine t W L K g d p) :
    IncomingSeventeenC2BZeroEmittedWindow t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  have hcoupled := old.previous
  have hforced := hcoupled.previous
  have hearlier := hforced.previous
  have houter := hearlier.previous
  have hbone := houter.previous
  have hsixths := hbone.previous
  have hincoming := hsixths.previous
  have hsix := hincoming.previous
  have hsource := hsix.previous
  have hlarge := hsource.previous
  have hwordold := hlarge.previous
  have hbase : IncomingSeventeenRestricted t W L K g d p :=
    hwordold.previous.previous.previous.previous
  have hcurrent : IncomingPredecessor t W L g d p K :=
    hbase.previous.previous.previous.previous.previous.previous.previous.previous
  have hword : LowGrowthWord (nextColumns (columnSum p K) K) (K+1) := by
    rw [hg.width]
    exact hcurrent.complete_source_language
  exact refine_original_c2_bzero_emitted_window
    (t-2) K s J V p e f a h r q u v history
    (houter.original_c2_outer hg s J V e f a h r q u v history)
    hg.mode hword (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bzero_emitted_window_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BZeroEmittedWindow t W L K g d p) :
    IncomingSeventeenC2BZeroEmittedNine t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bzero_emitted_window
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BZeroEmittedWindow t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bzero_emitted_nine t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bzero_emitted_window t W L K g d p old⟩

#print axioms refine_original_c2_bzero_emitted_window
#print axioms original_c2_bzero_emitted_window_preserves_history
#print axioms incoming_seventeen_c2_bzero_emitted_window
#print axioms incoming_seventeen_c2_bzero_emitted_window_preserves_history
#print axioms first_hit_k1_c2_bzero_emitted_window

end Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEmittedWindow
