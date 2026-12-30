import P196.Actual196C2BZeroOneZeroSevenths
import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero

/-!
Attach the SAME seventh-column restriction to the complete original b-zero
record. The old one-zero cases and all witnesses remain literally retained.
The full-word one-reverse-nine theorem removes only its exact index7 arm.
The surviving seventh coefficients and independent following carries stay
explicit. The final entrance remains the original FirstHitSegment alone.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh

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

open Actual196C2BZeroZeroOneObstruction
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroComplementaryPorts

open Actual196C2BZeroOneZeroSevenths
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroOneZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem oz_original_growing (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) (hpos : 0 < i)
    (hg : DecimalDigits.carry q K = 1) :
    nextColumns q K i =
      SevenColumn.lowDigit (q i) (DecimalDigits.carry q i) +
      SevenColumn.lowDigit (q (i-1)) (DecimalDigits.carry q (K-i)) := by
  have he := folded_emission_overflow q K i hi hg
  have hd := folded_delay_update q K (i-1) (by omega) ha.2.2.2.1
  rw [show i-1+1=i by omega,show K-1-(i-1)=K-i by omega] at hd
  rw [hd] at he
  exact he

private theorem coupled_seventh_bound
    (t L j : Nat) (digits : Nat → Nat)
    (old : BZeroGrowingEarlierCoupled t L j digits) :
    j=1 ∧ columnSum digits L 5=8 ∧ columnSum digits L 6≤12 := by
  obtain ⟨earlier,K,u,he,_hK5,hKL,_ht,_hwidth,_hu,_hw,hcols,hg,_hp,_htail,
    hK8,_hmore,_hforced,hcoupled⟩ := old
  obtain ⟨a,b,_ha,_hb,_hwA,_hmapA,_hnA,_hpA,_hrA,_hAlo,_hAhi,
    _hwB,_hmapB,_hnB,_hpB,_hrB,_hBlo,_hBhi,e,H,_hd,_hH6,_hHK,_hwD,
    _hmapD,_hgD,hnew⟩ := hcoupled
  have hR5 := congrArg (fun xs : List Nat => xs.getD 5 0) hnew.2.2.2.1
  change columnSum earlier K 5=12 at hR5
  have hA := canonical_admissible _ _ _ he
  have hrev := DecimalDigits.carry_bounded (columnSum earlier K) K hA.2.2.1
    (K-6) (by omega)
  have ho := oz_original_growing (columnSum earlier K) K 6 hA
    (by omega) (by decide) hg
  change nextColumns (columnSum earlier K) K 6=
    SevenColumn.lowDigit (columnSum earlier K 6) (DecimalDigits.carry (columnSum earlier K) 6)+
    SevenColumn.lowDigit (columnSum earlier K 5)
      (DecimalDigits.carry (columnSum earlier K) (K-6)) at ho
  rw [hcols 6 (by omega),hR5] at ho
  have hlow := Nat.mod_lt
    (columnSum earlier K 6+DecimalDigits.carry (columnSum earlier K) 6)
    (by decide : 0<10)
  have hdelay : (12+DecimalDigits.carry (columnSum earlier K) (K-6))%10≤3 := by
    omega
  refine ⟨hnew.1,hnew.2.2.1,?_⟩
  simp only [SevenColumn.lowDigit] at ho
  omega

def C2TerminalBZeroSeventhSource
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
        (DecimalDigits.carry (columnSum r J) (J-6))) ∧
    (b=0 →
      columnSum u J 5=1 ∧ DecimalDigits.carry (columnSum u J) (J-6)=0 ∧
      ((DecimalDigits.carry (columnSum q J) (J-6)=0 ∧
        DecimalDigits.carry (columnSum r J) (J-6)=1) ∨
       (DecimalDigits.carry (columnSum q J) (J-6)=1 ∧
        (DecimalDigits.carry (columnSum r J) (J-6)=0 ∨
         DecimalDigits.carry (columnSum r J) (J-6)=1)))) ∧
    (b=0 →
      OneZeroSeventhFrame K V J (columnSum digits K) (columnSum z V)
        (columnSum y V) (columnSum bd V) (columnSum v V)
        (columnSum u J) (columnSum q J) (columnSum r J))

def OriginalC2BZeroSeventhHistory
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
    C2TerminalBZeroSeventhSource (t-11) V j J L z y b v u q r h arow p erow frow

theorem refine_original_c2_bzero_seventh
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (outer : OriginalC2OuterBitFrame L s J a h r q u)
    (old : OriginalC2BZeroOneZeroHistory t L V J p e f a h r q u v) :
    OriginalC2BZeroSeventhHistory t L V J p e f a h r q u v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow,hcomplementary,
    honezero⟩ := hsource
  refine ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow,hcomplementary,
    honezero,?_⟩
  intro hb0
  obtain ⟨hj1,hs5,hs6⟩ := coupled_seventh_bound ((t-11)-1) K j digits (hcoupled hb0)
  have hcn := hbc hb0
  have hsp5 : wordPrefix (columnSum digits K) 5=[10,4,5,7,12] := by
    simpa only [ha0,hb0,hcn.1,hcn.2,hj1] using hs
  have hs0 := congrArg (fun xs : List Nat => xs.getD 0 0) hsp5
  have hs1 := congrArg (fun xs : List Nat => xs.getD 1 0) hsp5
  have hs2 := congrArg (fun xs : List Nat => xs.getD 2 0) hsp5
  have hs3 := congrArg (fun xs : List Nat => xs.getD 3 0) hsp5
  have hs4 := congrArg (fun xs : List Nat => xs.getD 4 0) hsp5
  change columnSum digits K 0=10 at hs0
  change columnSum digits K 1=4 at hs1
  change columnSum digits K 2=5 at hs2
  change columnSum digits K 3=7 at hs3
  change columnSum digits K 4=12 at hs4
  have hsp6 : wordPrefix (columnSum digits K) 6=[10,4,5,7,12,8] := by
    change [columnSum digits K 0,columnSum digits K 1,columnSum digits K 2,
      columnSum digits K 3,columnSum digits K 4,columnSum digits K 5]=
      [10,4,5,7,12,8]
    rw [hs0,hs1,hs2,hs3,hs4,hs5]
  obtain ⟨_hsOuter,_ha3,_hh3,hr3,hq3,_huLower,_huUpper,_hqLower,_hqUpper,
    _hrLower,_hurev4,_hqrev4,_hrrev4⟩ := outer
  have hqp : wordPrefix (columnSum q J) 4=[2,13,9,3] := by
    simpa only [hq3] using history.second_prefix
  have hrp : wordPrefix (columnSum r J) 4=[5,6,9,7] := by
    simpa only [hr3] using history.first_prefix
  obtain ⟨hu5,hur6,hqrports⟩ := honezero hb0
  have hports :
      (DecimalDigits.carry (columnSum q J) (J-6)=0 ∧
       DecimalDigits.carry (columnSum r J) (J-6)=1) ∨
      DecimalDigits.carry (columnSum q J) (J-6)=1 := by
    rcases hqrports with h | ⟨h,_⟩
    · exact Or.inl h
    · exact Or.inr h
  exact emitted_one_zero_sevenths K V J (by omega) hKV history.fourth_step
    (columnSum digits K) (columnSum z V) (columnSum y V) (columnSum bd V)
    (columnSum v V) (columnSum u J) (columnSum q J) (columnSum r J)
    (columnSum h J) (columnSum a (J+1))
    (hemitted hb0).1 (hemitted hb0).2
    (canonical_admissible _ _ _ hd)
    (canonical_admissible _ _ _ hz.1)
    (canonical_admissible _ _ _ hy.1)
    (canonical_admissible _ _ _ hbd.1)
    (canonical_admissible _ _ _ history.fourth)
    (canonical_admissible _ _ _ history.third)
    (canonical_admissible _ _ _ history.second)
    (canonical_admissible _ _ _ history.first)
    hsp6 hs6 hqp hrp hg
    hz.2.2.2.2.1 hy.2.2.2.2.1 hbd.2.2.2.2.1 history.fourth_mode
    history.third_mode history.second_mode hcols
    hz.2.2.2.1 hy.2.2.2.1 hbd.2.2.2.1
    history.fourth_columns history.third_columns history.second_columns
    hu5 hur6 hports

theorem original_c2_bzero_seventh_preserves_history
    (t L V J : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalC2BZeroSeventhHistory t L V J p e f a h r q u v) :
    OriginalC2BZeroOneZeroHistory t L V J p e f a h r q u v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow,hcomplementary,
    honezero,_hnew⟩ := hsource
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow,hcomplementary,
    honezero⟩

structure IncomingSeventeenC2BZeroSeventh
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BZeroOneZero t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BZeroSeventhHistory (t-2) K V J p e f a h r q u v

theorem incoming_seventeen_c2_bzero_seventh
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BZeroOneZero t W L K g d p) :
    IncomingSeventeenC2BZeroSeventh t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  have hwindow := old.previous.previous
  have hemitted := hwindow.previous
  have hcoupled := hemitted.previous
  have hforced := hcoupled.previous
  have hearlier := hforced.previous
  have houter := hearlier.previous
  exact refine_original_c2_bzero_seventh
    (t-2) K s J V p e f a h r q u v history
    (houter.original_c2_outer hg s J V e f a h r q u v history)
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bzero_seventh_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BZeroSeventh t W L K g d p) :
    IncomingSeventeenC2BZeroOneZero t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bzero_seventh
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BZeroSeventh t W L K g d p := by
  obtain ⟨p,K,h⟩ := first_hit_k1_c2_bzero_one_zero t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bzero_seventh t W L K g d p h⟩

#print axioms refine_original_c2_bzero_seventh
#print axioms original_c2_bzero_seventh_preserves_history
#print axioms incoming_seventeen_c2_bzero_seventh
#print axioms incoming_seventeen_c2_bzero_seventh_preserves_history
#print axioms first_hit_k1_c2_bzero_seventh

end Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh
