import P196.Actual196C2BZeroEighthObstruction
import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh

/-!
Exclude the original b-zero source on its complete SAME incoming record.
The eighth bound is derived from its existing actual R-to-S growing map.
Every old source witness, bit, mode, width, prefix, full map, and history
field remains in the terminal record; only the derived supplied bit b=1
is appended. The final entrance is the original FirstHitSegment alone.
The remaining b-one incoming alternatives are preserved without a claim
that the whole C2 family or the original orbit has been excluded.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroExcluded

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

open Actual196C2BZeroEighthObstruction
open Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroSeventh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem oe_original_growing (q : Nat → Nat) (K i : Nat)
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

private theorem oe_reverse (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm

private theorem oe_prefix_six_carry
    (q : Nat → Nat) (a b c d e f : Nat)
    (hp : wordPrefix q 6=[a,b,c,d,e,f]) :
    q 5=f ∧ DecimalDigits.carry q 6=
      SevenColumn.carry f (SevenColumn.carry e (SevenColumn.carry d
        (SevenColumn.carry c (SevenColumn.carry b (SevenColumn.carry a 0))))) := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  have h5 := congrArg (fun xs : List Nat => xs.getD 5 0) hp
  change q 0=a at h0
  change q 1=b at h1
  change q 2=c at h2
  change q 3=d at h3
  change q 4=e at h4
  change q 5=f at h5
  refine ⟨h5,?_⟩
  change SevenColumn.carry (q 5) (SevenColumn.carry (q 4)
    (SevenColumn.carry (q 3) (SevenColumn.carry (q 2)
      (SevenColumn.carry (q 1) (SevenColumn.carry (q 0) 0)))))=_
  rw [h0,h1,h2,h3,h4,h5]

private theorem coupled_source_eighth
    (t L j : Nat) (digits : Nat → Nat)
    (old : BZeroGrowingEarlierCoupled t L j digits)
    (hs6 : columnSum digits L 6=9) :
    j=1 ∧ columnSum digits L 5=8 ∧ columnSum digits L 7≤16 := by
  obtain ⟨earlier,K,u,he,_hK5,hKL,_ht,_hwidth,_hu,_hw,hcols,hg,_hp,_htail,
    hK8,_hmore,_hforced,hcoupled⟩ := old
  obtain ⟨a,b,_ha,_hb,_hwA,_hmapA,_hnA,_hpA,_hrA,_hAlo,_hAhi,
    _hwB,_hmapB,_hnB,_hpB,_hrB,_hBlo,_hBhi,e,H,_hd,_hH6,_hHK,_hwD,
    _hmapD,_hgD,hnew⟩ := hcoupled
  obtain ⟨hR5,hRc6⟩ := oe_prefix_six_carry (columnSum earlier K)
    9 14 9 16 14 12 hnew.2.2.2.1
  change DecimalDigits.carry (columnSum earlier K) 6=1 at hRc6
  have hA := canonical_admissible _ _ _ he
  have hR6bound := hA.2.2.1 6 (by omega)
  have hr6 := DecimalDigits.carry_bounded (columnSum earlier K) K hA.2.2.1
    (K-6) (by omega)
  have hr7 := DecimalDigits.carry_bounded (columnSum earlier K) K hA.2.2.1
    (K-7) (by omega)
  have ht6 := oe_reverse (columnSum earlier K) K 6 hA (by omega)
  have ho6 := oe_original_growing (columnSum earlier K) K 6 hA
    (by omega) (by decide) hg
  change nextColumns (columnSum earlier K) K 6=
    SevenColumn.lowDigit (columnSum earlier K 6) (DecimalDigits.carry (columnSum earlier K) 6)+
    SevenColumn.lowDigit (columnSum earlier K 5)
      (DecimalDigits.carry (columnSum earlier K) (K-6)) at ho6
  rw [hcols 6 (by omega),hs6,hR5,hRc6] at ho6
  have hR6 : columnSum earlier K 6=6 ∨ columnSum earlier K 6=15 := by
    simp only [SevenColumn.lowDigit] at ho6
    simp only [SevenColumn.carry] at ht6
    omega
  have ho7 := oe_original_growing (columnSum earlier K) K 7 hA
    (by omega) (by decide) hg
  change nextColumns (columnSum earlier K) K 7=
    SevenColumn.lowDigit (columnSum earlier K 7) (DecimalDigits.carry (columnSum earlier K) 7)+
    SevenColumn.lowDigit (columnSum earlier K 6)
      (DecimalDigits.carry (columnSum earlier K) (K-7)) at ho7
  rw [hcols 7 (by omega)] at ho7
  have hlow := Nat.mod_lt
    (columnSum earlier K 7+DecimalDigits.carry (columnSum earlier K) 7)
    (by decide : 0<10)
  have hdelay :
      (columnSum earlier K 6+DecimalDigits.carry (columnSum earlier K) (K-7))%10≤7 := by
    rcases hR6 with h6 | h15
    · rw [h6]
      omega
    · rw [h15]
      omega
  refine ⟨hnew.1,hnew.2.2.1,?_⟩
  simp only [SevenColumn.lowDigit] at ho7
  omega

def C2TerminalBZeroExcludedSource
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
        (columnSum u J) (columnSum q J) (columnSum r J)) ∧
    b=1

def OriginalC2BZeroExcludedHistory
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
    C2TerminalBZeroExcludedSource (t-11) V j J L z y b v u q r h arow p erow frow

theorem refine_original_c2_bzero_excluded
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (outer : OriginalC2OuterBitFrame L s J a h r q u)
    (old : OriginalC2BZeroSeventhHistory t L V J p e f a h r q u v) :
    OriginalC2BZeroExcludedHistory t L V J p e f a h r q u v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow,hcomplementary,
    honezero,hseventh⟩ := hsource
  refine ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow,hcomplementary,
    honezero,hseventh,?_⟩
  by_cases hb1 : bits=1
  · exact hb1
  have hb0 : bits=0 := by omega
  exfalso
  have hsev := hseventh hb0
  obtain ⟨hj1,hs5,hs7⟩ := coupled_source_eighth
    ((t-11)-1) K j digits (hcoupled hb0) hsev.source_seventh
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
  obtain ⟨_hsOuter,ha3,hh3,hr3,hq3,_huLower,_huUpper,_hqLower,_hqUpper,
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
  have hfp : wordPrefix (columnSum f L) 3=[2,9,5] := by
    obtain ⟨hf0,hf1,hf2⟩ := history.previous.second_prefix
    change [columnSum f L 0,columnSum f L 1,columnSum f L 2]=[2,9,5]
    rw [hf0,hf1,hf2]
  obtain ⟨hu5,hur6,_hqrports⟩ := honezero hb0
  exact emitted_bzero_eighth_impossible K V J L (by omega) hKV
    history.fourth_step history.boundary.width_step
    (columnSum digits K) (columnSum z V) (columnSum y V) (columnSum bd V)
    (columnSum v V) (columnSum u J) (columnSum q J) (columnSum r J)
    (columnSum h J) (columnSum a L) (columnSum f L) (columnSum e L) (columnSum p L)
    (hemitted hb0).1 (hwindow hb0) hsev
    (canonical_admissible _ _ _ hd)
    (canonical_admissible _ _ _ hz.1)
    (canonical_admissible _ _ _ hy.1)
    (canonical_admissible _ _ _ hbd.1)
    (canonical_admissible _ _ _ history.fourth)
    (canonical_admissible _ _ _ history.third)
    (canonical_admissible _ _ _ history.second)
    (canonical_admissible _ _ _ history.first)
    (canonical_admissible _ _ _ history.boundary.earlier)
    (canonical_admissible _ _ _ history.previous.third)
    (canonical_admissible _ _ _ history.previous.second)
    (canonical_admissible _ _ _ history.previous.first)
    hsp6 hs7 hqp hrp hhp hap hfp hg
    hz.2.2.2.2.1 hy.2.2.2.2.1 hbd.2.2.2.2.1
    history.fourth_mode history.third_mode history.second_mode history.first_mode
    history.boundary.mode history.previous.third_mode history.previous.second_mode
    hcols hz.2.2.2.1 hy.2.2.2.1 hbd.2.2.2.1
    history.fourth_columns history.third_columns history.second_columns
    history.first_columns history.boundary.columns history.previous.third_columns
    history.previous.second_columns hu5 hur6

theorem original_c2_bzero_excluded_preserves_history
    (t L V J : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalC2BZeroExcludedHistory t L V J p e f a h r q u v) :
    OriginalC2BZeroSeventhHistory t L V J p e f a h r q u v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow,hcomplementary,
    honezero,hseventh,_hb1⟩ := hsource
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,alpha,bits,c,n,m,hd,halpha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,hcoupled,hemitted,hwindow,hcomplementary,
    honezero,hseventh⟩

structure IncomingSeventeenC2BZeroExcluded
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BZeroSeventh t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BZeroExcludedHistory (t-2) K V J p e f a h r q u v

theorem incoming_seventeen_c2_bzero_excluded
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BZeroSeventh t W L K g d p) :
    IncomingSeventeenC2BZeroExcluded t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  have honezero := old.previous
  have hwindow := honezero.previous.previous
  have hemitted := hwindow.previous
  have hcoupled := hemitted.previous
  have hforced := hcoupled.previous
  have hearlier := hforced.previous
  have houter := hearlier.previous
  exact refine_original_c2_bzero_excluded
    (t-2) K s J V p e f a h r q u v history
    (houter.original_c2_outer hg s J V e f a h r q u v history)
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bzero_excluded_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BZeroExcluded t W L K g d p) :
    IncomingSeventeenC2BZeroSeventh t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bzero_excluded
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BZeroExcluded t W L K g d p := by
  obtain ⟨p,K,h⟩ := first_hit_k1_c2_bzero_seventh t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bzero_excluded t W L K g d p h⟩

#print axioms refine_original_c2_bzero_excluded
#print axioms original_c2_bzero_excluded_preserves_history
#print axioms incoming_seventeen_c2_bzero_excluded
#print axioms incoming_seventeen_c2_bzero_excluded_preserves_history
#print axioms first_hit_k1_c2_bzero_excluded

end Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroExcluded
