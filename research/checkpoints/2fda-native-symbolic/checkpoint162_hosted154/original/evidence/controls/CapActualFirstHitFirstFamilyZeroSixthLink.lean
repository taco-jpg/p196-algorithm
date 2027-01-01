import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor
import P196.Actual196C2BOneGrowingHighReturnOriginalSuccessor
import P196.Actual196FirstGrowingFifteenSelectedSeventhOriginal
import P196.Actual196SixThirteenOneNineFirstFamily
import P196.Actual196SixThirteenFirstFamilyZeroSixth

/-!
Conditional original-first-hit linkage for the retained first-family branch.
The original FirstHitSegment and every old actual-history record remain.
The accepted FirstP record is used at its original C2-branch time tau-19.
Its selected seventh ancestor is at tau-28, its first-family row at tau-32,
and the zero-sixth row at tau-35. No shifted first palindrome is introduced.

The new whole-word pullback is canonical equality after34 ordinary steps
from that SAME zero-sixth row to the ORIGINAL incoming witness g. It does
not assert that an immediate earlier word has GrowingLow, and removes no
selected Nine predecessor. No fixed-profile observer or inverse search is
defined or executed here.
-/
namespace CapActualFirstHitFirstFamilyZeroSixthLink

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196OneGrowthFirstHitNine
open Actual196OneGrowthFirstHitSeventeenOriginalC2BOneHighReturnSuccessor
open Actual196C2BOneGrowingHighReturnOriginalSuccessor
open Actual196C2BOneGrowingHighReturnActualFrame
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenRemainingOriginal
open Actual196FirstGrowingFifteenSelectedSeventhOriginal
open Actual196FirstGrowingFifteenSelectedSeventhAncestor
open Actual196SixThirteenOneNineFirstFamily
open Actual196SixThirteenFirstFamilyZeroSixth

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
open SevenColumnProjection
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196C2BOneTerminalIncomingCore
open Actual196C2BOneTerminalZeroIncoming
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneOriginalTerminalIncoming
open Actual196NineThirteenNineSixthZero
open Actual196NineThirteenNineZeroSixthGrowingAttachment
open Actual196NineThirteenNineGrowingSecondBitAttachment
open Actual196NineThirteenNineGrowingHighReturnAttachment

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem original_incoming_from_zero_sixth
    (tau W F t L T : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : ZeroSixthGrowingHistory t L T d)
    (time0 : t+35=tau) :
    Canonical (orbit (value d L) 34) g W ∧
    GrowingLow (columnSum g W) W := by
  have incoming := segment0.incoming
  have time1 : tau-1=t+34 := by omega
  rw [time1,LychrelCertificates.orbit_add,← old.1.2.2.2] at incoming
  exact ⟨incoming,(first_hit_k1_entry_restrictions tau W F g final segment0).low_output⟩

def GrowingFamilyOriginalPullback
    (tau W F t L n B C : Nat) (g final d : Nat → Nat) : Prop :=
  FirstFamilyGrowingIncoming t L n B C d ∧
  FirstHitSegment tau W F g final ∧ t+33=tau ∧
  ∃ e J q r v b c,
    Canonical (orbit 196 (t-1)) e J ∧ J+1=L ∧ 8≤J ∧
    nextWidth (columnSum e J) J=L ∧
    (∀ j, j<L → nextColumns (columnSum e J) J j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum e J) J=1 ∧
    q<2 ∧ r<2 ∧ v<2 ∧ b<2 ∧ c<2 ∧
    ((q=0 ∧ r=1 ∧ v=1) ∨ (q=1 ∧ r=0)) ∧
    ((B=4 ∧ C=6+n ∧
        wordPrefix (columnSum e J) 7=
          [12,12,6+9*q,7+9*r,3+9*v,1+9*b,5+n+9*c]) ∨
     (B=9 ∧ C=6 ∧
        wordPrefix (columnSum e J) 7=
          [12,12,6+9*q,7+9*r,3+9*v,6+9*b,9*c] ∧
        c≤b ∧ (q=0 → b=1))) ∧
    OverflowTail [6,9,13,10,B,C] (segment (columnSum e J) 1 6) 12 1 1 ∧
    t-1<t ∧
    (B=4 → q=0 → b=0 →
      OneHighSeventhTwoStepHistory (t-1) J (5+n+9*c) e ∧
      ∃ u K,
        Canonical (orbit 196 ((t-1)-1)) u K ∧ K=J ∧
        nextWidth (columnSum u K) K=J ∧
        (∀ j, j<J → nextColumns (columnSum u K) K j=columnSum e J j) ∧
        DecimalDigits.carry (columnSum u K) K=0 ∧
        NoOverflow [12,12,6,16,12,1,5+n+9*c]
          (wordPrefix (columnSum u K) 7) 0 0 ∧
        wordPrefix (columnSum u K) 7=[6,6,3,8,6,0,10+(5+n+9*c)/2] ∧
        ZeroSixthGrowingHistory ((t-1)-1) K (10+(5+n+9*c)/2) u ∧
        (t-1)-1<t-1 ∧ ((t-1)-1)+35=tau ∧
        Canonical (orbit (value u K) 34) g W ∧
        GrowingLow (columnSum g W) W)

private theorem refine_growing_family_original_pullback
    (tau W F t L n B C : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : FirstFamilyGrowingIncoming t L n B C d)
    (time0 : t+33=tau) :
    GrowingFamilyOriginalPullback tau W F t L n B C g final d := by
  have hn : n<2 := old.2.2.1
  obtain ⟨e,J,q,r,v,b,c,he,hJL,hJ8,hwidth,hmap,hmode,hq,hr,hv,hb,hc,
    hcorrelation,hrows,htail,hage⟩ := old.2.2.2.2.2
  refine ⟨old,segment0,time0,e,J,q,r,v,b,c,he,hJL,hJ8,hwidth,hmap,hmode,
    hq,hr,hv,hb,hc,hcorrelation,hrows,htail,hage,?_⟩
  intro hB4 hq0 hb0
  have hr1 : r=1 := by omega
  have hv1 : v=1 := by omega
  have hprefix : wordPrefix (columnSum e J) 7=
      [12,12,6,16,12,1,5+n+9*c] := by
    rcases hrows with hfirst | hsecond
    · simpa only [hq0,hr1,hv1,hb0,Nat.mul_zero,Nat.mul_one,
        Nat.add_zero,Nat.reduceAdd] using hfirst.2.2
    · have hB9 := hsecond.1
      omega
  have hone := actual_first_family_zero_sixth_history
    (t-1) J n c e hJ8 hn hc he hprefix
  obtain ⟨u,K,hu,hKJ,huWidth,huMap,huMode,hno,huPrefix,hzero,huAge⟩ :=
    hone.2.2.2.2.2.2
  have time1 : ((t-1)-1)+35=tau := by omega
  have hpull := original_incoming_from_zero_sixth
    tau W F ((t-1)-1) K (10+(5+n+9*c)/2) g final u segment0 hzero time1
  exact ⟨hone,u,K,hu,hKJ,huWidth,huMap,huMode,hno,huPrefix,hzero,
    huAge,time1,hpull.1,hpull.2⟩

def TwoStepFamilyOriginalPullback
    (tau W F t L n : Nat) (g final d : Nat → Nat) : Prop :=
  FirstFamilyTwoStepActualHistory t L n d ∧ t+32=tau ∧
  ∃ u K B C,
    Canonical (orbit 196 (t-1)) u K ∧ K=L ∧
    nextWidth (columnSum u K) K=L ∧
    (∀ j, j<L → nextColumns (columnSum u K) K j=columnSum d L j) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    NoOverflow [6,13,9,7,1,9,13+n] (wordPrefix (columnSum u K) 7) 0 0 ∧
    wordPrefix (columnSum u K) 7=[3,6,9,13,10,B,C] ∧
    ((B=4 ∧ C=6+n) ∨ (B=9 ∧ C=6)) ∧
    FirstFamilyGrowingIncoming (t-1) K n B C u ∧ t-1<t ∧
    GrowingFamilyOriginalPullback tau W F (t-1) K n B C g final u

private theorem refine_two_step_family_original_pullback
    (tau W F t L n : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : FirstFamilyTwoStepActualHistory t L n d)
    (time0 : t+32=tau) :
    TwoStepFamilyOriginalPullback tau W F t L n g final d := by
  obtain ⟨u,K,B,C,hu,hKL,hwidth,hmap,hmode,hno,hprefix,hcases,hgrowing,hage⟩ :=
    old.2.2.2.2
  have time1 : (t-1)+33=tau := by omega
  have hnew := refine_growing_family_original_pullback
    tau W F (t-1) K n B C g final u segment0 hgrowing time1
  exact ⟨old,time0,u,K,B,C,hu,hKL,hwidth,hmap,hmode,hno,hprefix,
    hcases,hgrowing,hage,hnew⟩

def SelectedFirstFamilyOriginalPullback
    (tau W F t L n : Nat) (g final r : Nat → Nat) : Prop :=
  SelectedSeventhActualAncestors t L n r ∧ t+28=tau ∧
  ∃ a A b B c C d D,
    Canonical (orbit 196 (t-1)) a A ∧
    Canonical (orbit 196 ((t-1)-1)) b B ∧
    Canonical (orbit 196 (((t-1)-1)-1)) c C ∧
    Canonical (orbit 196 ((((t-1)-1)-1)-1)) d D ∧
    A=L ∧ B=A ∧ C+1=B ∧ D=C ∧
    12≤A ∧ 12≤B ∧ 11≤C ∧ 11≤D ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    ((t-1)-1)-1<(t-1)-1 ∧
    (((t-1)-1)-1)-1<((t-1)-1)-1 ∧
    nextWidth (columnSum a A) A=L ∧
    nextWidth (columnSum b B) B=A ∧
    nextWidth (columnSum c C) C=B ∧
    nextWidth (columnSum d D) D=C ∧
    (∀ k, k<L → nextColumns (columnSum a A) A k=columnSum r L k) ∧
    (∀ k, k<A → nextColumns (columnSum b B) B k=columnSum a A k) ∧
    (∀ k, k<B → nextColumns (columnSum c C) C k=columnSum b B k) ∧
    (∀ k, k<C → nextColumns (columnSum d D) D k=columnSum c C k) ∧
    DecimalDigits.carry (columnSum a A) A=0 ∧
    DecimalDigits.carry (columnSum b B) B=0 ∧
    DecimalDigits.carry (columnSum c C) C=1 ∧
    DecimalDigits.carry (columnSum d D) D=0 ∧
    wordPrefix (columnSum a A) 7=[9,1,13,12,9,5,11+4*n] ∧
    (wordPrefix (columnSum b B) 7=[4,10,16,5,9,12,15+2*n] ∨
      wordPrefix (columnSum b B) 7=[4,10,16,5,14,12,5+2*n]) ∧
    SelectedGrowingSeventhCases n (columnSum c C) ∧
    SelectedRemainingSeventhCases n (columnSum d D) ∧
    (wordPrefix (columnSum d D) 7=[6,13,9,7,1,9,13+n] →
      TwoStepFamilyOriginalPullback tau W F ((((t-1)-1)-1)-1) D n g final d)

theorem refine_selected_first_family_original_pullback
    (tau W F L n : Nat) (g final r : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : SelectedSeventhActualAncestors (tau-28) L n r) :
    SelectedFirstFamilyOriginalPullback tau W F (tau-28) L n g final r := by
  have hn : n<2 := old.2.2.1
  obtain ⟨a,A,b,B,c,C,d,D,ha,hb,hc,hd,hAL,hBA,hCB,hDC,
    hA12,hB12,hC11,hD11,haAge,hbAge,hcAge,hdAge,
    haWidth,hbWidth,hcWidth,hdWidth,haMap,hbMap,hcMap,hdMap,
    haMode,hbMode,hcMode,hdMode,haPrefix,hbPrefix,hcCases,hdCases⟩ :=
    old.2.2.2.2
  have time0 : (tau-28)+28=tau := by omega
  refine ⟨old,time0,a,A,b,B,c,C,d,D,ha,hb,hc,hd,hAL,hBA,hCB,hDC,
    hA12,hB12,hC11,hD11,haAge,hbAge,hcAge,hdAge,
    haWidth,hbWidth,hcWidth,hdWidth,haMap,hbMap,hcMap,hdMap,
    haMode,hbMode,hcMode,hdMode,haPrefix,hbPrefix,hcCases,hdCases,?_⟩
  intro hfamily
  have history := actual_six_thirteen_one_nine_first_family_incoming
    (((((tau-28)-1)-1)-1)-1) D n d (by omega) hn hd hfamily
  have time1 : (((((tau-28)-1)-1)-1)-1)+32=tau := by omega
  exact refine_two_step_family_original_pullback
    tau W F (((((tau-28)-1)-1)-1)-1) D n g final d segment0 history time1

def OriginalFirstHitFirstFamilyLink
    (tau W F P V R S v : Nat) (g final p c s : Nat → Nat) : Prop :=
  FirstHitSegment tau W F g final ∧
  EntryRestrictions tau W F g final ∧
  FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v p c s ∧
  ∃ e a U N,
    2≤tau-19 ∧ (tau-19)-2<tau-19 ∧ ((tau-19)-2)+7=(tau-19)+5 ∧
    FirstGrowingActualFrame ((tau-19)-2) U N P V v e a p c ∧
    FirstGrowingActualEighthHistory ((tau-19)-2) U N P V v e a p c ∧
    OriginalFifthActualSuccessorHistory ((tau-19)-2) R S s ∧
    FirstGrowingFifteenSelectedSeventhHistory ((tau-19)-2) U N P V v e a p c ∧
    ((tau-19)-2)+21=tau ∧
    (((tau-19)-2)-7)=tau-28 ∧
    (∀ (Q n : Nat) (r : Nat → Nat),
      SelectedSeventhActualAncestors (tau-28) Q n r →
      SelectedFirstFamilyOriginalPullback tau W F (tau-28) Q n g final r)

theorem first_hit_first_family_original_link
    (tau W F P V R S v : Nat) (g final p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v p c s) :
    OriginalFirstHitFirstFamilyLink tau W F P V R S v g final p c s := by
  obtain ⟨e,a,U,N,ht,hage,htime,frame,eighth,successor⟩ := old.2
  have reduced := refine_first_growing_actual_eighth_reduced
    ((tau-19)-2) U N P V v e a p c eighth
  have attached := refine_first_growing_fifteen_original
    ((tau-19)-2) U N P V v e a p c reduced
  have remaining := refine_first_growing_fifteen_remaining_from_original
    ((tau-19)-2) U N P V v e a p c attached
  have selected := refine_first_growing_fifteen_selected_seventh_from_remaining
    ((tau-19)-2) U N P V v e a p c remaining
  refine ⟨segment0,first_hit_k1_entry_restrictions tau W F g final segment0,
    old,e,a,U,N,ht,hage,htime,frame,eighth,successor,selected.2,
    by omega,by omega,?_⟩
  intro Q n r branch
  exact refine_selected_first_family_original_pullback
    tau W F Q n g final r segment0 branch


/-- The unconditional original entrance is retained. The additional callback
uses an existing selected FirstP branch at its original C2 time; it does not
assert that every first-hit segment has that branch. -/
theorem first_hit_k1_first_family_original_entrance
    (tau W F : Nat) (g final : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final) :
    ∃ p K,
      IncomingSeventeenC2BOneHighReturnSuccessor tau W F K g final p ∧
      (∀ (P V R S v : Nat) (a c s : Nat → Nat),
        FirstPHighReturnOriginalSuccessorHistory (tau-19) P V R S v a c s →
        OriginalFirstHitFirstFamilyLink tau W F P V R S v g final a c s) := by
  obtain ⟨p,K,old⟩ :=
    first_hit_k1_c2_bone_high_return_successor tau W F g final segment0
  refine ⟨p,K,old,?_⟩
  intro P V R S v a c s branch
  exact first_hit_first_family_original_link
    tau W F P V R S v g final a c s segment0 branch

def FirstHitOneFourSuccessorLink
    (tau W F L R S v : Nat) (g final d s : Nat → Nat) : Prop :=
  OneFourSevenFourActualSuccessorHistory (tau-18) L R S v d s ∧
  ∃ p H a b c n k m,
    (
      Canonical (orbit 196 ((tau-18)-1)) p H ∧ 6≤H ∧ (tau-18)-1<(tau-18) ∧ H+1=L ∧
          nextWidth (columnSum p H) H=L ∧
          (∀ i, i<L → nextColumns (columnSum p H) H i=columnSum d L i) ∧
          DecimalDigits.carry (columnSum p H) H=1 ∧
          a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ k<2 ∧ m<2 ∧
          wordPrefix (columnSum p H) 6=
            [10,3+9*a,4+9*b,9*c,5+9*n,2+v+9*k] ∧
          DecimalDigits.carry (columnSum p H) 1=1 ∧
          DecimalDigits.carry (columnSum p H) 2=a ∧
          DecimalDigits.carry (columnSum p H) 3=b ∧
          DecimalDigits.carry (columnSum p H) 4=c ∧
          DecimalDigits.carry (columnSum p H) 5=n ∧
          DecimalDigits.carry (columnSum p H) 6=k ∧
          DecimalDigits.carry (columnSum p H) (H-1)=a ∧
          DecimalDigits.carry (columnSum p H) (H-2)=b ∧
          DecimalDigits.carry (columnSum p H) (H-3)=c ∧
          DecimalDigits.carry (columnSum p H) (H-4)=n ∧
          DecimalDigits.carry (columnSum p H) (H-5)=k ∧
          DecimalDigits.carry (columnSum p H) (H-6)=m ∧
          SevenColumn.carry (columnSum p H 5) m=k ∧
          c≤b ∧ c≤n ∧ (a=0 → b=0 → c=0 → n=0) ∧
          TerminalZeroIncomingCases ((tau-18)-1) H v p a b c n k ∧
          (a=0 → b=0 → FirstPHighSixthZeroHistory ((tau-18)-1) H v p)
          ∧ (a=0 → b=0 → FirstPHighSixthZeroGrowingHistory ((tau-18)-1) H v p)
          ∧ (a=0 → b=0 → FirstPHighSixthGrowingSecondBitHistory ((tau-18)-1) H v p)
          ∧ (a=0 → b=0 → FirstPHighSixthGrowingHighReturnHistory ((tau-18)-1) H v p)
          ∧ (a=0 → b=0 → FirstPHighReturnActualHistory ((tau-18)-1) H L v p d)
          ∧ (a=0 → b=0 →
            FirstPHighReturnOriginalSuccessorHistory ((tau-18)-1) H L R S v p d s)
    ) ∧
    (a=0 → b=0 →
      OriginalFirstHitFirstFamilyLink tau W F H L R S v g final p d s)

private theorem refine_first_hit_one_four_successor_link
    (tau W F L R S v : Nat) (g final d s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : OneFourSevenFourActualSuccessorHistory (tau-18) L R S v d s) :
    FirstHitOneFourSuccessorLink tau W F L R S v g final d s := by
  have hprevious := old
  obtain ⟨p,H,a,b,c,n,k,m,base⟩ := hprevious
  refine ⟨old,p,H,a,b,c,n,k,m,base,?_⟩
  intro ha0 hb0
  rcases base with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hchild⟩
  have branch := hchild ha0 hb0
  have time0 : (tau-18)-1=tau-19 := by omega
  rw [time0] at branch
  exact first_hit_first_family_original_link
    tau W F H L R S v g final p d s segment0 branch

def FirstHitGrowingSuccessorLink
    (tau W F L S j u : Nat) (g final d s : Nat → Nat) : Prop :=
  OriginalGrowingActualSuccessorHistory (tau-15) L S j u d s ∧
  ∃ e f a,
      SameNongrowingFourStep (tau-15) L d e L [9,14,18,16] [4,17,8,18] ∧
          SameNongrowingFourStep ((tau-15)-1) L e f L [4,17,8,18] [2,8,14,8] ∧
          SameNongrowingFourStep ((tau-15)-2) L f a L [2,8,14,8] [1,4,7,4] ∧
          wordPrefix (columnSum e L) 5=[4,17,8,18,1+j+5*u-j*u] ∧
          wordPrefix (columnSum f L) 5=[2,8,14,8,10+j+3*u-j*u] ∧
          wordPrefix (columnSum a L) 5=[1,4,7,4,5+u] ∧
          DecimalDigits.carry (columnSum e L) 5=0 ∧
          DecimalDigits.carry (columnSum f L) 5=1 ∧
          DecimalDigits.carry (columnSum a L) 5=0 ∧
          DecimalDigits.carry (columnSum e L) (L-5)+j+u=1+2*j*u ∧
          DecimalDigits.carry (columnSum f L) (L-5)+j+u=1+j*u ∧
          DecimalDigits.carry (columnSum a L) (L-5)+j*u=j+u ∧
          11≤L
    ∧ ∃ v,
    (
      v<2 ∧
            DecimalDigits.carry (columnSum d L) (L-5)=v ∧
            DecimalDigits.carry (columnSum d L) 6=v ∧
            columnSum a L 5+j*u=7+3*j+3*u+v ∧
            DecimalDigits.carry (columnSum a L) (L-6)+j+u=1+2*j*u ∧
            DecimalDigits.carry (columnSum a L) 6+j*u=j+u ∧
            (j=0 → u=0 → OneFourSevenFourZeroRefinedHistory ((tau-15)-3) L v a) ∧
            (j=0 → u=0 → OneFourSevenFourSixthZeroHistory ((tau-15)-3) L v a)
            ∧ (j=0 → u=0 → OneFourSevenFourSixthGrowingHistory ((tau-15)-3) L v a)
            ∧ (j=0 → u=0 → OneFourSevenFourGrowingSecondBitHistory ((tau-15)-3) L v a)
          ∧ (j=0 → u=0 → OneFourSevenFourGrowingHighReturnHistory ((tau-15)-3) L v a)
          ∧ (j=0 → u=0 → OneFourSevenFourActualHighReturnHistory ((tau-15)-3) L v a)
          ∧ (j=0 → u=0 →
            OneFourSevenFourActualSuccessorHistory ((tau-15)-3) L L S v a s)
    ) ∧
    (j=0 → u=0 →
      FirstHitOneFourSuccessorLink tau W F L L S v g final a s)

private theorem refine_first_hit_growing_successor_link
    (tau W F L S j u : Nat) (g final d s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : OriginalGrowingActualSuccessorHistory (tau-15) L S j u d s) :
    FirstHitGrowingSuccessorLink tau W F L S j u g final d s := by
  have hprevious := old
  obtain ⟨_,_,_,_,_,_,e,f,a,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,v,base⟩ := hprevious
  refine ⟨old,e,f,a,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,v,base,?_⟩
  intro hj0 hu0
  rcases base with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hchild⟩
  have branch := hchild hj0 hu0
  have time0 : (tau-15)-3=tau-18 := by omega
  rw [time0] at branch
  exact refine_first_hit_one_four_successor_link
    tau W F L L S v g final a s segment0 branch

def FirstHitBOneHighReturnLink
    (tau W F L j c n : Nat) (g final d : Nat → Nat) : Prop :=
  BOneFifthHighReturnSuccessorCases (tau-14) L j c n d ∧
  ∃ e K,
    (
      Canonical (orbit 196 ((tau-14)-1)) e K ∧
          6≤K ∧ (tau-14)-1<(tau-14) ∧
          nextWidth (columnSum e K) K=L ∧
          (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
          ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=L ∧
            wordPrefix (columnSum e K) 4=[5,2,7,3+5*c] ∧
            BOneNongrowingFifthFrame j c n K (columnSum e K)) ∨
           (c=1 ∧ DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=L ∧
            wordPrefix (columnSum e K) 4=[9,14,18,16] ∧
            BOneGrowingEarlierFrame ((tau-14)-1) K j n e ∧
            (j=0 → ∀ sigma, (tau-14)=sigma+7 →
              OriginalFifthActualSuccessorHistory sigma K L d) ∧
            (j=0 → ∀ u, BOneGrowingEarlierHistory ((tau-14)-1) K 0 u e → u=0 →
              OriginalGrowingSixthZeroHistory ((tau-14)-1) K 0 0 e)))
          ∧ (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
            ∀ u, BOneGrowingEarlierHistory ((tau-14)-1) K 0 u e → u=0 →
              OriginalGrowingSixthGrowingHistory ((tau-14)-1) K 0 0 e)
          ∧ (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
            ∀ u, BOneGrowingEarlierHistory ((tau-14)-1) K 0 u e → u=0 →
              OriginalGrowingSecondBitHistory ((tau-14)-1) K 0 0 e)
          ∧ (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
            ∀ u, BOneGrowingEarlierHistory ((tau-14)-1) K 0 u e → u=0 →
              OriginalGrowingHighReturnHistory ((tau-14)-1) K 0 0 e)
          ∧ (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
            ∀ u, BOneGrowingEarlierHistory ((tau-14)-1) K 0 u e → u=0 →
              OriginalGrowingActualHighReturnHistory ((tau-14)-1) K 0 0 e)
          ∧ (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
            ∀ u, BOneGrowingEarlierHistory ((tau-14)-1) K 0 u e → u=0 →
              OriginalGrowingActualSuccessorHistory ((tau-14)-1) K L 0 0 e d)
    ) ∧
    (DecimalDigits.carry (columnSum e K) K=1 → j=0 →
      ∀ u, BOneGrowingEarlierHistory ((tau-14)-1) K 0 u e → u=0 →
        FirstHitGrowingSuccessorLink tau W F K L 0 0 g final e d)

private theorem refine_first_hit_bone_high_return_link
    (tau W F L j c n : Nat) (g final d : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : BOneFifthHighReturnSuccessorCases (tau-14) L j c n d) :
    FirstHitBOneHighReturnLink tau W F L j c n g final d := by
  have hprevious := old
  obtain ⟨e,K,base⟩ := hprevious
  refine ⟨old,e,K,base,?_⟩
  intro hmode hj0 u history hu0
  rcases base with ⟨_,_,_,_,_,_,_,_,_,_,hchild⟩
  have branch := hchild hmode hj0 u history hu0
  have time0 : (tau-14)-1=tau-15 := by omega
  rw [time0] at branch
  exact refine_first_hit_growing_successor_link
    tau W F K L 0 0 g final e d segment0 branch

def FirstHitC2TerminalLink
    (tau W F V j : Nat) (g final z : Nat → Nat) : Prop :=
  C2TerminalBOneHighReturnSuccessorSource (tau-13) V j z ∧
  ∃ digits K a b c n m,
    (
      Canonical (orbit 196 ((tau-13)-1)) digits K ∧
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
          (b=0 → BZeroGrowingEarlier ((tau-13)-1) K j digits) ∧
          (b=0 → BZeroSixthCases j (columnSum digits K 5)) ∧
          (b=1 → BOneIncomingHistory ((tau-13)-1) K c digits) ∧
          (b=0 → BZeroGrowingEarlierReduced ((tau-13)-1) K j digits) ∧
          (b=0 → BZeroGrowingEarlierForced ((tau-13)-1) K j digits) ∧
          (b=1 → BOneFifthHistory ((tau-13)-1) K j c n digits) ∧
          (b=1 → BOneSixthCases j c n (columnSum digits K 5) ∧
            DecimalDigits.carry (columnSum z V) (V-5)=1 ∧
            9+2*j≤columnSum z V 5) ∧
          (b=1 → BOneFifthEarlierHistory ((tau-13)-1) K j c n digits)
          ∧ (b=1 → BOneFifthActualSuccessorCases ((tau-13)-1) K j c n digits)
          ∧ (b=1 → BOneFifthSixthZeroCases ((tau-13)-1) K j c n digits)
          ∧ (b=1 → BOneFifthSixthGrowingCases ((tau-13)-1) K j c n digits)
          ∧ (b=1 → BOneFifthGrowingSecondBitCases ((tau-13)-1) K j c n digits)
          ∧ (b=1 → BOneFifthGrowingHighReturnCases ((tau-13)-1) K j c n digits)
          ∧ (b=1 → BOneFifthActualHighReturnCases ((tau-13)-1) K j c n digits)
          ∧ (b=1 → BOneFifthHighReturnSuccessorCases ((tau-13)-1) K j c n digits)
    ) ∧
    (b=1 → FirstHitBOneHighReturnLink tau W F K j c n g final digits)

private theorem refine_first_hit_c2_terminal_link
    (tau W F V j : Nat) (g final z : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : C2TerminalBOneHighReturnSuccessorSource (tau-13) V j z) :
    FirstHitC2TerminalLink tau W F V j g final z := by
  have hprevious := old
  obtain ⟨digits,K,a,b,c,n,m,base⟩ := hprevious
  refine ⟨old,digits,K,a,b,c,n,m,base,?_⟩
  intro hb1
  rcases base with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hchild⟩
  have branch := hchild hb1
  have time0 : (tau-13)-1=tau-14 := by omega
  rw [time0] at branch
  exact refine_first_hit_bone_high_return_link
    tau W F K j c n g final digits segment0 branch

def FirstHitOriginalC2Link
    (tau W F V : Nat) (g final v : Nat → Nat) : Prop :=
  OriginalC2BOneHighReturnSuccessorHistory (tau-2) V v ∧
  ∃ b y z j,
    (
      j<2 ∧
          SameNongrowingFourStep ((tau-2)-8) V v b V [10,5,9,2] [5,2,9,11] ∧
          SameNongrowingFourStep ((tau-2)-9) V b y V [5,2,9,11] [2,11,9,5] ∧
          SameNongrowingFourStep ((tau-2)-10) V y z V [2,11,9,5] [1,5,9,12] ∧
          wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
          DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
          DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
          DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
          C2TerminalBOneSixthZeroSource ((tau-2)-11) V j z
          ∧ C2TerminalBOneSixthGrowingSource ((tau-2)-11) V j z
          ∧ C2TerminalBOneGrowingSecondBitSource ((tau-2)-11) V j z
          ∧ C2TerminalBOneGrowingHighReturnSource ((tau-2)-11) V j z
          ∧ C2TerminalBOneActualHighReturnSource ((tau-2)-11) V j z
          ∧ C2TerminalBOneHighReturnSuccessorSource ((tau-2)-11) V j z
    ) ∧
    FirstHitC2TerminalLink tau W F V j g final z

private theorem refine_first_hit_original_c2_link
    (tau W F V : Nat) (g final v : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (old : OriginalC2BOneHighReturnSuccessorHistory (tau-2) V v) :
    FirstHitOriginalC2Link tau W F V g final v := by
  obtain ⟨b,y,z,j,base⟩ := old.2
  refine ⟨old,b,y,z,j,base,?_⟩
  rcases base with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hchild⟩
  have time0 : (tau-2)-11=tau-13 := by omega
  rw [time0] at hchild
  exact refine_first_hit_c2_terminal_link tau W F V j g final z segment0 hchild

/-- The original entrance and all original guarded witnesses are retained.
The appended callbacks are invoked on those same witnesses. No FirstP or
shifted FirstHitSegment is introduced as a new public premise. -/
def FirstHitSameFirstFamilyLink
    (tau W F K : Nat) (g final p : Nat → Nat) : Prop :=
  IncomingSeventeenC2BOneHighReturnSuccessor tau W F K g final p ∧
  FirstHitSegment tau W F g final ∧
  (GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (tau-2) K s J V p e f a h r q u v →
      FirstHitOriginalC2Link tau W F V g final v)

theorem first_hit_k1_same_first_family_link
    (tau W F : Nat) (g final : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final) :
    ∃ p K, FirstHitSameFirstFamilyLink tau W F K g final p := by
  obtain ⟨p,K,old⟩ :=
    first_hit_k1_c2_bone_high_return_successor tau W F g final segment0
  refine ⟨p,K,old,segment0,?_⟩
  intro hgrowing s J V e f a h r q u v attachment
  exact refine_first_hit_original_c2_link tau W F V g final v segment0
    (old.original_c2 hgrowing s J V e f a h r q u v attachment)

end CapActualFirstHitFirstFamilyZeroSixthLink

#print axioms CapActualFirstHitFirstFamilyZeroSixthLink.refine_selected_first_family_original_pullback
#print axioms CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_first_family_original_link

#print axioms CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_first_family_original_entrance

#print axioms CapActualFirstHitFirstFamilyZeroSixthLink.first_hit_k1_same_first_family_link
