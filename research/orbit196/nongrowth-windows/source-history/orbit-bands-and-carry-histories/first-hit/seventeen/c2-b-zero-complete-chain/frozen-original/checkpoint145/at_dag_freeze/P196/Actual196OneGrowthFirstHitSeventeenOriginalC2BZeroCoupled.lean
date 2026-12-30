import P196.Actual196C2BZeroGrowingTerminalRestriction
import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroGrowing

/-!
The original FirstHitSegment alone supplies this additional restriction.
The complete previous C2 record and both later b alternatives are retained.
On its b-zero arm, the SAME R, A, B, and growing source e are selected from
the existing genuine-predecessor history, with their full maps and times.
The new scalar conclusion is attached to those witnesses only.
The existential lifting architecture is attributed to c34edc020b80cd4379a282717a872940305cfdcd.
Its old record retention and composition receive zero independent credit.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroCoupled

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
open Actual196C2BZeroGrowingTerminalRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def NineFourteenNineCoupledHistory
    (t L j u : Nat) (S : Nat → Nat) (digits : Nat → Nat) : Prop :=
  ∃ a b, Canonical (orbit 196 (t-1)) a L ∧
    Canonical (orbit 196 (t-2)) b L ∧
    nextWidth (columnSum a L) L=L ∧
    (∀ i, i<L → nextColumns (columnSum a L) L i=columnSum digits L i) ∧
    DecimalDigits.carry (columnSum a L) L=0 ∧
    wordPrefix (columnSum a L) 4=[4,17,9,7] ∧
    DecimalDigits.carry (columnSum a L) (L-4)=1 ∧
    12≤columnSum a L 4 ∧ columnSum a L 4≤17 ∧
    nextWidth (columnSum b L) L=L ∧
    (∀ i, i<L → nextColumns (columnSum b L) L i=columnSum a L i) ∧
    DecimalDigits.carry (columnSum b L) L=0 ∧
    wordPrefix (columnSum b L) 4=[2,8,14,13] ∧
    DecimalDigits.carry (columnSum b L) (L-4)=0 ∧
    5≤columnSum b L 4 ∧ columnSum b L 4≤8 ∧
    ∃ e K, Canonical (orbit 196 (t-3)) e K ∧
      6≤K ∧ K+1=L ∧ nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum b L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      CoupledGrowingResidual L K j u S (columnSum digits L)
        (columnSum a L) (columnSum b L) (columnSum e K)

def BZeroGrowingEarlierCoupled (t L j : Nat) (digits : Nat → Nat) : Prop :=
  ∃ earlier K u, Canonical (orbit 196 (t-1)) earlier K ∧
    5≤K ∧ K+1=L ∧ t-1<t ∧ K<L ∧ u<2 ∧
    nextWidth (columnSum earlier K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum earlier K) K i=columnSum digits L i) ∧
    DecimalDigits.carry (columnSum earlier K) K=1 ∧
    wordPrefix (columnSum earlier K) 5=[9,14,9,16,4+j+9*u] ∧
    OverflowTail [4,5,7,11+j] (segment (columnSum earlier K) 1 4) 9 0 1 ∧
    8≤K ∧ NineFourteenNineEarlierHistory (t-1) K earlier ∧
    NineFourteenNineGrowingHistory (t-1) K earlier ∧
    NineFourteenNineCoupledHistory (t-1) K j u (columnSum digits L) earlier

private theorem refine_bzero_coupled
    (t L j : Nat) (digits : Nat → Nat) (hj : j<2)
    (hsix : BZeroSixthCases j (columnSum digits L 5))
    (old : BZeroGrowingEarlierForced t L j digits) :
    BZeroGrowingEarlierCoupled t L j digits := by
  obtain ⟨earlier,K,u,he,hK5,hKL,ht,hwidth,hu,hw,hcols,hg,hp,htail,
    hK8,hmore,hforced⟩ := old
  have hforcedSaved := hforced
  obtain ⟨a,b,ha,hb,hwA,hmapA,hnA,hpA,hrA,hAlo,hAhi,
    hwB,hmapB,hnB,hpB,hrB,hBlo,hBhi,e,H,hd,hH6,hHK,hwD,hmapD,hgD⟩ := hforced
  have hR : Admissible K (columnSum earlier K) := canonical_admissible _ _ _ he
  have hA : Admissible K (columnSum a K) := canonical_admissible _ _ _ ha
  have hB : Admissible K (columnSum b K) := canonical_admissible _ _ _ hb
  have hD : Admissible H (columnSum e H) := canonical_admissible _ _ _ hd
  have hmapR : ∀ i, i<K+1 →
      nextColumns (columnSum earlier K) K i=columnSum digits L i := by
    intro i hi
    exact hcols i (by omega)
  have hnew := coupled_bzero_growing_terminal K H j u
    (columnSum digits L) (columnSum earlier K) (columnSum a K)
    (columnSum b K) (columnSum e H) hK8 hHK hj hu
    hR hA hB hD hmapR hmapA hmapB hmapD hg hnA hnB hgD
    hp hpA hpB hAlo hAhi hBlo hBhi hsix
  have hcoupled : NineFourteenNineCoupledHistory (t-1) K j u
      (columnSum digits L) earlier :=
    ⟨a,b,ha,hb,hwA,hmapA,hnA,hpA,hrA,hAlo,hAhi,
      hwB,hmapB,hnB,hpB,hrB,hBlo,hBhi,e,H,hd,hH6,hHK,hwD,hmapD,hgD,hnew⟩
  exact ⟨earlier,K,u,he,hK5,hKL,ht,hwidth,hu,hw,hcols,hg,hp,htail,
    hK8,hmore,hforcedSaved,hcoupled⟩

def C2TerminalBZeroCoupledSource (t V j : Nat) (z : Nat → Nat) : Prop :=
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
    (b=0 → BZeroGrowingEarlierCoupled (t-1) K j digits)

private theorem refine_terminal_bzero_coupled
    (t V j : Nat) (z : Nat → Nat) (hj : j<2)
    (old : C2TerminalBZeroForcedGrowingSource t V j z) :
    C2TerminalBZeroCoupledSource t V j z := by
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced⟩ := old
  refine ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,?_⟩
  intro hb0
  exact refine_bzero_coupled (t-1) K j digits hj (hsixth hb0) (hforced hb0)

def OriginalC2BZeroCoupledHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalBZeroCoupledSource (t-11) V j z

theorem refine_original_c2_bzero_coupled
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BZeroForcedGrowingHistory t V v) :
    OriginalC2BZeroCoupledHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    refine_terminal_bzero_coupled (t-11) V j z hj hsource⟩

theorem original_c2_bzero_coupled_preserves_history
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2BZeroCoupledHistory t V v) :
    OriginalC2BZeroForcedGrowingHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced,_hcoupled⟩ := hsource
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,hmore,hforced⟩

structure IncomingSeventeenC2BZeroCoupled
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2BZeroForcedGrowing t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BZeroCoupledHistory (t-2) V v

theorem incoming_seventeen_c2_bzero_coupled
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2BZeroForcedGrowing t W L K g d p) :
    IncomingSeventeenC2BZeroCoupled t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  exact refine_original_c2_bzero_coupled (t-2) V v
    (old.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bzero_coupled_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BZeroCoupled t W L K g d p) :
    IncomingSeventeenC2BZeroForcedGrowing t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bzero_coupled
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BZeroCoupled t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_bzero_forced_growing t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bzero_coupled t W L K g d p old⟩

#print axioms refine_original_c2_bzero_coupled
#print axioms original_c2_bzero_coupled_preserves_history
#print axioms incoming_seventeen_c2_bzero_coupled
#print axioms incoming_seventeen_c2_bzero_coupled_preserves_history
#print axioms first_hit_k1_c2_bzero_coupled

end Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroCoupled


