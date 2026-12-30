import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2OuterBit
import P196.Actual196C2NineFourteenNineRestriction

/-!
Source-only attachment to the original full first-hit C2 history.
The original OuterBit record, every original terminal bit and full map,
the nongrowing and fourth-sixteen alternatives, and the b-one history remain.
The existing b-zero witness is extended by two SAME nongrowing predecessors.
The terminal row [2,8,14,13,5..8] retains both incoming modes.
No additional original age, width, or incoming-mode premise is introduced.
-/ 
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def BZeroGrowingEarlierReduced (t L j : Nat) (digits : Nat → Nat) : Prop :=
  ∃ earlier K u, Canonical (orbit 196 (t-1)) earlier K ∧
    5≤K ∧ K+1=L ∧ t-1<t ∧ K<L ∧ u<2 ∧
    nextWidth (columnSum earlier K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum earlier K) K i=columnSum digits L i) ∧
    DecimalDigits.carry (columnSum earlier K) K=1 ∧
    wordPrefix (columnSum earlier K) 5=[9,14,9,16,4+j+9*u] ∧
    OverflowTail [4,5,7,11+j] (segment (columnSum earlier K) 1 4) 9 0 1 ∧
    8≤K ∧ NineFourteenNineEarlierHistory (t-1) K earlier

private theorem refine_bzero_growing_earlier
    (t L j : Nat) (digits : Nat → Nat) (hL : 9≤L) (hj : j<2)
    (old : BZeroGrowingEarlier t L j digits) :
    BZeroGrowingEarlierReduced t L j digits := by
  obtain ⟨earlier,K,u,he,hK5,hKL,ht,hwidth,hu,hw,hcols,hg,hp,htail⟩ := old
  have hK8 : 8≤K := by omega
  have hmore := actual_nine_fourteen_nine_sixteen_earlier_history
    (t-1) K (4+j+9*u) earlier (by omega) (by omega) (by omega) (by omega) he hp
  exact ⟨earlier,K,u,he,hK5,hKL,ht,hwidth,hu,hw,hcols,hg,hp,htail,hK8,hmore⟩

def C2TerminalBZeroEarlierSource (t V j : Nat) (z : Nat → Nat) : Prop :=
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
    (b=0 → BZeroGrowingEarlierReduced (t-1) K j digits)

private theorem refine_terminal_bzero_earlier
    (t V j : Nat) (z : Nat → Nat) (hj : j<2)
    (old : C2TerminalBOneIncomingSource t V j z) :
    C2TerminalBZeroEarlierSource t V j z := by
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone⟩ := old
  refine ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,?_⟩
  intro hb0
  exact refine_bzero_growing_earlier (t-1) K j digits hK9 hj (hearlier hb0)

def OriginalC2BZeroEarlierHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalBZeroEarlierSource (t-11) V j z

theorem refine_original_c2_bzero_earlier
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2BOneIncomingHistory t V v) :
    OriginalC2BZeroEarlierHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    refine_terminal_bzero_earlier (t-11) V j z hj hsource⟩

theorem original_c2_bzero_earlier_preserves_history
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2BZeroEarlierHistory t V v) :
    OriginalC2BOneIncomingHistory t V v := by
  obtain ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone,_hmore⟩ := hsource
  exact ⟨hng,bd,y,z,j,hj,hbd,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,
    hearlier,hsixth,hbone⟩

structure IncomingSeventeenC2BZeroEarlier
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2OuterBit t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BZeroEarlierHistory (t-2) V v

theorem incoming_seventeen_c2_bzero_earlier
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2OuterBit t W L K g d p) :
    IncomingSeventeenC2BZeroEarlier t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  exact refine_original_c2_bzero_earlier (t-2) V v
    (old.previous.original_c2 hg s J V e f a h r q u v history)

theorem incoming_seventeen_c2_bzero_earlier_preserves_history
    (t W L K : Nat) (g d p : Nat → Nat)
    (history : IncomingSeventeenC2BZeroEarlier t W L K g d p) :
    IncomingSeventeenC2OuterBit t W L K g d p :=
  history.previous

theorem first_hit_k1_c2_bzero_earlier
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BZeroEarlier t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_outer_bit t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bzero_earlier t W L K g d p old⟩

end Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier

#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier.refine_original_c2_bzero_earlier
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier.original_c2_bzero_earlier_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier.incoming_seventeen_c2_bzero_earlier
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier.incoming_seventeen_c2_bzero_earlier_preserves_history
#print axioms Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroEarlier.first_hit_k1_c2_bzero_earlier
