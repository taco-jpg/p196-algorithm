import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2SourceRestriction
import P196.Actual196C2NongrowingSixColumnObstruction

/-!
The original first-hit interface with the selected sixth-column exclusion.
The SAME terminal growing-source witnesses and every original conjunction
are retained literally, then extended by a derived width and one nonmembership.
The original FirstHitSegment remains the sole hypothesis of the final theorem.

The fifteen-row exclusion is partial: every original bit assignment still
has open alternatives. The forty-four-row forward DATA is not imported or
asserted here. No generic seed is identified with orbit196, no original age
or width guard is added, and no global196 exclusion is claimed.
All inherited history/adapter structure is attributed to exact source
e1d0303f839e29690e923fc69b17252a8f7dffff, with zero adapter novelty.
The new finite actual-time restriction is source ba1a44a5f209022ffc635810edec92f9b6623095.
Both parent native stages remain Root-owned; this source has never been executed.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2SixthRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage
open Actual196OneGrowthFirstHitSeventeenWordCoupling
open Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion
open Actual196OneGrowthFirstHitSeventeenOriginalC2SourceRestriction
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem source_prefix_width_nine
    (q : Nat → Nat) (K b c j n : Nat)
    (ha : Admissible K q) (hK : 5≤K) (hj : j<2)
    (hp : wordPrefix q 5=[10,4,5+9*b,7+9*c,2+j+9*n]) :
    9≤K := by
  have h0 := congrArg (fun p : List Nat => p.getD 0 0) hp
  have h1 := congrArg (fun p : List Nat => p.getD 1 0) hp
  have h2 := congrArg (fun p : List Nat => p.getD 2 0) hp
  have h3 := congrArg (fun p : List Nat => p.getD 3 0) hp
  have h4 := congrArg (fun p : List Nat => p.getD 4 0) hp
  change q 0=10 at h0
  change q 1=4 at h1
  change q 2=5+9*b at h2
  change q 3=7+9*c at h3
  change q 4=2+j+9*n at h4
  have hn5 : K≠5 := by
    intro heq
    subst K
    have h := ha.2.2.2.1 0 (by decide)
    change q 0=q 4 at h
    rw [h0,h4] at h
    omega
  have hn6 : K≠6 := by
    intro heq
    subst K
    have h := ha.2.2.2.1 1 (by decide)
    change q 1=q 4 at h
    rw [h1,h4] at h
    omega
  have hn7 : K≠7 := by
    intro heq
    subst K
    have h := ha.2.2.2.1 2 (by decide)
    change q 2=q 4 at h
    rw [h2,h4] at h
    omega
  have hn8 : K≠8 := by
    intro heq
    subst K
    have h := ha.2.2.2.1 3 (by decide)
    change q 3=q 4 at h
    rw [h3,h4] at h
    omega
  omega

def C2TerminalSixthSource (t V j : Nat) (z : Nat → Nat) : Prop :=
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
      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots

private theorem refine_terminal_sixth_source
    (t V j : Nat) (z : Nat → Nat) (hj : j<2)
    (old : C2TerminalGrowingSource t V j z) :
    C2TerminalSixthSource t V j z := by
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail⟩ := old
  have hshape : wordPrefix (columnSum digits K) 5=
      [10,4,5+9*b,7+9*c,2+j+9*n] := by
    simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hs
  have hK9 := source_prefix_width_nine (columnSum digits K) K b c j n
    (canonical_admissible _ _ _ hd) hK5 hj hshape
  have hnot : wordPrefix (columnSum digits K) 6 ∉
      Actual196C2NongrowingSixColumnObstruction.excludedSixthRoots := by
    intro hmem
    exact Actual196C2NongrowingSixColumnObstruction.actual_excluded_c2_sixth_root_impossible
      (t-1) K digits (by omega) hd hmem
  exact ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot⟩

def OriginalC2SixthRestrictedHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalSixthSource (t-11) V j z

theorem refine_original_c2_sixth_restricted
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2SourceRestrictedHistory t V v) :
    OriginalC2SixthRestrictedHistory t V v := by
  obtain ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  exact ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,
    refine_terminal_sixth_source (t-11) V j z hj hsource⟩

theorem original_c2_sixth_preserves_history
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2SixthRestrictedHistory t V v) :
    OriginalC2SourceRestrictedHistory t V v := by
  obtain ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,a,bits,c,n,m,hd,ha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,_hK9,_hnot⟩ := hsource
  exact ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,a,bits,c,n,m,hd,ha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail⟩

structure IncomingSeventeenC2SixthRestricted
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2SourceRestricted t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2SixthRestrictedHistory (t-2) V v

theorem incoming_seventeen_c2_sixth_restricted
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2SourceRestricted t W L K g d p) :
    IncomingSeventeenC2SixthRestricted t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  exact refine_original_c2_sixth_restricted (t-2) V v
    (old.original_c2 hg s J V e f a h r q u v history)

theorem first_hit_k1_c2_sixth_restricted
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2SixthRestricted t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_source_restricted t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_sixth_restricted t W L K g d p old⟩

#print axioms refine_original_c2_sixth_restricted
#print axioms original_c2_sixth_preserves_history
#print axioms incoming_seventeen_c2_sixth_restricted
#print axioms first_hit_k1_c2_sixth_restricted

end Actual196OneGrowthFirstHitSeventeenOriginalC2SixthRestriction
