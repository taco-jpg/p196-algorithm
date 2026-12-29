import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2NongrowingFifths
import P196.Actual196C2NongrowingFiveColumnObstruction

/-!
Original C2 NG attachment to the finite five-column source restriction.
The SAME terminal [1,5,9,12,9+j] row has its genuine growing predecessor,
with every original map and actual carry retained. The finite actual-time
closure forces source bit a=0 and b=0 implies c=0,n=1; ten assignments remain.

The folded frame utilities and generic growing_source_balance applications
are attributed to their existing defining sources, with zero helper novelty.
The final endpoint starts from the original FirstHitSegment and retains all
other incoming alternatives. It does not prove a global exclusion or a
complete C2 contradiction.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2SourceRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow Agent124.FastPred
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage
open Actual196OneGrowthFirstHitSeventeenRestriction
open Actual196OneGrowthFirstHitSeventeenWordCoupling
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion
open Actual196OneGrowthFirstHitSeventeenOriginalC2NongrowingFifths

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem reverse_frame (q : Nat → Nat) (K i : Nat)
    (ha : Admissible K q) (hi : i < K) :
    SevenColumn.carry (q i) (DecimalDigits.carry q (K-(i+1))) =
      DecimalDigits.carry q (K-i) := by
  have h := (folded_carry_transition q K i hi ha.2.2.2.1).2
  rw [show K-1-i=K-(i+1) by omega] at h
  exact h.symm


private theorem growing_emission (q : Nat → Nat) (K i : Nat)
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



private theorem growing_five_shape
    (q : Nat → Nat) (K j : Nat)
    (ha : Admissible K q) (hK : 4≤K) (hj : j<2)
    (hg : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 5=[1,5,9,12,9+j]) :
    ∃ a b c n m, a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ m<2 ∧ 5≤K ∧
      wordPrefix q 5=[10,4+9*a,5+9*b,7+9*c,2+j+9*n] ∧
      DecimalDigits.carry q 1=1 ∧
      DecimalDigits.carry q 2=a ∧
      DecimalDigits.carry q 3=b ∧
      DecimalDigits.carry q 4=c ∧
      DecimalDigits.carry q 5=n ∧
      DecimalDigits.carry q (K-1)=a ∧
      DecimalDigits.carry q (K-2)=b ∧
      DecimalDigits.carry q (K-3)=c ∧
      DecimalDigits.carry q (K-4)=n ∧
      DecimalDigits.carry q (K-5)=m ∧
      SevenColumn.carry (q 4) m=n := by
  have ht0 := congrArg (fun w : List Nat => w.getD 0 0) hp
  have ht1 := congrArg (fun w : List Nat => w.getD 1 0) hp
  have ht2 := congrArg (fun w : List Nat => w.getD 2 0) hp
  have ht3 := congrArg (fun w : List Nat => w.getD 3 0) hp
  have ht4 := congrArg (fun w : List Nat => w.getD 4 0) hp
  change nextColumns q K 0=1 at ht0
  change nextColumns q K 1=5 at ht1
  change nextColumns q K 2=9 at ht2
  change nextColumns q K 3=12 at ht3
  change nextColumns q K 4=9+j at ht4
  have hip : wordPrefix (nextColumns q K) 4=[1,5,9,12] := by
    change [nextColumns q K 0,nextColumns q K 1,
      nextColumns q K 2,nextColumns q K 3]=[1,5,9,12]
    rw [ht0,ht1,ht2,ht3]
  obtain ⟨hzero,_htail⟩ := growing_four_frame
    1 5 9 12 (by decide) (by decide) q K ha hK hg hip
  change q 0=10 at hzero
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let n := DecimalDigits.carry q (K-4)
  let m := DecimalDigits.carry q (K-5)
  have hab : a<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
    dsimp [a]
    omega
  have hbb : b<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
    dsimp [b]
    omega
  have hcb : c<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
    dsimp [c]
    omega
  have hnb : n<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    dsimp [n]
    omega
  have hmb : m<2 := by
    have h := DecimalDigits.carry_bounded q K ha.2.2.1 (K-5) (by omega)
    dsimp [m]
    omega
  have hl1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [hzero]
  have hr0 := reverse_frame q K 0 ha (by omega)
  change SevenColumn.carry (q 0) a=DecimalDigits.carry q K at hr0
  rw [hzero,hg] at hr0
  have hr1 := reverse_frame q K 1 ha (by omega)
  change SevenColumn.carry (q 1) b=a at hr1
  have hr2 := reverse_frame q K 2 ha (by omega)
  change SevenColumn.carry (q 2) c=b at hr2
  have hr3 := reverse_frame q K 3 ha (by omega)
  change SevenColumn.carry (q 3) n=c at hr3
  have ho1 := growing_emission q K 1 ha (by omega) (by decide) hg
  change nextColumns q K 1=
    SevenColumn.lowDigit (q 1) (DecimalDigits.carry q 1)+
      SevenColumn.lowDigit (q 0) a at ho1
  rw [ht1,hl1,hzero] at ho1
  obtain ⟨hs1,hcarry1⟩ := growing_source_balance
    1 4 1 (q 1) a b (by decide) (by decide) (by decide)
    (by have hbnd := ha.2.2.1 1 (by omega); omega)
    hab hbb hr0 ho1 hr1
  have hl2 : DecimalDigits.carry q 2=a := by
    change SevenColumn.carry (q 1) (DecimalDigits.carry q 1)=a
    rw [hl1]
    exact hcarry1
  rw [hs1] at hr1
  have ho2 := growing_emission q K 2 ha (by omega) (by decide) hg
  change nextColumns q K 2=
    SevenColumn.lowDigit (q 2) (DecimalDigits.carry q 2)+
      SevenColumn.lowDigit (q 1) b at ho2
  rw [ht2,hl2,hs1] at ho2
  obtain ⟨hs2,hcarry2⟩ := growing_source_balance
    4 5 a (q 2) b c (by decide) (by decide) hab
    (by have hbnd := ha.2.2.1 2 (by omega); omega)
    hbb hcb hr1 ho2 hr2
  have hl3 : DecimalDigits.carry q 3=b := by
    change SevenColumn.carry (q 2) (DecimalDigits.carry q 2)=b
    rw [hl2]
    exact hcarry2
  rw [hs2] at hr2
  have ho3 := growing_emission q K 3 ha (by omega) (by decide) hg
  change nextColumns q K 3=
    SevenColumn.lowDigit (q 3) (DecimalDigits.carry q 3)+
      SevenColumn.lowDigit (q 2) c at ho3
  rw [ht3,hl3,hs2] at ho3
  obtain ⟨hs3,hcarry3⟩ := growing_source_balance
    5 7 b (q 3) c n (by decide) (by decide) hbb
    (by have hbnd := ha.2.2.1 3 (by omega); omega)
    hcb hnb hr2 ho3 hr3
  have hl4 : DecimalDigits.carry q 4=c := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3)=c
    rw [hl3]
    exact hcarry3
  have hK5 : 5≤K := by
    by_cases hk5 : 5≤K
    · exact hk5
    · have hk4 : K=4 := by omega
      have hs := ha.2.2.2.1 0 (by omega)
      have heq : q 0=q 3 := by simpa only [hk4] using hs
      rw [hzero,hs3] at heq
      omega
  rw [hs3] at hr3
  have hr4 := reverse_frame q K 4 ha (by omega)
  change SevenColumn.carry (q 4) m=n at hr4
  have ho4 := growing_emission q K 4 ha (by omega) (by decide) hg
  change nextColumns q K 4=
    SevenColumn.lowDigit (q 4) (DecimalDigits.carry q 4)+
      SevenColumn.lowDigit (q 3) n at ho4
  rw [ht4,hl4,hs3] at ho4
  have hbalance : 7+(2+j)=SevenColumn.lowDigit (q 4) c+
      SevenColumn.lowDigit (7+9*c) n := by omega
  obtain ⟨hs4,hcarry4⟩ := growing_source_balance
    7 (2+j) c (q 4) n m (by omega) (by omega) hcb
    (by have hbnd := ha.2.2.1 4 (by omega); omega)
    hnb hmb hr3 hbalance hr4
  have hl5 : DecimalDigits.carry q 5=n := by
    change SevenColumn.carry (q 4) (DecimalDigits.carry q 4)=n
    rw [hl4]
    exact hcarry4
  have hp5 : wordPrefix q 5=[10,4+9*a,5+9*b,7+9*c,2+j+9*n] := by
    change [q 0,q 1,q 2,q 3,q 4]=[10,4+9*a,5+9*b,7+9*c,2+j+9*n]
    rw [hzero,hs1,hs2,hs3,hs4]
  exact ⟨a,b,c,n,m,hab,hbb,hcb,hnb,hmb,hK5,hp5,hl1,hl2,hl3,hl4,hl5,
    rfl,rfl,rfl,rfl,rfl,hr4⟩

/-- Genuine growing predecessor of the SAME terminal row. The source
bits are its actual reverse carries, and all five lower carries, the
following reverse carry and the original full map are retained. -/
def C2TerminalGrowingSource (t V j : Nat) (z : Nat → Nat) : Prop :=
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
    SevenColumn.carry (columnSum digits K 4) m=n

private theorem actual_terminal_growing_source
    (t V j : Nat) (z : Nat → Nat) (hV : 5≤V) (hj : j<2)
    (hz : Canonical (orbit 196 t) z V)
    (hp : wordPrefix (columnSum z V) 5=[1,5,9,12,9+j]) :
    C2TerminalGrowingSource t V j z := by
  have ht := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
    t V z (by omega) hz
  have hhead := congrArg (fun w : List Nat => w.getD 0 0) hp
  change columnSum z V 0=1 at hhead
  obtain ⟨digits,K,hd,hw,hcols,hg⟩ :=
    Actual196BSecondNongrowingRootOneLowFourStepMode.actual_head_one_growing_predecessor
      t V z ht (by omega) hz hhead
  let q := columnSum digits K
  have ha : Admissible K q := canonical_admissible _ _ _ hd
  change nextWidth q K=V at hw
  change DecimalDigits.carry q K=1 at hg
  change ∀ i, i<V → nextColumns q K i=columnSum z V i at hcols
  have hKV : K+1=V := by
    simpa only [nextWidth,hg,Nat.one_ne_zero,if_false] using hw
  have hK : 4≤K := by omega
  have hip : wordPrefix (nextColumns q K) 5=[1,5,9,12,9+j] := by
    have hm : wordPrefix (nextColumns q K) 5=wordPrefix (columnSum z V) 5 := by
      change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
        nextColumns q K 3,nextColumns q K 4]=
        [columnSum z V 0,columnSum z V 1,columnSum z V 2,
          columnSum z V 3,columnSum z V 4]
      rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
        hcols 3 (by omega),hcols 4 (by omega)]
    exact hm.trans hp
  obtain ⟨a,b,c,n,m,ha2,hb2,hc2,hn2,hm2,hK5,hs,hl1,hl2,hl3,hl4,hl5,
      hr1,hr2,hr3,hr4,hr5,htail⟩ := growing_five_shape q K j ha hK hj hg hip
  have hbits := Actual196C2NongrowingFiveColumnObstruction.actual_c2_source_bits
    (t-1) K a b c j n digits hK5 ha2 hb2 hc2 hj hn2 hd hs
  exact ⟨digits,K,a,b,c,n,m,hd,ha2,hb2,hc2,hn2,hm2,hK5,hKV,hw,hcols,hg,
    hs,hbits.1,hbits.2,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail⟩

/-- Original NG C2 history with its SAME three NG rows and its SAME genuine
growing predecessor. No original time, width or entrance premise is added. -/
def OriginalC2SourceRestrictedHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalGrowingSource (t-11) V j z

theorem refine_original_c2_source_restricted
    (t L s J V : Nat) (p e f a h r q u v : Nat → Nat)
    (history : OriginalLowC2Attachment t L s J V p e f a h r q u v)
    (hpg : DecimalDigits.carry (columnSum p L) L=1)
    (hword : LowGrowthWord (nextColumns (columnSum p L) L) (L+1)) :
    OriginalC2SourceRestrictedHistory t V v := by
  obtain ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr⟩ :=
    refine_original_c2_nongrowing_fifths t L s J V p e f a h r q u v
      history hpg hword
  have ht11 : (t-10)-1=t-11 := by omega
  have hzc : Canonical (orbit 196 (t-11)) z V := by
    simpa only [ht11] using hz.1
  have hsource := actual_terminal_growing_source (t-11) V j z
    history.fourth_source_width hj hzc hzp
  exact ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,hsource⟩

/-- Every original incoming alternative remains. Only the supplied C2
attachment gains its proved fifth and source-bit restriction. -/
structure IncomingSeventeenC2SourceRestricted
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenLargeC2Refined t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2SourceRestrictedHistory (t-2) V v

theorem incoming_seventeen_c2_source_restricted
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenLargeC2Refined t W L K g d p) :
    IncomingSeventeenC2SourceRestricted t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  have hwordOld : IncomingSeventeenWordCoupled t W L K g d p := old.previous
  have hbase : IncomingSeventeenRestricted t W L K g d p :=
    hwordOld.previous.previous.previous.previous
  have hcurrent : IncomingPredecessor t W L g d p K :=
    hbase.previous.previous.previous.previous.previous.previous.previous.previous
  have hword : LowGrowthWord (nextColumns (columnSum p K) K) (K+1) := by
    rw [hg.width]
    exact hcurrent.complete_source_language
  exact refine_original_c2_source_restricted
    (t-2) K s J V p e f a h r q u v history hg.mode hword

/-- The original FirstHitSegment is the sole hypothesis. The original
g,d,p and every other retained incoming mode remain in the conclusion. -/
theorem first_hit_k1_c2_source_restricted
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2SourceRestricted t W L K g d p := by
  obtain ⟨p,K,h⟩ := first_hit_k1_seventeen_large_c2_refined t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_source_restricted t W L K g d p h⟩

#print axioms refine_original_c2_source_restricted
#print axioms incoming_seventeen_c2_source_restricted
#print axioms first_hit_k1_c2_source_restricted

end Actual196OneGrowthFirstHitSeventeenOriginalC2SourceRestriction
