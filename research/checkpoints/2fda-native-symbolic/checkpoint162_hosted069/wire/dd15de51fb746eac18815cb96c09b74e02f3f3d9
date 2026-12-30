import P196.Actual196OneGrowthFirstHitSeventeenOriginalC2SixthRestriction

/-!
The original C2 source bit b=0 has a genuine growing predecessor.
Its nongrowing option enters three new closed five-column rows; the other
rejected growing prefixes have no predecessor at the complete three-column
interface. The remaining SAME source is [9,14,9,16,4+j+9*u].
The new u is independent of every old source bit.

The final theorem assumes only the original FirstHitSegment. It retains
the entire old record and its original source witness, carries and maps.
This is a strict earlier-time and smaller-width step, not a complete
C2 or global196 exclusion. The b=1 choices remain unchanged.

The closed-row induction and reflection pattern are attributed to accepted
e4e82f3400e41a71c4394c928ff28157b0e87703; the literal original-record extension
is attributed to d819a7283f6342f42315a58499a1ae4946b3ba11. Both frameworks
receive zero new mathematical credit. Only the three new rows, the new
[9,14,0] obstruction and the exact b=0 incoming restriction are added.
All decisions and this source remain unexecuted until Root's native gate.
-/
namespace Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceNineReturnSlice
open Actual196FourteenSourceEighteenZeroReturn
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196OneGrowthFirstHitPreimage
open Actual196OneGrowthFirstHitSeventeenOriginalC2GrowingExclusion
open Actual196OneGrowthFirstHitSeventeenOriginalC2SourceRestriction
open Actual196OneGrowthFirstHitSeventeenOriginalC2SixthRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def badBZeroRows : List (List Nat) :=
  [[5,2,2,13,15],[2,11,0,16,17],[1,5,10,7,18]]

private def badBZeroRowCheck (p : List Nat) : Bool :=
  decide (p.length=5 ∧ p.getD 0 0≠p.getD 4 0) &&
    (prefixPredecessors p).all (fun s => decide (s∈badBZeroRows))

private theorem bad_bzero_row00 :
    badBZeroRowCheck [5,2,2,13,15]=true := by
  decide +kernel

private theorem bad_bzero_row01 :
    badBZeroRowCheck [2,11,0,16,17]=true := by
  decide +kernel

private theorem bad_bzero_row02 :
    badBZeroRowCheck [1,5,10,7,18]=true := by
  decide +kernel

private theorem bad_bzero_rows_checked :
    badBZeroRows.all badBZeroRowCheck=true := by
  simp only [badBZeroRows,List.all_cons,List.all_nil,
    bad_bzero_row00,bad_bzero_row01,bad_bzero_row02,Bool.and_true]

private theorem different_outer_fifth_width_six
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 5≤L)
    (hne : q 0≠q 4) : 6≤L := by
  have hn : L≠5 := by
    intro h5
    subst L
    have h := ha.2.2.2.1 0 (by decide)
    change q 0=q 4 at h
    exact hne h
  omega

private theorem actual_bad_bzero_impossible (t : Nat) :
    ∀ (L : Nat) (digits : Nat → Nat), 5≤L →
      Canonical (orbit 196 t) digits L →
      wordPrefix (columnSum digits L) 5∈badBZeroRows → False := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
      intro L digits hL hd hmem
      have hchecked := (List.all_eq_true.mp bad_bzero_rows_checked)
        (wordPrefix (columnSum digits L) 5) hmem
      have hparts := Bool.and_eq_true_iff.mp hchecked
      have hshape := of_decide_eq_true hparts.1
      change 5=5 ∧ columnSum digits L 0≠columnSum digits L 4 at hshape
      have ha : Admissible L (columnSum digits L) := canonical_admissible _ _ _ hd
      have hL6 := different_outer_fifth_width_six _ L ha hL hshape.2
      have ht := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
        t L digits (by omega) hd
      obtain ⟨earlier,K,he,hw,hcols⟩ :=
        ZeroGapASecondActual.previous_columns t L digits ht hd
      let q := columnSum earlier K
      have hq : Admissible K q := canonical_admissible _ _ _ he
      change nextWidth q K=L at hw
      change ∀ i, i<L → nextColumns q K i=columnSum digits L i at hcols
      have hmax : nextWidth q K≤K+1 := by
        unfold nextWidth
        split <;> omega
      have hK5 : 5≤K := by omega
      have hforward : wordPrefix (nextColumns q K) 5=
          wordPrefix (columnSum digits L) 5 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4]=
          [columnSum digits L 0,columnSum digits L 1,columnSum digits L 2,
            columnSum digits L 3,columnSum digits L 4]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega)]
      have hactual := SevenColumnProjection.actual_mem_prefixPredecessors
        q K 5 hq (by decide) hK5
      rw [hforward] at hactual
      have hchoice := (List.all_eq_true.mp hparts.2) (wordPrefix q 5) hactual
      exact ih (t-1) (by omega) K earlier hK5 he (of_decide_eq_true hchoice)

private theorem nine_fourteen_zero_no_predecessor :
    prefixPredecessors [9,14,0]=[] := by
  decide +kernel

private theorem actual_nine_fourteen_zero_impossible
    (t L : Nat) (digits : Nat → Nat) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 3=[9,14,0]) : False := by
  have ht := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
    t L digits hL hd
  obtain ⟨earlier,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L digits ht hd
  let q := columnSum earlier K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK3 : 3≤K := by omega
  have hforward := (Actual196FourteenSourceEighteenZeroReturn.image_three q K L digits (by omega) hcols).trans hp
  have hactual := SevenColumnProjection.actual_mem_prefixPredecessors
    q K 3 hq (by decide) hK3
  rw [hforward,nine_fourteen_zero_no_predecessor] at hactual
  exact List.not_mem_nil hactual

private theorem bzero_predecessor_shapes (j : Nat) (hj : j<2) :
    (prefixPredecessors [10,4,5,7,11+j]).all (fun p =>
      decide (p=[5,2,2,13,15] ∨ p.take 3=[9,14,0] ∨
        p=[9,14,9,16,4+j] ∨ p=[9,14,9,16,13+j]))=true := by
  have hjcases : j=0 ∨ j=1 := by omega
  rcases hjcases with rfl | rfl <;> decide +kernel

private theorem head_nine_no_nongrowing_ten
    (tail sourceTail : List Nat)
    (h : NoOverflow (10::tail) (9::sourceTail) 0 0) : False := by
  cases h with
  | cons _ha hz hy hv _tail =>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
      omega

/-- Genuine earlier source with the original j and a distinct new bit u.
The full actual map, mode, width decrease and overflow equations are retained. -/
def BZeroGrowingEarlier (t L j : Nat) (digits : Nat → Nat) : Prop :=
  ∃ earlier K u, Canonical (orbit 196 (t-1)) earlier K ∧
    5≤K ∧ K+1=L ∧ t-1<t ∧ K<L ∧ u<2 ∧
    nextWidth (columnSum earlier K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum earlier K) K i=columnSum digits L i) ∧
    DecimalDigits.carry (columnSum earlier K) K=1 ∧
    wordPrefix (columnSum earlier K) 5=[9,14,9,16,4+j+9*u] ∧
    OverflowTail [4,5,7,11+j] (segment (columnSum earlier K) 1 4) 9 0 1

theorem actual_c2_bzero_growing_earlier
    (t L j : Nat) (digits : Nat → Nat) (hL : 5≤L) (hj : j<2)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5=[10,4,5,7,11+j]) :
    BZeroGrowingEarlier t L j digits := by
  have h0 := congrArg (fun p : List Nat => p.getD 0 0) hp
  have h4 := congrArg (fun p : List Nat => p.getD 4 0) hp
  change columnSum digits L 0=10 at h0
  change columnSum digits L 4=11+j at h4
  have ha : Admissible L (columnSum digits L) := canonical_admissible _ _ _ hd
  have hL6 := different_outer_fifth_width_six _ L ha hL (by omega)
  have ht := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
    t L digits (by omega) hd
  obtain ⟨earlier,K,he,hw,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L digits ht hd
  let q := columnSum earlier K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change ∀ i, i<L → nextColumns q K i=columnSum digits L i at hcols
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK5 : 5≤K := by omega
  have hforward : wordPrefix (nextColumns q K) 5=[10,4,5,7,11+j] := by
    calc
      wordPrefix (nextColumns q K) 5=wordPrefix (columnSum digits L) 5 := by
        change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
          nextColumns q K 3,nextColumns q K 4]=
          [columnSum digits L 0,columnSum digits L 1,columnSum digits L 2,
            columnSum digits L 3,columnSum digits L 4]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega),
          hcols 3 (by omega),hcols 4 (by omega)]
      _=[10,4,5,7,11+j] := hp
  have hactual := SevenColumnProjection.actual_mem_prefixPredecessors
    q K 5 hq (by decide) hK5
  rw [hforward] at hactual
  have hcases := of_decide_eq_true
    ((List.all_eq_true.mp (bzero_predecessor_shapes j hj)) (wordPrefix q 5) hactual)
  have hsurvivor : ∃ u, u<2 ∧ wordPrefix q 5=[9,14,9,16,4+j+9*u] := by
    rcases hcases with hbad | hbad | hgood | hgood
    · exact False.elim (actual_bad_bzero_impossible (t-1) K earlier hK5 he
        (by change wordPrefix q 5∈badBZeroRows; rw [hbad]; decide))
    · have hthree : wordPrefix q 3=[9,14,0] := by
        change wordPrefix q 3=[9,14,0] at hbad
        exact hbad
      exact False.elim
        (actual_nine_fourteen_zero_impossible (t-1) K earlier (by omega) he hthree)
    · refine ⟨0,by decide,?_⟩
      simpa only [Nat.mul_zero,Nat.add_zero] using hgood
    · refine ⟨1,by decide,?_⟩
      have hlast : 13+j=4+j+9 := by omega
      simpa only [Nat.mul_one,hlast] using hgood
  obtain ⟨u,hu,hsource⟩ := hsurvivor
  have hbit := DecimalDigits.carry_bounded q K hq.2.2.1 K (Nat.le_refl K)
  have hmodes : DecimalDigits.carry q K=0 ∨ DecimalDigits.carry q K=1 := by omega
  have hg : DecimalDigits.carry q K=1 := by
    rcases hmodes with hn | hg
    · have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix q K 5 [10,4,5,7,11+j] hq hK5 hn hforward
      rw [hsource] at hno
      exact False.elim
        (head_nine_no_nongrowing_ten [4,5,7,11+j] [14,9,16,4+j+9*u] hno)
    · exact hg
  have hKL : K+1=L := by simpa [nextWidth,hg] using hw
  have htail := actual_overflowTail q K 1 4 hq (by decide) (by omega) hg
  rw [Nat.sub_self,show K-1+1=K by omega,hg] at htail
  change OverflowTail (segment (nextColumns q K) 1 4)
    (segment q 1 4) (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun p : List Nat => p.headD 0) hsource
  change q 0=9 at hhead
  have hrest := congrArg List.tail hforward
  change segment (nextColumns q K) 1 4=[4,5,7,11+j] at hrest
  rw [hrest,hhead] at htail
  change OverflowTail [4,5,7,11+j] (segment q 1 4) 9 0 1 at htail
  exact ⟨earlier,K,u,he,hK5,hKL,by omega,by omega,hu,hw,hcols,hg,hsource,htail⟩

def C2TerminalBZeroSource (t V j : Nat) (z : Nat → Nat) : Prop :=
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
    (b=0 → BZeroGrowingEarlier (t-1) K j digits)

private theorem refine_terminal_bzero_source
    (t V j : Nat) (z : Nat → Nat) (hj : j<2)
    (old : C2TerminalSixthSource t V j z) :
    C2TerminalBZeroSource t V j z := by
  obtain ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot⟩ := old
  refine ⟨digits,K,a,b,c,n,m,hd,ha,hb,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,?_⟩
  intro hb0
  have hcn := hbc hb0
  have hshape : wordPrefix (columnSum digits K) 5=[10,4,5,7,11+j] := by
    simpa only [ha0,hb0,hcn.1,hcn.2,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
      show 2+j+9=11+j by omega] using hs
  exact actual_c2_bzero_growing_earlier (t-1) K j digits hK5 hj hd hshape

def OriginalC2BZeroRestrictedHistory (t V : Nat) (v : Nat → Nat) : Prop :=
  OriginalC2NongrowingHistory (t-8) V v ∧
  ∃ b y z j, j<2 ∧
    SameNongrowingFourStep (t-8) V v b V [10,5,9,2] [5,2,9,11] ∧
    SameNongrowingFourStep (t-9) V b y V [5,2,9,11] [2,11,9,5] ∧
    SameNongrowingFourStep (t-10) V y z V [2,11,9,5] [1,5,9,12] ∧
    wordPrefix (columnSum z V) 5=[1,5,9,12,9+j] ∧
    DecimalDigits.carry (columnSum z V) (V-4)=1 ∧
    DecimalDigits.carry (columnSum y V) (V-4)=0 ∧
    DecimalDigits.carry (columnSum b V) (V-4)=0 ∧
    C2TerminalBZeroSource (t-11) V j z

theorem refine_original_c2_bzero_restricted
    (t V : Nat) (v : Nat → Nat)
    (old : OriginalC2SixthRestrictedHistory t V v) :
    OriginalC2BZeroRestrictedHistory t V v := by
  obtain ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := old
  exact ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,
    refine_terminal_bzero_source (t-11) V j z hj hsource⟩

theorem original_c2_bzero_preserves_history
    (t V : Nat) (v : Nat → Nat)
    (history : OriginalC2BZeroRestrictedHistory t V v) :
    OriginalC2SixthRestrictedHistory t V v := by
  obtain ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,hsource⟩ := history
  obtain ⟨digits,K,a,bits,c,n,m,hd,ha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot,_hincoming⟩ :=
      hsource
  exact ⟨hng,b,y,z,j,hj,hb,hy,hz,hzp,hzr,hyr,hbr,
    digits,K,a,bits,c,n,m,hd,ha,hbits,hc,hn,hm,hK5,hKV,hw,hcols,hg,
    hs,ha0,hbc,hl1,hl2,hl3,hl4,hl5,hr1,hr2,hr3,hr4,hr5,htail,hK9,hnot⟩

structure IncomingSeventeenC2BZeroRestricted
    (t W L K : Nat) (g d p : Nat → Nat) : Prop where
  previous : IncomingSeventeenC2SixthRestricted t W L K g d p
  original_c2 : GrowingEarlier W K p g →
    ∀ s J V e f a h r q u v,
      OriginalLowC2Attachment (t-2) K s J V p e f a h r q u v →
      OriginalC2BZeroRestrictedHistory (t-2) V v

theorem incoming_seventeen_c2_bzero_restricted
    (t W L K : Nat) (g d p : Nat → Nat)
    (old : IncomingSeventeenC2SixthRestricted t W L K g d p) :
    IncomingSeventeenC2BZeroRestricted t W L K g d p := by
  refine ⟨old,?_⟩
  intro hg s J V e f a h r q u v history
  exact refine_original_c2_bzero_restricted (t-2) V v
    (old.original_c2 hg s J V e f a h r q u v history)

theorem first_hit_k1_c2_bzero_restricted
    (t W L : Nat) (g d : Nat → Nat)
    (hseg : FirstHitSegment t W L g d) :
    ∃ p K, IncomingSeventeenC2BZeroRestricted t W L K g d p := by
  obtain ⟨p,K,old⟩ := first_hit_k1_c2_sixth_restricted t W L g d hseg
  exact ⟨p,K,incoming_seventeen_c2_bzero_restricted t W L K g d p old⟩

#print axioms actual_c2_bzero_growing_earlier
#print axioms refine_original_c2_bzero_restricted
#print axioms original_c2_bzero_preserves_history
#print axioms incoming_seventeen_c2_bzero_restricted
#print axioms first_hit_k1_c2_bzero_restricted

end Actual196OneGrowthFirstHitSeventeenOriginalC2BZeroIncoming
