import P196.Actual196TagTwoLastPairPredecessors
import P196.Direct196Overflow.ForwardPrefix

/-!
The actual [5,12] predecessor must grow from [14,7] or [14,16].
The ordinary nongrowing [2,16] alternative conflicts with the same row's
late three-column prefix and reflected carry. This restriction also
retains the two genuine older rows before [11,5]; it is not a complete
exclusion of the no-overflow first-hit branch.
-/
namespace Actual196NongrowthFiveTwelveHistory

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open Actual196AZeroTagTwoFourteenClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2=[q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3=[q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem missing_two_sixteen_small :
    ∀ c : Fin 19, c.val<12 →
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [2,16,c.val]) = none := by
  decide +kernel

private theorem guarded_third_large (q : Nat → Nat)
    (h0 : q 0=2) (h1 : q 1=16) (h2 : q 2≤18)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    12≤q 2 := by
  by_contra hlt
  have hsmall : q 2<12 := by omega
  have hmissing := missing_two_sixteen_small ⟨q 2,by omega⟩ hsmall
  unfold Agent124.Forward.Mem at hmem
  rw [prefix_three,h0,h1,hmissing] at hmem
  exact Bool.false_ne_true hmem

/-- The zero reflected carry forced by the emitted twelve contradicts
the same row's third coefficient at least twelve. -/
theorem two_sixteen_zero_next_twelve_impossible
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3≤K) (hc : carry q K=0)
    (h0 : q 0=2) (h1 : q 1=16) (h2 : 12≤q 2)
    (hn : nextColumns q K 1=12) : False := by
  have hl1 : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [h0]
  have hl2 : carry q 2=1 := by
    change (q 1+carry q 1)/10=1
    rw [h1,hl1]
  have hb := carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hd1 := (folded_carry_transition q K 1 (by omega) ha.2.2.2.1).2
  rw [h1,show K-1-1=K-2 by omega] at hd1
  have hr1 : carry q (K-1)=1 := by
    rcases (show carry q (K-2)=0 ∨ carry q (K-2)=1 by omega) with h | h
    · rw [h] at hd1
      exact hd1
    · rw [h] at hd1
      exact hd1
  have he := next_column_no_overflow q K 1 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he
  rw [hn,h1,hl1,hl2,hr1,show K-1-1=K-2 by omega] at he
  have hr2 : carry q (K-2)=0 := by omega
  have hd2 := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [hr2,show K-1-2=K-3 by omega] at hd2
  omega

/-- The same genuine older canonical witness is retained, with its exact
growth, width, prefix, and every ordinary forward column. -/
theorem actual_five_twelve_growth_before
    (t K : Nat) (d : Nat → Nat)
    (ht : 101≤t) (hcan : Canonical (orbit 196 t) d K)
    (h0 : columnSum d K 0=5) (h1 : columnSum d K 1=12) :
    ∃ (r : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t-1)) r R ∧ 28≤R ∧ R+1=K ∧
      carry (columnSum r R) R=1 ∧
      (wordPrefix (columnSum r R) 2=[14,7] ∨
        wordPrefix (columnSum r R) 2=[14,16]) ∧
      (∀ i, i<K → nextColumns (columnSum r R) R i=columnSum d K i) := by
  have hK := Actual196SmallPairPredecessors.canonical_late_width t K d (by omega) hcan
  obtain ⟨r,R,hr,hR,hchoice,hwidth,hcols⟩ :=
    Actual196TagTwoLastPairPredecessors.actual_pair_before 1 t K d
      (by decide) (by omega) hcan (by
        simpa only [Actual196TagTwoLastPairPredecessors.targetHead,
          Actual196TagTwoLastPairPredecessors.targetSecond] using And.intro h0 h1)
  simp only [Actual196TagTwoLastPairPredecessors.choices,
    List.mem_cons,List.mem_singleton] at hchoice
  rcases hchoice with h216 | h147 | h1416
  · have hc : carry (columnSum r R) R=0 := congrArg Spec.grow h216
    have hp : [columnSum r R 0,columnSum r R 1]=[2,16] :=
      congrArg Spec.prefix h216
    obtain ⟨hr0,hr1⟩ : columnSum r R 0=2 ∧ columnSum r R 1=16 := by
      simpa using hp
    have hra := canonical_admissible _ _ _ hr
    obtain ⟨_hR3,hmem⟩ := ForwardPrefix.late_prefix_mem (t-1) R r hr (by omega)
    have hr2 := guarded_third_large (columnSum r R) hr0 hr1
      (hra.2.2.1 2 (by omega)) hmem
    have hnext : nextColumns (columnSum r R) R 1=12 :=
      (hcols 1 (by omega)).trans h1
    exact False.elim (two_sixteen_zero_next_twelve_impossible
      (columnSum r R) R hra (by omega) hc hr0 hr1 hr2 hnext)
  · have hc : carry (columnSum r R) R=1 := congrArg Spec.grow h147
    have hp : [columnSum r R 0,columnSum r R 1]=[14,7] :=
      congrArg Spec.prefix h147
    have hwidth' : R+1=K := by simpa only [hc] using hwidth
    exact ⟨r,R,hr,hR,hwidth',hc,Or.inl ((prefix_two _).trans hp),hcols⟩
  · have hc : carry (columnSum r R) R=1 := congrArg Spec.grow h1416
    have hp : [columnSum r R 0,columnSum r R 1]=[14,16] :=
      congrArg Spec.prefix h1416
    have hwidth' : R+1=K := by simpa only [hc] using hwidth
    exact ⟨r,R,hr,hR,hwidth',hc,Or.inr ((prefix_two _).trans hp),hcols⟩

/-- A genuine [11,5] row has the same nongrowing [5,12] predecessor,
whose own genuine predecessor is one of the two growth alternatives.
No new row is chosen after either column relation has been obtained. -/
theorem actual_eleven_five_two_before
    (t K : Nat) (d : Nat → Nat)
    (ht : 102≤t) (hcan : Canonical (orbit 196 t) d K)
    (h0 : columnSum d K 0=11) (h1 : columnSum d K 1=5) :
    ∃ r s : Nat → Nat, ∃ R S : Nat,
      Canonical (orbit 196 (t-1)) r R ∧
      Canonical (orbit 196 (t-2)) s S ∧
      28≤R ∧ 28≤S ∧ R=K ∧ S+1=R ∧
      carry (columnSum r R) R=0 ∧
      carry (columnSum s S) S=1 ∧
      wordPrefix (columnSum r R) 2=[5,12] ∧
      (wordPrefix (columnSum s S) 2=[14,7] ∨
        wordPrefix (columnSum s S) 2=[14,16]) ∧
      (∀ i, i<K → nextColumns (columnSum r R) R i=columnSum d K i) ∧
      (∀ i, i<R → nextColumns (columnSum s S) S i=columnSum r R i) := by
  obtain ⟨r,R,hr,hR,hchoice,hwidth,hcols⟩ :=
    Actual196TagTwoLastPairPredecessors.actual_pair_before 0 t K d
      (by decide) (by omega) hcan (by
        simpa only [Actual196TagTwoLastPairPredecessors.targetHead,
          Actual196TagTwoLastPairPredecessors.targetSecond] using And.intro h0 h1)
  simp only [Actual196TagTwoLastPairPredecessors.choices,List.mem_singleton] at hchoice
  have hc : carry (columnSum r R) R=0 := congrArg Spec.grow hchoice
  have hp : [columnSum r R 0,columnSum r R 1]=[5,12] :=
    congrArg Spec.prefix hchoice
  obtain ⟨hr0,hr1⟩ : columnSum r R 0=5 ∧ columnSum r R 1=12 := by
    simpa using hp
  have hRK : R=K := by simpa only [hc,Nat.add_zero] using hwidth
  obtain ⟨s,S,hs,hS,hSR,hsc,hsp,hscolls⟩ :=
    actual_five_twelve_growth_before (t-1) R r (by omega) hr hr0 hr1
  have hs' : Canonical (orbit 196 (t-2)) s S := by
    simpa only [show t-1-1=t-2 by omega] using hs
  exact ⟨r,s,R,S,hr,hs',hR,hS,hRK,hSR,hc,hsc,(prefix_two _).trans hp,
    hsp,hcols,hscolls⟩

#print axioms two_sixteen_zero_next_twelve_impossible
#print axioms actual_five_twelve_growth_before
#print axioms actual_eleven_five_two_before

end Actual196NongrowthFiveTwelveHistory
