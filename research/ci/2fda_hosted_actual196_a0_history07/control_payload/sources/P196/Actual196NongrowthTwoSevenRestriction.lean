import P196.Actual196SmallPairPredecessors
import P196.Direct196Overflow.ForwardPrefix

/-!
A correlated restriction on the retained [2,7] row.
The genuine older [11,14] alternative is incompatible with its [4,15]
successor. The actual late-prefix authority applies only to the older
canonical row of the same 196 orbit. Other predecessor choices remain.
-/
namespace Actual196NongrowthTwoSevenRestriction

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

private theorem missing_eleven_fourteen :
    ∀ c : Fin 19, c.val≠9 →
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [11,14,c.val]) = none := by
  decide +kernel

private theorem guarded_third_nine (q : Nat → Nat)
    (h0 : q 0=11) (h1 : q 1=14) (h2 : q 2≤18)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    q 2=9 := by
  by_cases heq : q 2 = 9
  · exact heq
  · have hmissing := missing_eleven_fourteen ⟨q 2,by omega⟩ heq
    unfold Agent124.Forward.Mem at hmem
    rw [prefix_three,h0,h1,hmissing] at hmem
    exact False.elim (Bool.false_ne_true hmem)

private theorem small_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0≤8) : carry q K=0 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hz : (q 0+carry q (K-1))/10=0 := Nat.div_eq_of_lt (by omega)
  exact he.trans hz

private theorem two_seven_next_fifteen_third (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 3≤K) (hc : carry q K=0)
    (h0 : q 0=2) (h1 : q 1=7)
    (hn : nextColumns q K 1=15) : 9≤q 2 := by
  have hl : carry q 1=0 := by
    change (q 0+0)/10=0
    rw [h0]
  have he := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 hc
  rw [hn,h1,hl,show K-1-1=K-2 by omega] at he
  have hb := carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hm : (7+carry q (K-2))%10=7+carry q (K-2) :=
    Nat.mod_eq_of_lt (by omega)
  simp only [Nat.add_zero,Nat.reduceMod,hm] at he
  have hh : carry q (K-2)=1 := by omega
  have hd := (folded_carry_transition q K 2 (by omega) ha.2.2.2.1).2
  rw [show K-1-2=K-3 by omega] at hd
  have hb3 := carry_bounded q K ha.2.2.1 (K-3) (by omega)
  by_cases hle : 9 ≤ q 2
  · exact hle
  · have hz : (q 2+carry q (K-3))/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hh,hz] at hd
    omega

private theorem eleven_fourteen_nine_image_third
    (r : Nat → Nat) (R : Nat)
    (ha : Admissible R r) (hR : 3≤R) (hc : carry r R=1)
    (h0 : r 0=11) (h1 : r 1=14) (h2 : r 2=9)
    (hn : nextColumns r R 1=7) : nextColumns r R 2≤5 := by
  have hl1 : carry r 1=1 := by
    change (r 0+0)/10=1
    rw [h0]
  have hl2 : carry r 2=1 := by
    change (r 1+carry r 1)/10=1
    rw [h1,hl1]
  have hl3 : carry r 3=1 := by
    change (r 2+carry r 2)/10=1
    rw [h2,hl2]
  have he1 := next_column_overflow_interior r R 1
    (by decide) (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd,Nat.reduceSub] at he1
  rw [hn,h1,h0,hl1,hl2,show R-1+1=R by omega,hc] at he1
  have hh : carry r (R-1)=1 := by omega
  have he2 := next_column_overflow_interior r R 2
    (by decide) (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd,Nat.reduceSub] at he2
  rw [hl3,show R-2+1=R-1 by omega,hh,h2,h1,hl2] at he2
  have hb := carry_bounded r R ha.2.2.1 (R-2) (by omega)
  omega

/-- The contradiction uses the same middle coefficient q 2 in both links. -/
theorem eleven_fourteen_nine_chain_impossible
    (r q : Nat → Nat) (R K : Nat)
    (hr : Admissible R r) (hq : Admissible K q)
    (hR : 3≤R) (hK : 3≤K)
    (hcr : carry r R=1) (hcq : carry q K=0)
    (hr0 : r 0=11) (hr1 : r 1=14) (hr2 : r 2=9)
    (hq0 : q 0=2) (hq1 : q 1=7)
    (hcols : ∀ i, i<K → nextColumns r R i=q i)
    (hn : nextColumns q K 1=15) : False := by
  have hlo := two_seven_next_fifteen_third q K hq hK hcq hq0 hq1 hn
  have hnext : nextColumns r R 1=7 := (hcols 1 (by omega)).trans hq1
  have hhi := eleven_fourteen_nine_image_third r R hr hR hcr hr0 hr1 hr2 hnext
  rw [hcols 2 (by omega)] at hhi
  omega

/-- A supplied genuine [2,7] row whose ordinary successor has second
coefficient15 has only the [1,3] and [11,5] predecessor alternatives.
The canonical older witness, exact width, exit, and all columns remain. -/
theorem actual_two_seven_before_fifteen
    (t K : Nat) (q : Nat → Nat)
    (ht : 101≤t) (hcan : Canonical (orbit 196 t) q K)
    (h0 : columnSum q K 0=2) (h1 : columnSum q K 1=7)
    (hn : nextColumns (columnSum q K) K 1=15) :
    ∃ (r : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t-1)) r R ∧ 28≤R ∧
      ((R=K ∧ carry (columnSum r R) R=0 ∧
        wordPrefix (columnSum r R) 2=[1,3]) ∨
       (R+1=K ∧ carry (columnSum r R) R=1 ∧
        wordPrefix (columnSum r R) 2=[11,5])) ∧
      (∀ i, i<K → nextColumns (columnSum r R) R i=columnSum q K i) := by
  have hK := Actual196SmallPairPredecessors.canonical_late_width t K q (by omega) hcan
  have hq := canonical_admissible _ _ _ hcan
  have hcq := small_head_carry (columnSum q K) K hq (by omega)
  obtain ⟨r,R,hr,hR,hchoice,hwidth,hcols⟩ :=
    Actual196SmallPairPredecessors.actual_pair_before 10 t K q
      (by decide) (by omega) hcan (by
        simpa only [Actual196SmallPairPredecessors.targetHead,
          Actual196SmallPairPredecessors.targetSecond] using And.intro h0 h1)
  simp only [Actual196SmallPairPredecessors.choices,
    List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hchoice
  rcases hchoice with h13 | h115 | h1114
  · have hc : carry (columnSum r R) R=0 := congrArg Spec.grow h13
    have hp : [columnSum r R 0,columnSum r R 1]=[1,3] :=
      congrArg Spec.prefix h13
    have hRK : R=K := by simpa only [hc,Nat.add_zero] using hwidth
    refine ⟨r,R,hr,hR,Or.inl ⟨hRK,hc,?_⟩,hcols⟩
    exact (prefix_two _).trans hp
  · have hc : carry (columnSum r R) R=1 := congrArg Spec.grow h115
    have hp : [columnSum r R 0,columnSum r R 1]=[11,5] :=
      congrArg Spec.prefix h115
    have hRK : R+1=K := by simpa only [hc] using hwidth
    refine ⟨r,R,hr,hR,Or.inr ⟨hRK,hc,?_⟩,hcols⟩
    exact (prefix_two _).trans hp
  · have hc : carry (columnSum r R) R=1 := congrArg Spec.grow h1114
    have hp : [columnSum r R 0,columnSum r R 1]=[11,14] :=
      congrArg Spec.prefix h1114
    obtain ⟨hr0,hr1⟩ : columnSum r R 0=11 ∧ columnSum r R 1=14 := by
      simpa using hp
    have hra := canonical_admissible _ _ _ hr
    obtain ⟨_hR3,hmem⟩ := ForwardPrefix.late_prefix_mem (t-1) R r hr (by omega)
    have hr2 := guarded_third_nine (columnSum r R) hr0 hr1
      (hra.2.2.1 2 (by omega)) hmem
    exact False.elim (eleven_fourteen_nine_chain_impossible
      (columnSum r R) (columnSum q K) R K hra hq (by omega) (by omega)
      hc hcq hr0 hr1 hr2 h0 h1 hcols hn)

#print axioms eleven_fourteen_nine_chain_impossible
#print axioms actual_two_seven_before_fifteen

end Actual196NongrowthTwoSevenRestriction
