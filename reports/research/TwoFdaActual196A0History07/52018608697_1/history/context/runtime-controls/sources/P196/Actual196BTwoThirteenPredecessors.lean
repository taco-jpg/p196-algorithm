import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent117P2641.Agent124FastPred

/-!
Two genuine predecessors of an actual [2,13] row.
The selected first predecessor is the same-width nongrowing [1,6] row.
Its selected predecessor has head10, overflows, and is one digit shorter.
Both canonical witnesses and both complete ordinary image links are kept.

Only t>=2 and target width>=3 are required. Predecessor width is derived
from the exact nextWidth equality and the carry bound, so no late-time
width theorem or W3 lookup is used. This avoids an additional earlier-age
gap when the lemma is applied to an already retained late B history.

Four elementary proof helpers are attributed verbatim copies from
NineFive61aabb, independently reviewed as411. That source is not imported.
Independent review, strict compilation, replay, and dependency audit
remain pending for this new module.
-/
namespace Actual196BTwoThirteenPredecessors
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev FullImageLink (q : Nat → Nat) (K : Nat)
    (r : Nat → Nat) (L : Nat) : Prop :=
  nextWidth q K=L ∧ ∀ i, i<L → nextColumns q K i=r i

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2=[q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem two_values (q : Nat → Nat) (a b : Nat)
    (hp : wordPrefix q 2=[a,b]) : q 0=a ∧ q 1=b := by
  have h := (prefix_two q).symm.trans hp
  simpa using h

private theorem small_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0≤8) : carry q K=0 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hz : (q 0+carry q (K-1))/10=0 := Nat.div_eq_of_lt (by omega)
  exact he.trans hz

private theorem large_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : 10≤q 0) : carry q K=1 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  omega

private theorem previous_pair
    (t L A B : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 3≤L) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[A,B]) :
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ 2≤K ∧
      wordPrefix (columnSum e K) 2 ∈ pred2 [A,B] ∧
      K+carry (columnSum e K) K=L ∧
      FullImageLink (columnSum e K) K (columnSum d L) L := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  have ha := canonical_admissible _ _ _ he
  have hb := carry_bounded (columnSum e K) K ha.2.2.1 K (Nat.le_refl K)
  have hsum : K+carry (columnSum e K) K=L := by
    by_cases hz : carry (columnSum e K) K=0
    · simpa only [nextWidth,hz,if_true,Nat.add_zero] using hwidth
    · have ho : carry (columnSum e K) K=1 := by omega
      simpa only [nextWidth,ho,Nat.one_ne_zero,if_false] using hwidth
  have hK : 2≤K := by omega
  obtain ⟨h0,h1⟩ := two_values (columnSum d L) A B hp
  have hactual := actual_longCompatible (columnSum e K) K 2 ha
    (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 2=[A,B] := by
    rw [prefix_two,hcols 0 (by omega),hcols 1 (by omega),h0,h1]
  rw [himage] at hactual
  have hmem := longCompatible_mem_pred2 hactual
  exact ⟨e,K,he,hK,hmem,hsum,hwidth,hcols⟩

private theorem checked_two_thirteen :
    (pred2 [2,13]).all (fun w => decide (w=[1,6]))=true := by
  decide +kernel

private theorem checked_one_six :
    (pred2 [1,6]).all
      (fun w => decide (w=[10,5] ∨ w=[10,14]))=true := by
  decide +kernel

private theorem one_six_previous
    (t M : Nat) (s : Nat → Nat)
    (ht : 0<t) (hM : 3≤M) (hs : Canonical (orbit 196 t) s M)
    (hp : wordPrefix (columnSum s M) 2=[1,6]) :
    ∃ (u : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (t-1)) u J ∧ 2≤J ∧ J+1=M ∧
      carry (columnSum u J) J=1 ∧ columnSum u J 0=10 ∧
      FullImageLink (columnSum u J) J (columnSum s M) M := by
  obtain ⟨u,J,hu,hJ,hmem,hwidth,hcols⟩ :=
    previous_pair t M 1 6 s ht hM hs hp
  have hua := canonical_admissible _ _ _ hu
  have hchoices := of_decide_eq_true
    ((List.all_eq_true.mp checked_one_six) _ hmem)
  have hu0 : columnSum u J 0=10 := by
    rcases hchoices with h5 | h14
    · exact (two_values (columnSum u J) 10 5 h5).1
    · exact (two_values (columnSum u J) 10 14 h14).1
  have huc := large_head_carry (columnSum u J) J hua (by omega)
  have hJM : J+1=M := by simpa only [huc] using hwidth
  exact ⟨u,J,hu,hJ,hJM,huc,hu0,hcols⟩

/-- The same actual [2,13] row has two coupled genuine predecessors. -/
theorem actual_two_thirteen_previous
    (t L : Nat) (d : Nat → Nat)
    (ht : 2≤t) (hL : 3≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[2,13]) :
    ∃ (s u : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (t-1)) s L ∧
      Canonical (orbit 196 (t-2)) u J ∧
      2≤J ∧ J+1=L ∧
      carry (columnSum s L) L=0 ∧
      wordPrefix (columnSum s L) 2=[1,6] ∧
      carry (columnSum u J) J=1 ∧ columnSum u J 0=10 ∧
      FullImageLink (columnSum s L) L (columnSum d L) L ∧
      FullImageLink (columnSum u J) J (columnSum s L) L := by
  obtain ⟨s,K,hs,_hK,hmem,hwidth,hsd⟩ :=
    previous_pair t L 2 13 d (by omega) hL hd hp
  have hsp := of_decide_eq_true
    ((List.all_eq_true.mp checked_two_thirteen) _ hmem)
  have hsa := canonical_admissible _ _ _ hs
  have hs0 := (two_values (columnSum s K) 1 6 hsp).1
  have hsc := small_head_carry (columnSum s K) K hsa (by omega)
  have hKL : K=L := by simpa only [hsc,Nat.add_zero] using hwidth
  subst K
  obtain ⟨u,J,hu,hJ,hJL,huc,hu0,hus⟩ :=
    one_six_previous (t-1) L s (by omega) hL hs hsp
  have hu' : Canonical (orbit 196 (t-2)) u J := by
    simpa only [show t-1-1=t-2 by omega] using hu
  exact ⟨s,u,J,hs,hu',hJ,hJL,hsc,hsp,huc,hu0,hsd,hus⟩

#print axioms actual_two_thirteen_previous
end Actual196BTwoThirteenPredecessors
