import P196.Actual196SmallPairPredecessors
import P196.Direct196Overflow.ForwardPrefix
import P196.Agent117P2641.Agent124FastPred

/-!
A necessary genuine-predecessor restriction for the nongrowing [5,5]
row whose next second coefficient is11. The growing [14,9] branch
conflicts with the same row's actual late three-column prefix.
The [2,12] and [14,0,18] alternatives remain explicit.
Strict compilation, replay, and dependency audit remain pending.
-/
namespace Actual196NongrowthFiveFiveHistory
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem prefix_two (q : Nat → Nat) :
    wordPrefix q 2=[q 0,q 1] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem two_values (q : Nat → Nat) (a b : Nat)
    (hp : wordPrefix q 2=[a,b]) : q 0=a ∧ q 1=b := by
  have h := (prefix_two q).symm.trans hp
  simpa using h

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3=[q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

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

private theorem previous_pair (t L A B : Nat) (d : Nat → Nat)
    (ht : 100≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[A,B]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      28≤K ∧
      wordPrefix (columnSum e K) 2 ∈ pred2 [A,B] ∧
      K+carry (columnSum e K) K=L ∧
      ∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hcan
  have hL := Actual196SmallPairPredecessors.canonical_late_width
    t L d (by omega) hcan
  have hK := Actual196SmallPairPredecessors.canonical_late_width
    (t-1) K e (by omega) he
  have ha := canonical_admissible _ _ _ he
  obtain ⟨h0,h1⟩ := two_values (columnSum d L) A B hp
  have hactual := actual_longCompatible (columnSum e K) K 2 ha
    (by decide) (by omega)
  have himage : wordPrefix (nextColumns (columnSum e K) K) 2=[A,B] := by
    rw [prefix_two,hcols 0 (by omega),hcols 1 (by omega),h0,h1]
  rw [himage] at hactual
  have hmem := longCompatible_mem_pred2 hactual
  have hb := carry_bounded (columnSum e K) K ha.2.2.1 K (Nat.le_refl K)
  have hsum : K+carry (columnSum e K) K=L := by
    by_cases hz : carry (columnSum e K) K=0
    · simpa only [nextWidth,hz,if_true,Nat.add_zero] using hwidth
    · have ho : carry (columnSum e K) K=1 := by omega
      simpa only [nextWidth,ho,Nat.one_ne_zero,if_false] using hwidth
  exact ⟨e,K,he,hK,hmem,hsum,hcols⟩

private theorem checked_five_five :
    (pred2 [5,5]).all
      (fun w => decide (w=[2,12] ∨ w=[14,0] ∨ w=[14,9]))=true := by
  decide +kernel

private theorem missing_fourteen_nine_outside :
    ∀ c : Fin 19, (c.val<9 ∨ 17<c.val) →
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [14,9,c.val])=none := by
  decide +kernel

private theorem missing_fourteen_zero :
    ∀ c : Fin 19, c.val≠18 →
      Agent124.CodeCert.lookupC Agent124.FwdW3.fset
        (SevenColumn.Certificate.wordCode [14,0,c.val])=none := by
  decide +kernel

private theorem guarded_fourteen_nine (q : Nat → Nat)
    (h0 : q 0=14) (h1 : q 1=9) (h2 : q 2≤18)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    9≤q 2 ∧ q 2≤17 := by
  by_contra h
  have hout : q 2<9 ∨ 17<q 2 := by omega
  have hmissing := missing_fourteen_nine_outside ⟨q 2,by omega⟩ hout
  unfold Agent124.Forward.Mem at hmem
  rw [prefix_three,h0,h1,hmissing] at hmem
  exact Bool.false_ne_true hmem

private theorem guarded_fourteen_zero (q : Nat → Nat)
    (h0 : q 0=14) (h1 : q 1=0) (h2 : q 2≤18)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    q 2=18 := by
  by_contra h
  have hmissing := missing_fourteen_zero ⟨q 2,by omega⟩ h
  unfold Agent124.Forward.Mem at hmem
  rw [prefix_three,h0,h1,hmissing] at hmem
  exact Bool.false_ne_true hmem

/-- The growth image of this same row has third coefficient at most8. -/
theorem fourteen_nine_next_five_third_le_eight
    (r : Nat → Nat) (R : Nat)
    (ha : Admissible R r) (hR : 3≤R) (hc : carry r R=1)
    (h0 : r 0=14) (h1 : r 1=9) (h2 : 9≤r 2 ∧ r 2≤17)
    (hn : nextColumns r R 1=5) : nextColumns r R 2≤8 := by
  have hl1 : carry r 1=1 := by
    change (r 0+0)/10=1
    rw [h0]
  have hl2 : carry r 2=1 := by
    change (r 1+carry r 1)/10=1
    rw [h1,hl1]
  have he1 := next_column_overflow_interior r R 1 (by decide)
    (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd,Nat.sub_self,Nat.sub_zero] at he1
  rw [show R-1+1=R by omega,hn,h0,h1,hl1,hl2,hc] at he1
  have hr1 : carry r (R-1)=1 := by omega
  have hl3 : carry r 3=1 := by
    change (r 2+carry r 2)/10=1
    rw [hl2]
    omega
  have hb := carry_bounded r R ha.2.2.1 (R-2) (by omega)
  have he2 := next_column_overflow_interior r R 2 (by decide)
    (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he2
  rw [show R-2+1=R-1 by omega,h1,hl2,hl3,hr1] at he2
  omega

/-- The emitted eleven forces the same row's third coefficient at least9. -/
theorem five_five_next_eleven_third_ge_nine
    (u : Nat → Nat) (K : Nat)
    (ha : Admissible K u) (hK : 3≤K) (hc : carry u K=0)
    (h0 : u 0=5) (h1 : u 1=5)
    (hn : nextColumns u K 1=11) : 9≤u 2 := by
  have hl1 : carry u 1=0 := by
    change (u 0+0)/10=0
    rw [h0]
  have hl2 : carry u 2=0 := by
    change (u 1+carry u 1)/10=0
    rw [h1,hl1]
  have hb1 := carry_bounded u K ha.2.2.1 (K-1) (by omega)
  have hb2 := carry_bounded u K ha.2.2.1 (K-2) (by omega)
  have he := next_column_no_overflow u K 1 (by omega) ha.2.2.2.1 hc
  simp only [Nat.reduceAdd] at he
  rw [hn,h1,hl1,hl2,show K-1-1=K-2 by omega] at he
  have hr2 : carry u (K-2)=1 := by omega
  have hb3 := carry_bounded u K ha.2.2.1 (K-3) (by omega)
  have hd := (folded_carry_transition u K 2 (by omega) ha.2.2.2.1).2
  rw [hr2,show K-1-2=K-3 by omega] at hd
  omega

theorem fourteen_nine_five_five_impossible
    (r u : Nat → Nat) (R K : Nat)
    (hr : Admissible R r) (hu : Admissible K u)
    (hR : 3≤R) (hK : 3≤K)
    (hrc : carry r R=1) (huc : carry u K=0)
    (hr0 : r 0=14) (hr1 : r 1=9) (hr2 : 9≤r 2 ∧ r 2≤17)
    (hu0 : u 0=5) (hu1 : u 1=5)
    (hru : ∀ i, i<K → nextColumns r R i=u i)
    (hn : nextColumns u K 1=11) : False := by
  have hupper := fourteen_nine_next_five_third_le_eight
    r R hr hR hrc hr0 hr1 hr2 ((hru 1 (by omega)).trans hu1)
  rw [hru 2 (by omega)] at hupper
  have hlower := five_five_next_eleven_third_ge_nine
    u K hu hK huc hu0 hu1 hn
  omega

/-- The same genuine older canonical row is retained. The growing
alternative has the exact third coefficient18, not an unbound tail. -/
theorem actual_five_five_previous
    (t L : Nat) (d : Nat → Nat)
    (ht : 101≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[5,5])
    (hc : carry (columnSum d L) L=0)
    (hn : nextColumns (columnSum d L) L 1=11) :
    ∃ (r : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t-1)) r R ∧ 28≤R ∧
      (∀ i, i<L → nextColumns (columnSum r R) R i=columnSum d L i) ∧
      ((R=L ∧ carry (columnSum r R) R=0 ∧
        wordPrefix (columnSum r R) 2=[2,12]) ∨
       (R+1=L ∧ carry (columnSum r R) R=1 ∧
        wordPrefix (columnSum r R) 3=[14,0,18])) := by
  have hL := Actual196SmallPairPredecessors.canonical_late_width t L d (by omega) hcan
  have hda := canonical_admissible _ _ _ hcan
  obtain ⟨hd0,hd1⟩ := two_values (columnSum d L) 5 5 hp
  obtain ⟨r,R,hr,hR,hmem,hwidth,hcols⟩ :=
    previous_pair t L 5 5 d (by omega) hcan hp
  have hchoices := of_decide_eq_true
    ((List.all_eq_true.mp checked_five_five) _ hmem)
  have hra := canonical_admissible _ _ _ hr
  rcases hchoices with h212 | h140 | h149
  · obtain ⟨hr0,_hr1⟩ := two_values (columnSum r R) 2 12 h212
    have hrc := small_head_carry (columnSum r R) R hra (by omega)
    have hRL : R=L := by simpa only [hrc,Nat.add_zero] using hwidth
    exact ⟨r,R,hr,hR,hcols,Or.inl ⟨hRL,hrc,h212⟩⟩
  · obtain ⟨hr0,hr1⟩ := two_values (columnSum r R) 14 0 h140
    have hrc := large_head_carry (columnSum r R) R hra (by omega)
    have hRL : R+1=L := by simpa only [hrc] using hwidth
    obtain ⟨_h3,hmem3⟩ := ForwardPrefix.late_prefix_mem (t-1) R r hr (by omega)
    have hr2 := guarded_fourteen_zero (columnSum r R) hr0 hr1
      (hra.2.2.1 2 (by omega)) hmem3
    have hrp : wordPrefix (columnSum r R) 3=[14,0,18] := by
      rw [prefix_three,hr0,hr1,hr2]
    exact ⟨r,R,hr,hR,hcols,Or.inr ⟨hRL,hrc,hrp⟩⟩
  · obtain ⟨hr0,hr1⟩ := two_values (columnSum r R) 14 9 h149
    have hrc := large_head_carry (columnSum r R) R hra (by omega)
    obtain ⟨_h3,hmem3⟩ := ForwardPrefix.late_prefix_mem (t-1) R r hr (by omega)
    have hr2 := guarded_fourteen_nine (columnSum r R) hr0 hr1
      (hra.2.2.1 2 (by omega)) hmem3
    exact False.elim (fourteen_nine_five_five_impossible
      (columnSum r R) (columnSum d L) R L hra hda
      (by omega) (by omega) hrc hc hr0 hr1 hr2 hd0 hd1 hcols hn)

#print axioms fourteen_nine_five_five_impossible
#print axioms actual_five_five_previous
end Actual196NongrowthFiveFiveHistory
