import P196.Actual196NongrowthFourDoubleGrowth
import P196.Actual196SmallPairPredecessors

/-!
Two further genuine predecessors of the retained [9,10] incoming row.
The same canonical witnesses and every ordinary column equality are kept.
This is a necessary restriction, not a complete nongrowth exclusion.
The earlier four-addition reduction and its five-row obstruction are reused.
-/
namespace Actual196NongrowthNineTenHistory

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred
open Direct196Nongrowth.GlobalFrontier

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

private theorem checked_nine_ten :
    (pred2 [9,10]).all
      (fun w => decide (w=[4,15] ∨ w=[18,1] ∨ w=[18,10])) = true := by
  decide +kernel

private theorem checked_four_fifteen :
    (pred2 [4,15]).all (fun w => decide (w=[2,7])) = true := by
  decide +kernel

private theorem checked_eighteen_one :
    (pred2 [18,1]).all (fun w => decide (w=[9,0])) = true := by
  decide +kernel

private theorem checked_eighteen_ten :
    (pred2 [18,10]).all (fun w => decide (w=[9,5])) = true := by
  decide +kernel

private theorem small_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0≤8) : carry q K=0 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hz : (q 0+carry q (K-1))/10=0 := Nat.div_eq_of_lt (by omega)
  exact he.trans hz

private theorem eighteen_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0=18) : carry q K=1 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hcases : carry q (K-1)=0 ∨ carry q (K-1)=1 := by omega
  rcases hcases with hzero | hone
  · simpa [hq,hzero] using he
  · simpa [hq,hone] using he

private theorem nine_large_output_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0=9)
    (hn : 11≤nextColumns q K 0) : carry q K=0 := by
  have hb := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  by_contra hne
  have hone : carry q K=1 := by omega
  have he := next_column_overflow_outer q K ha.1 hone
  rw [hq] at he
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

private theorem forced_nongrowing_before
    (t L A B C D : Nat) (d : Nat → Nat)
    (ht : 100≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[A,B])
    (hchecked : (pred2 [A,B]).all (fun w => decide (w=[C,D]))=true)
    (hhead : C≤8 ∨ C=9 ∧ 11≤A) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      carry (columnSum e L) L=0 ∧
      wordPrefix (columnSum e L) 2=[C,D] ∧
      ∀ i, i<L → nextColumns (columnSum e L) L i=columnSum d L i := by
  obtain ⟨e,K,he,hK,hmem,hwidth,hcols⟩ :=
    previous_pair t L A B d ht hcan hp
  have hchoice := of_decide_eq_true
    ((List.all_eq_true.mp hchecked) _ hmem)
  obtain ⟨he0,_he1⟩ := two_values (columnSum e K) C D hchoice
  have ha := canonical_admissible _ _ _ he
  have hc : carry (columnSum e K) K=0 := by
    rcases hhead with hsmall | ⟨hnine,hlarge⟩
    · apply small_head_carry (columnSum e K) K ha
      omega
    · have hL : 0<L := by omega
      have htarget := (two_values (columnSum d L) A B hp).1
      have hn : 11≤nextColumns (columnSum e K) K 0 := by
        rw [hcols 0 hL,htarget]
        exact hlarge
      exact nine_large_output_carry (columnSum e K) K ha (by omega) hn
  have hKL : K=L := by simpa only [hc,Nat.add_zero] using hwidth
  subst K
  exact ⟨e,he,hc,hchoice,hcols⟩

/-- The three alternatives retain the correlated adjacent rows, not separate
existential prefix choices. The older of the two rows always has exit zero. -/
def TwoOlderRows (L K : Nat) (j k : Nat → Nat) : Prop :=
  (K=L ∧ carry (columnSum j K) K=0 ∧
    wordPrefix (columnSum j K) 2=[4,15] ∧
    wordPrefix (columnSum k K) 2=[2,7]) ∨
  (K+1=L ∧ carry (columnSum j K) K=1 ∧
    ((wordPrefix (columnSum j K) 2=[18,1] ∧
      wordPrefix (columnSum k K) 2=[9,0]) ∨
     (wordPrefix (columnSum j K) 2=[18,10] ∧
      wordPrefix (columnSum k K) 2=[9,5])))

/-- Both rows are genuine consecutive predecessors of the supplied actual
row. Every column link is retained together with the exact width change. -/
theorem actual_nine_ten_two_before (t L : Nat) (d : Nat → Nat)
    (ht : 101≤t) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[9,10]) :
    ∃ (j k : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) j K ∧
      Canonical (orbit 196 (t-2)) k K ∧
      28≤K ∧ carry (columnSum k K) K=0 ∧ TwoOlderRows L K j k ∧
      (∀ i, i<L → nextColumns (columnSum j K) K i=columnSum d L i) ∧
      (∀ i, i<K → nextColumns (columnSum k K) K i=columnSum j K i) := by
  obtain ⟨j,K,hj,hK,hmem,hwidth,hjd⟩ :=
    previous_pair t L 9 10 d (by omega) hcan hp
  have hchoices := of_decide_eq_true
    ((List.all_eq_true.mp checked_nine_ten) _ hmem)
  have ha := canonical_admissible _ _ _ hj
  rcases hchoices with hfour | hone | hten
  · obtain ⟨hj0,_hj1⟩ := two_values (columnSum j K) 4 15 hfour
    have hjc := small_head_carry (columnSum j K) K ha (by omega)
    have hKL : K=L := by simpa only [hjc,Nat.add_zero] using hwidth
    subst K
    obtain ⟨k,hk,hkc,hkp,hkj⟩ :=
      forced_nongrowing_before (t-1) L 4 15 2 7 j
        (by omega) hj hfour checked_four_fifteen (Or.inl (by decide))
    rw [show (t-1)-1=t-2 by omega] at hk
    refine ⟨j,k,L,hj,hk,hK,hkc,?_,hjd,hkj⟩
    exact Or.inl ⟨rfl,hjc,hfour,hkp⟩
  · obtain ⟨hj0,_hj1⟩ := two_values (columnSum j K) 18 1 hone
    have hjc := eighteen_head_carry (columnSum j K) K ha hj0
    have hKL : K+1=L := by simpa only [hjc] using hwidth
    obtain ⟨k,hk,hkc,hkp,hkj⟩ :=
      forced_nongrowing_before (t-1) K 18 1 9 0 j
        (by omega) hj hone checked_eighteen_one (Or.inr ⟨rfl,by decide⟩)
    rw [show (t-1)-1=t-2 by omega] at hk
    refine ⟨j,k,K,hj,hk,hK,hkc,?_,hjd,hkj⟩
    exact Or.inr ⟨hKL,hjc,Or.inl ⟨hone,hkp⟩⟩
  · obtain ⟨hj0,_hj1⟩ := two_values (columnSum j K) 18 10 hten
    have hjc := eighteen_head_carry (columnSum j K) K ha hj0
    have hKL : K+1=L := by simpa only [hjc] using hwidth
    obtain ⟨k,hk,hkc,hkp,hkj⟩ :=
      forced_nongrowing_before (t-1) K 18 10 9 5 j
        (by omega) hj hten checked_eighteen_ten (Or.inr ⟨rfl,by decide⟩)
    rw [show (t-1)-1=t-2 by omega] at hk
    refine ⟨j,k,K,hj,hk,hK,hkc,?_,hjd,hkj⟩
    exact Or.inr ⟨hKL,hjc,Or.inr ⟨hten,hkp⟩⟩

/-- A conditional continuation of the existing four-addition actual branch.
The incoming row g is unchanged. Its next three older witnesses remain
canonical at the original absolute times; no arbitrary seed is introduced. -/
theorem four_run_zero_second_three_generations
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 106≤t) (hrun : NongrowthRun t L 4 d e)
    (hlow : ∀ i, i<L → columnSum d L i≤9)
    (hg : Canonical (orbit 196 (t-4)) g W)
    (hov : carry (columnSum g W) W=1)
    (hsecond : columnSum g W 1=0) :
    ∃ (h j k : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-5)) h (W-1) ∧
      carry (columnSum h (W-1)) (W-1)=1 ∧
      wordPrefix (columnSum h (W-1)) 2=[9,10] ∧
      Canonical (orbit 196 (t-6)) j K ∧
      Canonical (orbit 196 (t-7)) k K ∧
      28≤K ∧ carry (columnSum k K) K=0 ∧
      TwoOlderRows (W-1) K j k ∧
      (∀ i, i<W →
        nextColumns (columnSum h (W-1)) (W-1) i=columnSum g W i) ∧
      (∀ i, i<W-1 →
        nextColumns (columnSum j K) K i=columnSum h (W-1) i) ∧
      (∀ i, i<K →
        nextColumns (columnSum k K) K i=columnSum j K i) := by
  obtain ⟨h,hh,hc,hp,hcols⟩ :=
    Actual196NongrowthFourDoubleGrowth.four_run_zero_second_predecessor_growth
      t L W d e g (by omega) hrun hlow hg hov hsecond
  obtain ⟨j,k,K,hj,hk,hK,hkc,hcases,hjh,hkj⟩ :=
    actual_nine_ten_two_before (t-5) (W-1) h (by omega) hh hp
  rw [show (t-5)-1=t-6 by omega] at hj
  rw [show (t-5)-2=t-7 by omega] at hk
  exact ⟨h,j,k,K,hh,hc,hp,hj,hk,hK,hkc,hcases,hcols,hjh,hkj⟩

#print axioms actual_nine_ten_two_before
#print axioms four_run_zero_second_three_generations

end Actual196NongrowthNineTenHistory
