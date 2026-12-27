import P196.Actual196BEighteenTwoPredecessors

/-!
Actual predecessor selectors behind the retained nongrowing B sixth row.
Seven elementary adapters are verbatim copies from BSeventeenElevenPredecessors;
nine_to_ten_carry is a verbatim copy from BSourceHistory. Existing Previous
and ImageLink predicates retain the canonical row, width, carry and every
forward column. No W3 test or first-hit hypothesis is used here.
-/
namespace Actual196BFourEighteenPredecessors

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open NormalizationBridge CarryHistory SevenColumnProjection
open Direct196Overflow SevenColumn Agent124.FastPred
open Actual196BEighteenTwoPredecessors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem prefix_image (q r : Nat → Nat) (K L : Nat) (p : List Nat)
    (ha : Admissible K q) (hK : 3 ≤ K) (hL : 3 ≤ L)
    (hlink : ∀ i, i < L → nextColumns q K i = r i)
    (hp : wordPrefix r 3 = p) :
    wordPrefix q 3 ∈ pred2 p := by
  have hactual := actual_longCompatible q K 3 ha (by decide) hK
  have himage : wordPrefix (nextColumns q K) 3 = p := by
    rw [prefix_three,hlink 0 (by omega),hlink 1 (by omega),
      hlink 2 (by omega)]
    exact (prefix_three r).symm.trans hp
  rw [himage] at hactual
  exact longCompatible_mem_pred2 hactual

private theorem small_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0 ≤ 8) :
    DecimalDigits.carry q K = 0 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hz : (q 0 + DecimalDigits.carry q (K-1)) / 10 = 0 :=
    Nat.div_eq_of_lt (by omega)
  exact he.trans hz

private theorem large_head_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : 10 ≤ q 0) :
    DecimalDigits.carry q K = 1 := by
  have he := (folded_carry_transition q K 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at he
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hq18 := ha.2.2.1 0 ha.1
  have hone : (q 0 + DecimalDigits.carry q (K-1)) / 10 = 1 := by omega
  exact he.trans hone

private theorem previous_candidates (t L : Nat) (d : Nat → Nat)
    (p : List Nat) (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      3 ≤ K ∧ wordPrefix (columnSum e K) 3 ∈ pred2 p ∧
      ImageLink (columnSum e K) K (columnSum d L) L := by
  obtain ⟨e,K,he,hW,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hmem := prefix_image (columnSum e K) (columnSum d L) K L p
    (canonical_admissible _ _ _ he) hK (by omega) hcols hp
  exact ⟨e,K,he,hK,hmem,hW,hcols⟩

private theorem finish_previous (t L K g : Nat) (d e : Nat → Nat) (p : List Nat)
    (hg : g=0 ∨ g=1)
    (he : Canonical (orbit 196 (t-1)) e K)
    (hc : carry (columnSum e K) K=g)
    (hp : wordPrefix (columnSum e K) 3=p)
    (hlink : ImageLink (columnSum e K) K (columnSum d L) L) :
    Previous t L d g p := by
  refine ⟨e,K,he,?_,hc,hp,hlink⟩
  have hw := hlink.1
  rcases hg with rfl | rfl
  · simpa only [nextWidth,hc,if_true,Nat.add_zero] using hw
  · simpa only [nextWidth,hc,show (1:Nat)≠0 by decide,if_false] using hw

private theorem previous_small_single (t L a b c : Nat)
    (d : Nat → Nat) (p : List Nat)
    (ht : 0<t) (hL : 4≤L) (ha : a≤8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=p)
    (hcheck : (pred2 p).all (fun w => decide (w=[a,b,c]))=true) :
    Previous t L d 0 [a,b,c] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ := previous_candidates t L d p ht hL hd hp
  have hprefix : wordPrefix (columnSum e K) 3=[a,b,c] :=
    of_decide_eq_true ((List.all_eq_true.mp hcheck) _ hmem)
  have h0 : columnSum e K 0=a := by
    have hv := ZeroGapBWhole.prefix_value _ 3 _ hprefix 0 (by decide)
    change columnSum e K 0=a at hv
    exact hv
  have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
  exact finish_previous t L K 0 d e [a,b,c] (Or.inl rfl) he hc hprefix hlink

private theorem nine_to_ten_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0 = 9)
    (hn : nextColumns q K 0 = 10) :
    DecimalDigits.carry q K = 1 := by
  have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  by_cases hz : DecimalDigits.carry q K = 0
  · have hlow : DecimalDigits.carry q 1 = 0 := by
      change (q 0 + 0) / 10 = 0
      rw [hq]
    have he := next_column_no_overflow q K 0 ha.1 ha.2.2.2.1 hz
    have hzero : DecimalDigits.carry q 0 = 0 := rfl
    simp only [Nat.sub_zero,Nat.zero_add,hz,hlow,hzero,Nat.add_zero,hn,hq] at he
    omega
  · omega

private theorem checked_one_four_twelve :
    (pred2 [1,4,12]).all (fun w =>
      decide (w=[10,3,9] ∨ w=[10,3,18] ∨ w=[10,12,18]))=true := by
  decide +kernel

private theorem checked_ten_three_eighteen : pred2 [10,3,18]=[] := by
  decide +kernel

private theorem checked_ten_three_nine :
    (pred2 [10,3,9]).all (fun w =>
      decide (w=[5,1,9] ∨ w=[5,1,14] ∨ w=[9,13,5] ∨ w=[9,13,14]))=true := by
  decide +kernel

private theorem checked_ten_twelve_eighteen :
    (pred2 [10,12,18]).all (fun w => decide (w=[5,6,9]))=true := by
  decide +kernel

theorem ten_three_eighteen_impossible (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[10,3,18]) : False := by
  obtain ⟨e,K,_he,_hK,hmem,_hlink⟩ :=
    previous_candidates t L d [10,3,18] ht hL hd hp
  rw [checked_ten_three_eighteen] at hmem
  exact List.not_mem_nil hmem

/-- The rejected row is itself a genuine positive-time image. -/
theorem previous_one_four_twelve (t L : Nat) (d : Nat → Nat)
    (ht : 2≤t) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,4,12]) :
    Previous t L d 1 [10,3,9] ∨ Previous t L d 1 [10,12,18] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [1,4,12] (by omega) (by omega) hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_one_four_twelve) _ hmem)
  rcases hrows with hgood | hbad | hgood
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hgood 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 1 d e [10,3,9]
      (Or.inr rfl) he hc hgood hlink)
  · have hmax : L≤K+1 := by
      have hw := hlink.1
      unfold nextWidth at hw
      split at hw <;> omega
    exact False.elim (ten_three_eighteen_impossible (t-1) K e
      (by omega) (by omega) he hbad)
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hgood 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (finish_previous t L K 1 d e [10,12,18]
      (Or.inr rfl) he hc hgood hlink)

theorem previous_ten_three_nine (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[10,3,9]) :
    Previous t L d 0 [5,1,9] ∨ Previous t L d 0 [5,1,14] ∨
      Previous t L d 1 [9,13,5] ∨ Previous t L d 1 [9,13,14] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [10,3,9] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_ten_three_nine) _ hmem)
  rcases hrows with hp0 | hp1 | hp2 | hp3
  · have h0 : columnSum e K 0=5 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp0 0 (by decide)
      change columnSum e K 0=5 at hv
      exact hv
    have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 0 d e [5,1,9]
      (Or.inl rfl) he hc hp0 hlink)
  · have h0 : columnSum e K 0=5 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp1 0 (by decide)
      change columnSum e K 0=5 at hv
      exact hv
    have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inl (finish_previous t L K 0 d e [5,1,14]
      (Or.inl rfl) he hc hp1 hlink))
  · have h0 : columnSum e K 0=9 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp2 0 (by decide)
      change columnSum e K 0=9 at hv
      exact hv
    have hd0 : columnSum d L 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp 0 (by decide)
      change columnSum d L 0=10 at hv
      exact hv
    have hn : nextColumns (columnSum e K) K 0=10 :=
      (hlink.2 0 (by omega)).trans hd0
    have hc := nine_to_ten_carry _ _ (canonical_admissible _ _ _ he) h0 hn
    exact Or.inr (Or.inr (Or.inl (finish_previous t L K 1 d e [9,13,5]
      (Or.inr rfl) he hc hp2 hlink)))
  · have h0 : columnSum e K 0=9 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp3 0 (by decide)
      change columnSum e K 0=9 at hv
      exact hv
    have hd0 : columnSum d L 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp 0 (by decide)
      change columnSum d L 0=10 at hv
      exact hv
    have hn : nextColumns (columnSum e K) K 0=10 :=
      (hlink.2 0 (by omega)).trans hd0
    have hc := nine_to_ten_carry _ _ (canonical_admissible _ _ _ he) h0 hn
    exact Or.inr (Or.inr (Or.inr (finish_previous t L K 1 d e [9,13,14]
      (Or.inr rfl) he hc hp3 hlink)))

theorem previous_ten_twelve_eighteen (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[10,12,18]) :
    Previous t L d 0 [5,6,9] := by
  exact previous_small_single t L 5 6 9 d [10,12,18] ht hL
    (by decide) hd hp checked_ten_twelve_eighteen

#print axioms previous_one_four_twelve
#print axioms previous_ten_three_nine
#print axioms previous_ten_twelve_eighteen

end Actual196BFourEighteenPredecessors
