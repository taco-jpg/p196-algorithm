import P196.Actual196BFourEighteenPredecessors

/-!
Actual predecessor choices behind the three retained tenth-row prefixes.
The seven elementary adapters are attributed verbatim reuse from
BFourEighteenPredecessors. Every Previous conclusion retains the same
canonical witness, width, carry and complete ImageLink. No W3 filter
or first-hit hypothesis is used in these selectors.
-/
namespace Actual196BLateTwoPredecessors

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

private theorem checked_five_one_nine :
    (pred2 [5,1,9]).all (fun w =>
      decide (w=[2,10,14]))=true := by
  decide +kernel

private theorem checked_five_one_fourteen :
    (pred2 [5,1,14]).all (fun w =>
      decide (w=[2,10,16]))=true := by
  decide +kernel

private theorem checked_five_six_nine :
    (pred2 [5,6,9]).all (fun w =>
      decide (w=[2,13,4] ∨ w=[2,13,9] ∨ w=[14,1,8] ∨ w=[14,1,17] ∨ w=[14,10,8] ∨ w=[14,10,17]))=true := by
  decide +kernel

private theorem checked_two_thirteen_four :
    (pred2 [2,13,4]).all (fun w =>
      decide (w=[1,6,12]))=true := by
  decide +kernel

private theorem checked_one_six_twelve :
    (pred2 [1,6,12]).all (fun w =>
      decide (w=[10,5,7] ∨ w=[10,5,16] ∨ w=[10,14,7] ∨ w=[10,14,16]))=true := by
  decide +kernel

theorem previous_five_one_nine (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,1,9]) :
    Previous t L d 0 [2,10,14] := by
  exact previous_small_single t L 2 10 14 d [5,1,9] ht hL
    (by decide) hd hp checked_five_one_nine

theorem previous_five_one_fourteen (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,1,14]) :
    Previous t L d 0 [2,10,16] := by
  exact previous_small_single t L 2 10 16 d [5,1,14] ht hL
    (by decide) hd hp checked_five_one_fourteen

theorem previous_five_six_nine (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,6,9]) :
    Previous t L d 0 [2,13,4] ∨
      Previous t L d 0 [2,13,9] ∨
      Previous t L d 1 [14,1,8] ∨
      Previous t L d 1 [14,1,17] ∨
      Previous t L d 1 [14,10,8] ∨
      Previous t L d 1 [14,10,17] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [5,6,9] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_five_six_nine) _ hmem)
  rcases hrows with hp0 | hp1 | hp2 | hp3 | hp4 | hp5
  · have h0 : columnSum e K 0=2 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp0 0 (by decide)
      change columnSum e K 0=2 at hv
      exact hv
    have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 0 d e [2,13,4]
      (Or.inl rfl) he hc hp0 hlink)
  · have h0 : columnSum e K 0=2 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp1 0 (by decide)
      change columnSum e K 0=2 at hv
      exact hv
    have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inl (finish_previous t L K 0 d e [2,13,9]
      (Or.inl rfl) he hc hp1 hlink))
  · have h0 : columnSum e K 0=14 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp2 0 (by decide)
      change columnSum e K 0=14 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (Or.inl (finish_previous t L K 1 d e [14,1,8]
      (Or.inr rfl) he hc hp2 hlink)))
  · have h0 : columnSum e K 0=14 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp3 0 (by decide)
      change columnSum e K 0=14 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inl (finish_previous t L K 1 d e [14,1,17]
      (Or.inr rfl) he hc hp3 hlink))))
  · have h0 : columnSum e K 0=14 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp4 0 (by decide)
      change columnSum e K 0=14 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finish_previous t L K 1 d e [14,10,8]
      (Or.inr rfl) he hc hp4 hlink)))))
  · have h0 : columnSum e K 0=14 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp5 0 (by decide)
      change columnSum e K 0=14 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (finish_previous t L K 1 d e [14,10,17]
      (Or.inr rfl) he hc hp5 hlink)))))

theorem previous_two_thirteen_four (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,13,4]) :
    Previous t L d 0 [1,6,12] := by
  exact previous_small_single t L 1 6 12 d [2,13,4] ht hL
    (by decide) hd hp checked_two_thirteen_four

theorem previous_one_six_twelve (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,6,12]) :
    Previous t L d 1 [10,5,7] ∨
      Previous t L d 1 [10,5,16] ∨
      Previous t L d 1 [10,14,7] ∨
      Previous t L d 1 [10,14,16] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [1,6,12] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_one_six_twelve) _ hmem)
  rcases hrows with hp0 | hp1 | hp2 | hp3
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp0 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 1 d e [10,5,7]
      (Or.inr rfl) he hc hp0 hlink)
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp1 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inl (finish_previous t L K 1 d e [10,5,16]
      (Or.inr rfl) he hc hp1 hlink))
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp2 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (Or.inl (finish_previous t L K 1 d e [10,14,7]
      (Or.inr rfl) he hc hp2 hlink)))
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp3 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (Or.inr (finish_previous t L K 1 d e [10,14,16]
      (Or.inr rfl) he hc hp3 hlink)))

#print axioms previous_five_six_nine
#print axioms previous_one_six_twelve

end Actual196BLateTwoPredecessors
