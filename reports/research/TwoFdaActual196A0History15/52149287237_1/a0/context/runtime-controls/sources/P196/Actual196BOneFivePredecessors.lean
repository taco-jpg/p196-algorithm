import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent117P2641.Agent124FastPred

/-!
Exact genuine triple predecessors of the remaining twelfth-row B tails.
Every returned alternative retains the same canonical older witness, width,
exit carry and complete forward image. No W3 or extra late-time premise
is used. Elementary helpers are exact attributed copies of the current
BTwoTenPredecessors source; no novelty is claimed for those helpers.
Independent source review and strict compilation remain pending.
-/
namespace Actual196BOneFivePredecessors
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

def Previous (t L : Nat) (d : Nat → Nat) (g : Nat) (p : List Nat) : Prop :=
  ∃ e : Nat → Nat, ∃ K : Nat,
    Canonical (orbit 196 (t-1)) e K ∧ K+g=L ∧
    carry (columnSum e K) K=g ∧ wordPrefix (columnSum e K) 3=p ∧
    FullImageLink (columnSum e K) K (columnSum d L) L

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

private theorem previous_candidates (t L : Nat) (d : Nat → Nat)
    (p : List Nat) (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      3 ≤ K ∧ wordPrefix (columnSum e K) 3 ∈ pred2 p ∧
      FullImageLink (columnSum e K) K (columnSum d L) L := by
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
    (hlink : FullImageLink (columnSum e K) K (columnSum d L) L) :
    Previous t L d g p := by
  refine ⟨e,K,he,?_,hc,hp,hlink⟩
  have hw := hlink.1
  rcases hg with rfl | rfl
  · simpa only [nextWidth,hc,if_true,Nat.add_zero] using hw
  · simpa only [nextWidth,hc,show (1:Nat)≠0 by decide,if_false] using hw

private theorem checked_one_five_seven :
    (pred2 [1,5,7]).all (fun w => decide (w=[10,4,3] ∨ w=[10,4,12] ∨ w=[10,13,3] ∨ w=[10,13,12]))=true := by
  decide +kernel

theorem previous_one_five_seven (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,5,7]) :
    Previous t L d 1 [10,4,3] ∨
      Previous t L d 1 [10,4,12] ∨
      Previous t L d 1 [10,13,3] ∨
      Previous t L d 1 [10,13,12] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [1,5,7] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_one_five_seven) _ hmem)
  rcases hrows with hp0 | hp1 | hp2 | hp3
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp0 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 1 d e [10,4,3]
      (Or.inr rfl) he hc hp0 hlink)
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp1 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inl (finish_previous t L K 1 d e [10,4,12]
      (Or.inr rfl) he hc hp1 hlink))
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp2 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (Or.inl (finish_previous t L K 1 d e [10,13,3]
      (Or.inr rfl) he hc hp2 hlink)))
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp3 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (Or.inr ((finish_previous t L K 1 d e [10,13,12]
      (Or.inr rfl) he hc hp3 hlink))))

private theorem checked_one_five_eight :
    (pred2 [1,5,8]).all (fun w => decide (w=[10,4,4] ∨ w=[10,4,13] ∨ w=[10,13,4] ∨ w=[10,13,13]))=true := by
  decide +kernel

theorem previous_one_five_eight (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,5,8]) :
    Previous t L d 1 [10,4,4] ∨
      Previous t L d 1 [10,4,13] ∨
      Previous t L d 1 [10,13,4] ∨
      Previous t L d 1 [10,13,13] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [1,5,8] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_one_five_eight) _ hmem)
  rcases hrows with hp0 | hp1 | hp2 | hp3
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp0 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 1 d e [10,4,4]
      (Or.inr rfl) he hc hp0 hlink)
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp1 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inl (finish_previous t L K 1 d e [10,4,13]
      (Or.inr rfl) he hc hp1 hlink))
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp2 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (Or.inl (finish_previous t L K 1 d e [10,13,4]
      (Or.inr rfl) he hc hp2 hlink)))
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp3 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (Or.inr ((finish_previous t L K 1 d e [10,13,13]
      (Or.inr rfl) he hc hp3 hlink))))

private theorem checked_eleven_eight_eight :
    (pred2 [11,8,8]).all (fun w => decide (w=[5,14,3]))=true := by
  decide +kernel

theorem previous_eleven_eight_eight (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[11,8,8]) :
    Previous t L d 0 [5,14,3] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [11,8,8] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_eleven_eight_eight) _ hmem)
  have h0 : columnSum e K 0=5 := by
    have hv := ZeroGapBWhole.prefix_value _ 3 _ hrows 0 (by decide)
    change columnSum e K 0=5 at hv
    exact hv
  have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
  exact finish_previous t L K 0 d e [5,14,3]
    (Or.inl rfl) he hc hrows hlink

private theorem checked_eleven_eight_seventeen :
    (pred2 [11,8,17]).all (fun w => decide (w=[5,14,8]))=true := by
  decide +kernel

theorem previous_eleven_eight_seventeen (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[11,8,17]) :
    Previous t L d 0 [5,14,8] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [11,8,17] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_eleven_eight_seventeen) _ hmem)
  have h0 : columnSum e K 0=5 := by
    have hv := ZeroGapBWhole.prefix_value _ 3 _ hrows 0 (by decide)
    change columnSum e K 0=5 at hv
    exact hv
  have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
  exact finish_previous t L K 0 d e [5,14,8]
    (Or.inl rfl) he hc hrows hlink

#print axioms previous_one_five_seven
#print axioms previous_one_five_eight
#print axioms previous_eleven_eight_eight
#print axioms previous_eleven_eight_seventeen

end Actual196BOneFivePredecessors
