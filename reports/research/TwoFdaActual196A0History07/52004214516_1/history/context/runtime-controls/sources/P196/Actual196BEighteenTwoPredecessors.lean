import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ForwardPrefix

/-!
Genuine predecessor selectors behind the retained B sixth prefix [18,17,2].
Every output retains the selected canonical predecessor, its actual width,
its carry, and the complete nextColumns link to the given row.
The [10,11,18] alternative is deliberately retained: this module uses no W3
exclusion and needs only the stated positive time and width assumptions.
The elementary ImageLink/prefix/carry helpers are attributed verbatim copies
from Actual196BNongrowthSixthPredecessors (09015e37).
Source-only; strict compilation, replay, and axiom audit remain pending.
-/
namespace Actual196BEighteenTwoPredecessors

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open NormalizationBridge CarryHistory SevenColumnProjection
open Direct196Overflow SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def ImageLink (q : Nat → Nat) (K : Nat) (r : Nat → Nat) (L : Nat) : Prop :=
  nextWidth q K = L ∧ ∀ i, i < L → nextColumns q K i = r i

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

def Previous (t L : Nat) (d : Nat → Nat) (g : Nat) (p : List Nat) : Prop :=
  ∃ e : Nat → Nat, ∃ K : Nat,
    Canonical (orbit 196 (t-1)) e K ∧ K+g=L ∧
    carry (columnSum e K) K=g ∧
    wordPrefix (columnSum e K) 3=p ∧
    ImageLink (columnSum e K) K (columnSum d L) L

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

private theorem nine_before_eighteen (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (h0 : q 0=9)
    (hnext : nextColumns q K 0=18) :
    carry q K=0 := by
  have hb := carry_bounded q K ha.2.2.1 K (by omega)
  by_cases hz : carry q K=0
  · exact hz
  · apply False.elim
    have hc : carry q K=1 := by omega
    have hl : carry q 1=0 := by
      change (q 0+0)/10=0
      rw [h0]
    have he := next_column_overflow_outer q K ha.1 hc
    rw [hnext,hl,h0] at he
    omega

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

private theorem previous_large_single (t L a b c : Nat)
    (d : Nat → Nat) (p : List Nat)
    (ht : 0<t) (hL : 4≤L) (ha : 10≤a)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=p)
    (hcheck : (pred2 p).all (fun w => decide (w=[a,b,c]))=true) :
    Previous t L d 1 [a,b,c] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ := previous_candidates t L d p ht hL hd hp
  have hprefix : wordPrefix (columnSum e K) 3=[a,b,c] :=
    of_decide_eq_true ((List.all_eq_true.mp hcheck) _ hmem)
  have h0 : columnSum e K 0=a := by
    have hv := ZeroGapBWhole.prefix_value _ 3 _ hprefix 0 (by decide)
    change columnSum e K 0=a at hv
    exact hv
  have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
  exact finish_previous t L K 1 d e [a,b,c] (Or.inr rfl) he hc hprefix hlink

private theorem previous_nine_single (t L b c x y : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[18,b,c])
    (hcheck : (pred2 [18,b,c]).all (fun w => decide (w=[9,x,y]))=true) :
    Previous t L d 0 [9,x,y] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [18,b,c] ht hL hd hp
  have hprefix : wordPrefix (columnSum e K) 3=[9,x,y] :=
    of_decide_eq_true ((List.all_eq_true.mp hcheck) _ hmem)
  have h0 : columnSum e K 0=9 := by
    have hv := ZeroGapBWhole.prefix_value _ 3 _ hprefix 0 (by decide)
    change columnSum e K 0=9 at hv
    exact hv
  have hd0 : columnSum d L 0=18 := by
    have hv := ZeroGapBWhole.prefix_value _ 3 _ hp 0 (by decide)
    change columnSum d L 0=18 at hv
    exact hv
  have hnext : nextColumns (columnSum e K) K 0=18 :=
    (hlink.2 0 (by omega)).trans hd0
  have hc := nine_before_eighteen _ _ (canonical_admissible _ _ _ he) h0 hnext
  exact finish_previous t L K 0 d e [9,x,y] (Or.inl rfl) he hc hprefix hlink

private theorem checked_eighteen_seventeen_two :
    (pred2 [18,17,2]).all (fun w => decide (w=[9,8,11]))=true := by
  decide +kernel

private theorem checked_nine_eight_eleven :
    (pred2 [9,8,11]).all (fun w => decide (w=[4,14,5] ∨ w=[18,9,1]))=true := by
  decide +kernel

private theorem checked_four_fourteen_five :
    (pred2 [4,14,5]).all (fun w => decide (w=[2,7,2]))=true := by
  decide +kernel

private theorem checked_two_seven_two :
    (pred2 [2,7,2]).all (fun w => decide (w=[1,3,11]))=true := by
  decide +kernel

private theorem checked_one_three_eleven :
    (pred2 [1,3,11]).all (fun w => decide (w=[10,2,9] ∨ w=[10,2,18] ∨ w=[10,11,18]))=true := by
  decide +kernel

private theorem checked_eighteen_nine_one :
    (pred2 [18,9,1]).all (fun w => decide (w=[9,4,10]))=true := by
  decide +kernel

private theorem checked_nine_four_ten :
    (pred2 [9,4,10]).all (fun w => decide (w=[4,12,4]))=true := by
  decide +kernel

private theorem checked_four_twelve_four :
    (pred2 [4,12,4]).all (fun w => decide (w=[2,6,2]))=true := by
  decide +kernel

private theorem checked_two_six_two :
    (pred2 [2,6,2]).all (fun w => decide (w=[1,3,1]))=true := by
  decide +kernel

private theorem checked_one_three_one :
    (pred2 [1,3,1]).all (fun w => decide (w=[10,11,9]))=true := by
  decide +kernel

theorem previous_eighteen_seventeen_two (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[18,17,2]) :
    Previous t L d 0 [9,8,11] := by
  exact previous_nine_single t L 17 2 8 11 d ht hL hd hp
    checked_eighteen_seventeen_two

theorem previous_four_fourteen_five (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[4,14,5]) :
    Previous t L d 0 [2,7,2] := by
  exact previous_small_single t L 2 7 2 d [4,14,5] ht hL
    (by decide) hd hp checked_four_fourteen_five

theorem previous_two_seven_two (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,7,2]) :
    Previous t L d 0 [1,3,11] := by
  exact previous_small_single t L 1 3 11 d [2,7,2] ht hL
    (by decide) hd hp checked_two_seven_two

theorem previous_eighteen_nine_one (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[18,9,1]) :
    Previous t L d 0 [9,4,10] := by
  exact previous_nine_single t L 9 1 4 10 d ht hL hd hp
    checked_eighteen_nine_one

theorem previous_nine_four_ten (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[9,4,10]) :
    Previous t L d 0 [4,12,4] := by
  exact previous_small_single t L 4 12 4 d [9,4,10] ht hL
    (by decide) hd hp checked_nine_four_ten

theorem previous_four_twelve_four (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[4,12,4]) :
    Previous t L d 0 [2,6,2] := by
  exact previous_small_single t L 2 6 2 d [4,12,4] ht hL
    (by decide) hd hp checked_four_twelve_four

theorem previous_two_six_two (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,6,2]) :
    Previous t L d 0 [1,3,1] := by
  exact previous_small_single t L 1 3 1 d [2,6,2] ht hL
    (by decide) hd hp checked_two_six_two

theorem previous_one_three_one (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,3,1]) :
    Previous t L d 1 [10,11,9] := by
  exact previous_large_single t L 10 11 9 d [1,3,1] ht hL
    (by decide) hd hp checked_one_three_one

theorem previous_nine_eight_eleven (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[9,8,11]) :
    Previous t L d 0 [4,14,5] ∨ Previous t L d 1 [18,9,1] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [9,8,11] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_nine_eight_eleven) _ hmem)
  rcases hrows with hgood | hgood
  · have h0 : columnSum e K 0=4 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hgood 0 (by decide)
      change columnSum e K 0=4 at hv
      exact hv
    have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 0 d e [4,14,5]
      (Or.inl rfl) he hc hgood hlink)
  · have h0 : columnSum e K 0=18 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hgood 0 (by decide)
      change columnSum e K 0=18 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (finish_previous t L K 1 d e [18,9,1]
      (Or.inr rfl) he hc hgood hlink)

theorem previous_one_three_eleven (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,3,11]) :
    Previous t L d 1 [10,2,9] ∨
    Previous t L d 1 [10,2,18] ∨
    Previous t L d 1 [10,11,18] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [1,3,11] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_one_three_eleven) _ hmem)
  rcases hrows with hgood | hgood | hgood
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hgood 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 1 d e [10,2,9]
      (Or.inr rfl) he hc hgood hlink)
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hgood 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inl (finish_previous t L K 1 d e [10,2,18]
      (Or.inr rfl) he hc hgood hlink))
  · have h0 : columnSum e K 0=10 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hgood 0 (by decide)
      change columnSum e K 0=10 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (finish_previous t L K 1 d e [10,11,18]
      (Or.inr rfl) he hc hgood hlink))

#print axioms previous_eighteen_seventeen_two
#print axioms previous_nine_eight_eleven
#print axioms previous_one_three_eleven

end Actual196BEighteenTwoPredecessors
