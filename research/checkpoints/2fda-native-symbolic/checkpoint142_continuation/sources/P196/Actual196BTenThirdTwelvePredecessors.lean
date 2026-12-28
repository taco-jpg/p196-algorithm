import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent117P2641.Agent124FastPred

/-!
Genuine predecessors of the two retained third12 rows.
Every selected witness keeps its canonical clock, width, exit carry and
complete image. The actual four-column word [5,2,6,4] is impossible after
three genuine earlier rows: [2,11,2,12], then [1,5,11,5], then no inverse.
No W3 membership or extra late-time premise is used.
Eight elementary declarations are exact attributed copies of the reviewed
BOneFivePredecessors source. This source is independent/strict pending.
-/
namespace Actual196BTenThirdTwelvePredecessors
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

private theorem nine_to_ten_carry (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hq : q 0=9)
    (hn : nextColumns q K 0=10) : carry q K=1 := by
  have hb := carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
  have hcases : carry q K=0 ∨ carry q K=1 := by omega
  rcases hcases with hc | hc
  · have hl : carry q 1=0 := by
      change (q 0+0)/10=0
      rw [hq]
    have hz : carry q 0=0 := rfl
    have he := next_column_no_overflow q K 0 ha.1 ha.2.2.2.1 hc
    simp only [Nat.zero_add,Nat.sub_zero,hn,hq,hl,hc,hz] at he
    omega
  · exact hc

private theorem prefix_four (q : Nat → Nat) :
    wordPrefix q 4=[q 0,q 1,q 2,q 3] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem previous_four (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (ht : 0<t) (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 4≤K ∧ L≤K+1 ∧
      wordPrefix (columnSum e K) 4∈pred2 p ∧
      FullImageLink (columnSum e K) K (columnSum d L) L := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4≤K := by omega
  have ha := canonical_admissible _ _ _ he
  have hactual := actual_longCompatible (columnSum e K) K 4 ha (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 4=p := by
    rw [prefix_four,hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega)]
    exact (prefix_four (columnSum d L)).symm.trans hp
  rw [himage] at hactual
  exact ⟨e,K,he,hK,by omega,longCompatible_mem_pred2 hactual,hW,hcols⟩

private theorem checked_five_two_six_four :
    (pred2 [5,2,6,4]).all (fun w => decide (w=[2,11,2,12]))=true := by
  decide +kernel

private theorem checked_two_eleven_two_twelve :
    (pred2 [2,11,2,12]).all (fun w => decide (w=[1,5,11,5]))=true := by
  decide +kernel

private theorem checked_one_five_eleven_five :
    pred2 [1,5,11,5]=[] := by
  decide +kernel

theorem actual_five_two_six_four_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 3≤t) (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,2,6,4]) : False := by
  obtain ⟨e,K,he,_hK,hKL,hm1,_hlink1⟩ :=
    previous_four t L d _ (by omega) (by omega) hd hp
  have hp1 := of_decide_eq_true
    ((List.all_eq_true.mp checked_five_two_six_four) _ hm1)
  obtain ⟨f,J,hf,_hJ,hJK,hm2,_hlink2⟩ :=
    previous_four (t-1) K e _ (by omega) (by omega) he hp1
  have hp2 := of_decide_eq_true
    ((List.all_eq_true.mp checked_two_eleven_two_twelve) _ hm2)
  obtain ⟨g,N,_hg,_hN,_hNJ,hm3,_hlink3⟩ :=
    previous_four (t-1-1) J f _ (by omega) (by omega) hf hp2
  rw [checked_one_five_eleven_five] at hm3
  cases hm3

private theorem checked_ten_four_twelve :
    (pred2 [10,4,12]).all
      (fun w => decide (w=[5,2,6] ∨ w=[9,14,7] ∨ w=[9,14,16]))=true := by
  decide +kernel

theorem previous_ten_four_twelve (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[10,4,12]) :
    Previous t L d 0 [5,2,6] ∨ Previous t L d 1 [9,14,7] ∨
      Previous t L d 1 [9,14,16] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [10,4,12] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_ten_four_twelve) _ hmem)
  have hd0 : columnSum d L 0=10 := by
    have h := ZeroGapBWhole.prefix_value _ 3 _ hp 0 (by decide)
    change columnSum d L 0=10 at h
    exact h
  have hn : nextColumns (columnSum e K) K 0=10 :=
    (hlink.2 0 (by omega)).trans hd0
  rcases hrows with hp0 | hp1 | hp2
  · have h0 : columnSum e K 0=5 := by
      have h := ZeroGapBWhole.prefix_value _ 3 _ hp0 0 (by decide)
      change columnSum e K 0=5 at h
      exact h
    have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 0 d e [5,2,6]
      (Or.inl rfl) he hc hp0 hlink)
  · have h0 : columnSum e K 0=9 := by
      have h := ZeroGapBWhole.prefix_value _ 3 _ hp1 0 (by decide)
      change columnSum e K 0=9 at h
      exact h
    have hc := nine_to_ten_carry _ _ (canonical_admissible _ _ _ he) h0 hn
    exact Or.inr (Or.inl (finish_previous t L K 1 d e [9,14,7]
      (Or.inr rfl) he hc hp1 hlink))
  · have h0 : columnSum e K 0=9 := by
      have h := ZeroGapBWhole.prefix_value _ 3 _ hp2 0 (by decide)
      change columnSum e K 0=9 at h
      exact h
    have hc := nine_to_ten_carry _ _ (canonical_admissible _ _ _ he) h0 hn
    exact Or.inr (Or.inr (finish_previous t L K 1 d e [9,14,16]
      (Or.inr rfl) he hc hp2 hlink))

private theorem checked_ten_thirteen_twelve :
    (pred2 [10,13,12]).all (fun w => decide (w=[5,6,16]))=true := by
  decide +kernel

theorem previous_ten_thirteen_twelve (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[10,13,12]) :
    Previous t L d 0 [5,6,16] := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [10,13,12] ht hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_ten_thirteen_twelve) _ hmem)
  have h0 : columnSum e K 0=5 := by
    have h := ZeroGapBWhole.prefix_value _ 3 _ hrows 0 (by decide)
    change columnSum e K 0=5 at h
    exact h
  have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
  exact finish_previous t L K 0 d e [5,6,16]
    (Or.inl rfl) he hc hrows hlink

#print axioms actual_five_two_six_four_impossible
#print axioms previous_ten_four_twelve
#print axioms previous_ten_thirteen_twelve

end Actual196BTenThirdTwelvePredecessors
