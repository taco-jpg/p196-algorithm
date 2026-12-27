import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent117P2641.Agent124FastPred

/-!
Refined genuine predecessor choices behind [2,10,14] and [2,10,16].
The local [11,17] alternatives are impossible after two genuine
predecessors, because their same-width [5,18] predecessor has no
two-column inverse. No W3 or late-time width premise is used.
All witnesses, widths, carries and full image links are retained.
Elementary helpers are attributed exact or mechanically renamed copies
from the reviewed TwoThirteen source and the pending BLateTwo selector.
This source is new author work pending independent review and strict
compilation, replay and dependency audit. No full B exclusion is claimed.
-/
namespace Actual196BTwoTenPredecessors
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

private theorem three_to_two (q : Nat → Nat) (a b c : Nat)
    (hp : wordPrefix q 3=[a,b,c]) : wordPrefix q 2=[a,b] := by
  have h0 : q 0=a := by
    simpa using ZeroGapBWhole.prefix_value q 3 _ hp 0 (by decide)
  have h1 : q 1=b := by
    simpa using ZeroGapBWhole.prefix_value q 3 _ hp 1 (by decide)
  rw [prefix_two,h0,h1]

private theorem checked_five_eighteen : pred2 [5,18]=[] := by
  decide +kernel

private theorem checked_eleven_seventeen :
    (pred2 [11,17]).all (fun w => decide (w=[5,18]))=true := by
  decide +kernel

private theorem five_eighteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 3≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[5,18]) : False := by
  obtain ⟨e,K,_he,_hK,hmem,_hwidth,_hlink⟩ :=
    previous_pair t L 5 18 d ht hL hd hp
  rw [checked_five_eighteen] at hmem
  cases hmem

/-- The same actual row cannot have prefix [11,17] at age at least two. -/
theorem actual_eleven_seventeen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 2≤t) (hL : 3≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[11,17]) : False := by
  obtain ⟨e,K,he,_hK,hmem,hwidth,_hlink⟩ :=
    previous_pair t L 11 17 d (by omega) hL hd hp
  have hep := of_decide_eq_true
    ((List.all_eq_true.mp checked_eleven_seventeen) _ hmem)
  have he0 := (two_values (columnSum e K) 5 18 hep).1
  have hec := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
  have hKL : K=L := by simpa only [hec,Nat.add_zero] using hwidth
  subst K
  exact five_eighteen_impossible (t-1) L e (by omega) hL he hep


private theorem checked_two_ten_fourteen :
    (pred2 [2,10,14]).all (fun w =>
      decide (w=[1,5,7] ∨ w=[11,8,6] ∨ w=[11,8,15] ∨ w=[11,17,6] ∨ w=[11,17,15]))=true := by
  decide +kernel

theorem previous_two_ten_fourteen (t L : Nat) (d : Nat → Nat)
    (ht : 3≤t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,10,14]) :
    Previous t L d 0 [1,5,7] ∨
      Previous t L d 1 [11,8,6] ∨
      Previous t L d 1 [11,8,15] := by
  obtain ⟨e,K,he,hK,hmem,hlink⟩ :=
    previous_candidates t L d [2,10,14] (by omega) hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_two_ten_fourteen) _ hmem)
  rcases hrows with hp0 | hp1 | hp2 | hp3 | hp4
  · have h0 : columnSum e K 0=1 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp0 0 (by decide)
      change columnSum e K 0=1 at hv
      exact hv
    have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 0 d e [1,5,7]
      (Or.inl rfl) he hc hp0 hlink)
  · have h0 : columnSum e K 0=11 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp1 0 (by decide)
      change columnSum e K 0=11 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inl (finish_previous t L K 1 d e [11,8,6]
      (Or.inr rfl) he hc hp1 hlink))
  · have h0 : columnSum e K 0=11 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp2 0 (by decide)
      change columnSum e K 0=11 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (finish_previous t L K 1 d e [11,8,15]
      (Or.inr rfl) he hc hp2 hlink))
  · have hp2 := three_to_two (columnSum e K) 11 17 6 hp3
    exact False.elim (actual_eleven_seventeen_impossible
      (t-1) K e (by omega) hK he hp2)
  · have hp2 := three_to_two (columnSum e K) 11 17 15 hp4
    exact False.elim (actual_eleven_seventeen_impossible
      (t-1) K e (by omega) hK he hp2)

private theorem checked_two_ten_sixteen :
    (pred2 [2,10,16]).all (fun w =>
      decide (w=[1,5,8] ∨ w=[11,8,8] ∨ w=[11,8,17] ∨ w=[11,17,8] ∨ w=[11,17,17]))=true := by
  decide +kernel

theorem previous_two_ten_sixteen (t L : Nat) (d : Nat → Nat)
    (ht : 3≤t) (hL : 4≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,10,16]) :
    Previous t L d 0 [1,5,8] ∨
      Previous t L d 1 [11,8,8] ∨
      Previous t L d 1 [11,8,17] := by
  obtain ⟨e,K,he,hK,hmem,hlink⟩ :=
    previous_candidates t L d [2,10,16] (by omega) hL hd hp
  have hrows := of_decide_eq_true
    ((List.all_eq_true.mp checked_two_ten_sixteen) _ hmem)
  rcases hrows with hp0 | hp1 | hp2 | hp3 | hp4
  · have h0 : columnSum e K 0=1 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp0 0 (by decide)
      change columnSum e K 0=1 at hv
      exact hv
    have hc := small_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inl (finish_previous t L K 0 d e [1,5,8]
      (Or.inl rfl) he hc hp0 hlink)
  · have h0 : columnSum e K 0=11 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp1 0 (by decide)
      change columnSum e K 0=11 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inl (finish_previous t L K 1 d e [11,8,8]
      (Or.inr rfl) he hc hp1 hlink))
  · have h0 : columnSum e K 0=11 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hp2 0 (by decide)
      change columnSum e K 0=11 at hv
      exact hv
    have hc := large_head_carry _ _ (canonical_admissible _ _ _ he) (by omega)
    exact Or.inr (Or.inr (finish_previous t L K 1 d e [11,8,17]
      (Or.inr rfl) he hc hp2 hlink))
  · have hp2 := three_to_two (columnSum e K) 11 17 8 hp3
    exact False.elim (actual_eleven_seventeen_impossible
      (t-1) K e (by omega) hK he hp2)
  · have hp2 := three_to_two (columnSum e K) 11 17 17 hp4
    exact False.elim (actual_eleven_seventeen_impossible
      (t-1) K e (by omega) hK he hp2)

#print axioms actual_eleven_seventeen_impossible
#print axioms previous_two_ten_fourteen
#print axioms previous_two_ten_sixteen

end Actual196BTwoTenPredecessors
