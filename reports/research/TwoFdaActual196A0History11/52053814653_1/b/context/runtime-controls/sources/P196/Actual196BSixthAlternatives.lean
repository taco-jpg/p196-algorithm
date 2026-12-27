import P196.Actual196BNongrowthSixth

/-!
The retained sixth-source branches of a genuine nonfull B target.
This module uses the independently reviewed exclusion of [4,18,14]
and keeps the very same sixth canonical predecessor selected there.
The nongrowing alternative extends by two further nongrowing actual
rows, [2,9,5] then [1,4,12]. The growing alternatives remain open.

Five elementary prefix/carry/width adapters below are copied verbatim
from Actual196BNongrowthSixthPredecessors, with attribution. No novelty
is claimed for those adapters or the historical five-row B support.
-/
namespace Actual196BSixthAlternatives

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open NormalizationBridge CarryHistory SevenColumnProjection
open Direct196Overflow SevenColumn Agent124.FastPred
open Actual196BNongrowthSixthPredecessors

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

private theorem checked_nine_seventeen_one :
    (pred2 [9,17,1]).all (fun w => decide (w = [4,18,10])) = true := by
  decide +kernel

private theorem checked_nine_seventeen_ten :
    (pred2 [9,17,10]).all (fun w =>
      decide (w = [4,18,14] ∨ w = [18,8,2] ∨ w = [18,8,11] ∨
        w = [18,17,2] ∨ w = [18,17,11])) = true := by
  decide +kernel

private theorem missing_eighteen_eight :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [18,8,2]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [18,8,11]) = none := by
  constructor <;> decide +kernel

private theorem checked_four_eighteen_ten :
    (pred2 [4,18,10]).all (fun w => decide (w = [2,9,5])) = true := by
  decide +kernel

private theorem checked_two_nine_five :
    (pred2 [2,9,5]).all (fun w => decide (w = [1,4,12])) = true := by
  decide +kernel

private theorem sixth_prefix_options
    (t K L : Nat) (k : Nat → Nat) (r : Nat → Nat)
    (ht : 100 ≤ t) (hL : 4 ≤ L)
    (hk : Canonical (orbit 196 t) k K)
    (hlink : ImageLink (columnSum k K) K r L)
    (hr : wordPrefix r 3 = [9,17,1] ∨ wordPrefix r 3 = [9,17,10]) :
    (wordPrefix (columnSum k K) 3 = [4,18,10] ∧
      wordPrefix r 3 = [9,17,1]) ∨
    (wordPrefix (columnSum k K) 3 = [4,18,14] ∧
      wordPrefix r 3 = [9,17,10]) ∨
    ((wordPrefix (columnSum k K) 3 = [18,17,2] ∨
      wordPrefix (columnSum k K) 3 = [18,17,11]) ∧
      wordPrefix r 3 = [9,17,10]) := by
  have hmax : nextWidth (columnSum k K) K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by have hw := hlink.1; omega
  rcases hr with hr | hr
  · have hmem := prefix_image (columnSum k K) r K L [9,17,1]
      (canonical_admissible _ _ _ hk) hK (by omega) hlink.2 hr
    have hp : wordPrefix (columnSum k K) 3 = [4,18,10] :=
      of_decide_eq_true ((List.all_eq_true.mp checked_nine_seventeen_one) _ hmem)
    exact Or.inl ⟨hp,hr⟩
  · have hmem := prefix_image (columnSum k K) r K L [9,17,10]
      (canonical_admissible _ _ _ hk) hK (by omega) hlink.2 hr
    have hrows := of_decide_eq_true
      ((List.all_eq_true.mp checked_nine_seventeen_ten) _ hmem)
    have hguard := (ForwardPrefix.late_prefix_mem t K k hk ht).2
    rcases hrows with hp | hbad | hbad | hp | hp
    · exact Or.inr (Or.inl ⟨hp,hr⟩)
    · unfold Agent124.Forward.Mem at hguard
      rw [hbad,missing_eighteen_eight.1] at hguard
      exact False.elim (Bool.false_ne_true hguard)
    · unfold Agent124.Forward.Mem at hguard
      rw [hbad,missing_eighteen_eight.2] at hguard
      exact False.elim (Bool.false_ne_true hguard)
    · exact Or.inr (Or.inr ⟨Or.inl hp,hr⟩)
    · exact Or.inr (Or.inr ⟨Or.inr hp,hr⟩)

private theorem previous_small_single
    (t L a b c : Nat) (d : Nat → Nat) (p : List Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (ha : a ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = p)
    (hcheck : (pred2 p).all (fun w => decide (w = [a,b,c])) = true) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 3 = [a,b,c] ∧
      ImageLink (columnSum e L) L (columnSum d L) L := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d p ht hL hd hp
  have hprefix : wordPrefix (columnSum e K) 3 = [a,b,c] :=
    of_decide_eq_true ((List.all_eq_true.mp hcheck) _ hmem)
  have hhead : columnSum e K 0 = a := by
    have hv := ZeroGapBWhole.prefix_value _ 3 _ hprefix 0 (by decide)
    change columnSum e K 0 = a at hv
    exact hv
  have hc := small_head_carry (columnSum e K) K
    (canonical_admissible _ _ _ he) (by omega)
  have hK : K = L := by
    have hw := hlink.1
    simpa only [nextWidth,hc,if_true] using hw
  subst K
  exact ⟨e,he,hc,hprefix,hlink⟩

/-- The retained nongrowing sixth prefix has an exact seventh prefix. -/
theorem previous_four_eighteen_ten (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [4,18,10]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 3 = [2,9,5] ∧
      ImageLink (columnSum e L) L (columnSum d L) L := by
  exact previous_small_single t L 2 9 5 d [4,18,10] ht hL
    (by decide) hd hp checked_four_eighteen_ten

/-- The same seventh row has an exact eighth predecessor of equal width. -/
theorem previous_two_nine_five (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,9,5]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 3 = [1,4,12] ∧
      ImageLink (columnSum e L) L (columnSum d L) L := by
  exact previous_small_single t L 1 4 12 d [2,9,5] ht hL
    (by decide) hd hp checked_two_nine_five

/-- All retained sixth alternatives, with the original B witness and
every full image link preserved. The nongrowing branch includes its
two additional same-width predecessors. Neither retained branch is
asserted to be reachable from196. -/
theorem actual_B11_sixth_alternatives
    (t L m : Nat) (d : Nat → Nat)
    (ht : 108 ≤ t) (hm : 4 ≤ m) (hwide : 2*m+8 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11) :
    ∃ e f g h j k : Nat → Nat, ∃ K : Nat,
      Actual196BSourceHistory.FourRows (t-1) L m e f g h j ∧
      ImageLink (columnSum e L) L (columnSum d L) L ∧
      Canonical (orbit 196 (t-6)) k K ∧
      ImageLink (columnSum k K) K (columnSum j (L-2)) (L-2) ∧
      ((K = L-2 ∧ DecimalDigits.carry (columnSum k K) K = 0 ∧
        wordPrefix (columnSum k K) 3 = [4,18,10] ∧
        wordPrefix (columnSum j (L-2)) 3 = [9,17,1] ∧
        ∃ r s : Nat → Nat,
          Canonical (orbit 196 (t-7)) r (L-2) ∧
          Canonical (orbit 196 (t-8)) s (L-2) ∧
          DecimalDigits.carry (columnSum r (L-2)) (L-2) = 0 ∧
          DecimalDigits.carry (columnSum s (L-2)) (L-2) = 0 ∧
          wordPrefix (columnSum r (L-2)) 3 = [2,9,5] ∧
          wordPrefix (columnSum s (L-2)) 3 = [1,4,12] ∧
          ImageLink (columnSum r (L-2)) (L-2) (columnSum k K) K ∧
          ImageLink (columnSum s (L-2)) (L-2) (columnSum r (L-2)) (L-2)) ∨
       (K = L-3 ∧ DecimalDigits.carry (columnSum k K) K = 1 ∧
        (wordPrefix (columnSum k K) 3 = [18,17,2] ∨
          wordPrefix (columnSum k K) 3 = [18,17,11]) ∧
        wordPrefix (columnSum j (L-2)) 3 = [9,17,10])) := by
  obtain ⟨e,f,g,h,j,k,K,hist,hed,hk,hkj,hnot⟩ :=
    Actual196BNongrowthSixth.actual_B11_sixth_restriction
      t L m d ht hm hwide hd hp
  have hoptions := sixth_prefix_options (t-6) K (L-2) k
    (columnSum j (L-2)) (by omega) (by omega) hk hkj hist.j_prefix
  refine ⟨e,f,g,h,j,k,K,hist,hed,hk,hkj,?_⟩
  rcases hoptions with ⟨hkp,hjp⟩ | ⟨hbad,_hjp⟩ | ⟨hkp,hjp⟩
  · have hk0 : columnSum k K 0 = 4 := by
      have hv := ZeroGapBWhole.prefix_value _ 3 _ hkp 0 (by decide)
      change columnSum k K 0 = 4 at hv
      exact hv
    have hkc := small_head_carry (columnSum k K) K
      (canonical_admissible _ _ _ hk) (by omega)
    have hK : K = L-2 := by
      have hw := hkj.1
      simpa only [nextWidth,hkc,if_true] using hw
    subst K
    obtain ⟨r,hr,hrc,hrp,hrk⟩ :=
      previous_four_eighteen_ten (t-6) (L-2) k
        (by omega) (by omega) hk hkp
    rw [show (t-6)-1=t-7 by omega] at hr
    obtain ⟨s,hs,hsc,hsp,hsr⟩ :=
      previous_two_nine_five (t-7) (L-2) r
        (by omega) (by omega) hr hrp
    rw [show (t-7)-1=t-8 by omega] at hs
    exact Or.inl ⟨rfl,hkc,hkp,hjp,r,s,hr,hs,hrc,hsc,hrp,hsp,hrk,hsr⟩
  · exact False.elim (hnot hbad)
  · have hk0 : columnSum k K 0 = 18 := by
      rcases hkp with hkp | hkp
      · have hv := ZeroGapBWhole.prefix_value _ 3 _ hkp 0 (by decide)
        change columnSum k K 0 = 18 at hv
        exact hv
      · have hv := ZeroGapBWhole.prefix_value _ 3 _ hkp 0 (by decide)
        change columnSum k K 0 = 18 at hv
        exact hv
    have hkc := large_head_carry (columnSum k K) K
      (canonical_admissible _ _ _ hk) (by omega)
    have hw : K+1 = L-2 := by
      have hh := hkj.1
      simpa only [nextWidth,hkc,show (1:Nat) ≠ 0 by decide,if_false] using hh
    have hK : K = L-3 := by omega
    exact Or.inr ⟨hK,hkc,hkp,hjp⟩

#print axioms previous_four_eighteen_ten
#print axioms previous_two_nine_five
#print axioms actual_B11_sixth_alternatives

end Actual196BSixthAlternatives
