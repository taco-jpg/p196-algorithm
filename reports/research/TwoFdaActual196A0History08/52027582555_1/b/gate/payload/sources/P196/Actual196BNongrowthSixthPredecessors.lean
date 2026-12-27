import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Direct196Overflow.ForwardPrefix

/-!
Additional genuine predecessors behind the B fifth-source alternatives.
These selectors add information beyond BFifthActual: the [4,18,14] row
has a fixed nongrowing predecessor, followed by precisely two late
actual options. Every option retains the same canonical row and full
nextColumns link. No B exclusion is asserted by this module alone.
The elementary prefix/width adapters reuse the attributed patterns in
Actual196BSourceHistory and the accepted ordinary predecessor API.
-/
namespace Actual196BNongrowthSixthPredecessors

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

private theorem checked_four_eighteen :
    (pred2 [4,18,14]).all (fun w => decide (w = [2,9,7])) = true := by
  decide +kernel

private theorem checked_two_nine :
    (pred2 [2,9,7]).all (fun w =>
      decide (w = [1,4,13] ∨ w = [11,7,0] ∨
        w = [11,16,0] ∨ w = [11,16,9])) = true := by
  decide +kernel

private theorem checked_one_four :
    (pred2 [1,4,13]).all (fun w => decide (w = [10,3,9])) = true := by
  decide +kernel

private theorem missing_eleven_sixteen :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [11,16,0]) = none ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [11,16,9]) = none := by
  constructor <;> decide +kernel

/-- The first extra predecessor preserves the exact canonical width. -/
theorem previous_four_eighteen_fourteen (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [4,18,14]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 3 = [2,9,7] ∧
      ImageLink (columnSum e L) L (columnSum d L) L := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [4,18,14] ht hL hd hp
  have hprefix : wordPrefix (columnSum e K) 3 = [2,9,7] :=
    of_decide_eq_true ((List.all_eq_true.mp checked_four_eighteen) _ hmem)
  have hhead : columnSum e K 0 = 2 := by
    simpa using ZeroGapBWhole.prefix_value _ 3 _ hprefix 0 (by decide)
  have hc := small_head_carry (columnSum e K) K
    (canonical_admissible _ _ _ he) (by omega)
  have hK : K = L := by
    have hw := hlink.1
    simpa only [nextWidth,hc,if_true] using hw
  subst K
  exact ⟨e,he,hc,hprefix,hlink⟩

/-- The W3 test is applied to the selected actual predecessor at age≥100.
Both surviving options retain their canonical widths and full image. -/
theorem previous_two_nine_seven (t L : Nat) (d : Nat → Nat)
    (ht : 101 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,9,7]) :
    (∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 3 = [1,4,13] ∧
      ImageLink (columnSum e L) L (columnSum d L) L) ∨
    (∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e (L-1) ∧
      DecimalDigits.carry (columnSum e (L-1)) (L-1) = 1 ∧
      wordPrefix (columnSum e (L-1)) 3 = [11,7,0] ∧
      ImageLink (columnSum e (L-1)) (L-1) (columnSum d L) L) := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [2,9,7] (by omega) hL hd hp
  have hrows := of_decide_eq_true ((List.all_eq_true.mp checked_two_nine) _ hmem)
  have hguard := (ForwardPrefix.late_prefix_mem (t-1) K e he (by omega)).2
  rcases hrows with hgood | hgood | hbad | hbad
  · have hhead : columnSum e K 0 = 1 := by
      simpa using ZeroGapBWhole.prefix_value _ 3 _ hgood 0 (by decide)
    have hc := small_head_carry (columnSum e K) K
      (canonical_admissible _ _ _ he) (by omega)
    have hK : K = L := by
      have hw := hlink.1
      simpa only [nextWidth,hc,if_true] using hw
    subst K
    exact Or.inl ⟨e,he,hc,hgood,hlink⟩
  · have hhead : columnSum e K 0 = 11 := by
      simpa using ZeroGapBWhole.prefix_value _ 3 _ hgood 0 (by decide)
    have hc := large_head_carry (columnSum e K) K
      (canonical_admissible _ _ _ he) (by omega)
    have hw : K+1 = L := by
      have hh := hlink.1
      simpa only [nextWidth,hc,show (1:Nat) ≠ 0 by decide,if_false] using hh
    have hK : K = L-1 := by omega
    subst K
    exact Or.inr ⟨e,he,hc,hgood,hlink⟩
  · unfold Agent124.Forward.Mem at hguard
    rw [hbad,missing_eleven_sixteen.1] at hguard
    exact False.elim (Bool.false_ne_true hguard)
  · unfold Agent124.Forward.Mem at hguard
    rw [hbad,missing_eleven_sixteen.2] at hguard
    exact False.elim (Bool.false_ne_true hguard)

/-- The nongrowing alternative has one further overflowing genuine row. -/
theorem previous_one_four_thirteen (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,4,13]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t-1)) e (L-1) ∧
      DecimalDigits.carry (columnSum e (L-1)) (L-1) = 1 ∧
      wordPrefix (columnSum e (L-1)) 3 = [10,3,9] ∧
      ImageLink (columnSum e (L-1)) (L-1) (columnSum d L) L := by
  obtain ⟨e,K,he,_hK,hmem,hlink⟩ :=
    previous_candidates t L d [1,4,13] ht hL hd hp
  have hprefix : wordPrefix (columnSum e K) 3 = [10,3,9] :=
    of_decide_eq_true ((List.all_eq_true.mp checked_one_four) _ hmem)
  have hhead : columnSum e K 0 = 10 := by
    simpa using ZeroGapBWhole.prefix_value _ 3 _ hprefix 0 (by decide)
  have hc := large_head_carry (columnSum e K) K
    (canonical_admissible _ _ _ he) (by omega)
  have hw : K+1 = L := by
    have hh := hlink.1
    simpa only [nextWidth,hc,show (1:Nat) ≠ 0 by decide,if_false] using hh
  have hK : K = L-1 := by omega
  subst K
  exact ⟨e,he,hc,hprefix,hlink⟩

#print axioms previous_four_eighteen_fourteen
#print axioms previous_two_nine_seven
#print axioms previous_one_four_thirteen

end Actual196BNongrowthSixthPredecessors
