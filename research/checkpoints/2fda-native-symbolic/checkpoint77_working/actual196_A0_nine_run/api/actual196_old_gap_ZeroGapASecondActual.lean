import P196.Direct196Overflow.ZeroGap196Strong
import P196.Direct196Overflow.ZeroGapASecond

/-! An actual A-source prefix with a nonempty zero gap has an overflowing
ordinary predecessor. The apparent zero-carry inverse would start21520,
which has no preceding actual long image. No inverse graph is regenerated. -/
namespace Direct196Overflow.ZeroGapASecondActual
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open NormalizationBridge SevenColumnProjection Agent124.PrefixK
open SevenColumn Agent124.FastPred
set_option Elab.async false

private theorem dead_checked : pred2 [2,15,2,0] = [] := by
  decide +kernel

private theorem rows_head_or_dead (m : Nat) (p : List Nat) (hm : 1 ≤ m)
    (hp : p ∈ ZeroGapASecond.rowsZero m ∨ p ∈ ZeroGapASecond.rowsEleven m) :
    p.take 4 = [2,15,2,0] ∨ p.getD 0 0 = 14 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rcases hp with hp | hp
  · simp [ZeroGapASecond.rowsZero, ZeroGapASecond.join] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [List.replicate_succ]
  · simp [ZeroGapASecond.rowsEleven, ZeroGapASecond.join] at hp
    rcases hp with rfl | rfl | rfl <;> simp [List.replicate_succ]

theorem previous_columns (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t - 1)) e K ∧
      nextWidth (columnSum e K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i := by
  obtain ⟨e,K,hprev,_,_⟩ := numeric196_width_bounds (t - 1)
  obtain ⟨f,hnext,hrep⟩ :=
    representation_next (orbit 196 (t - 1)) e (columnSum e K) K
      hprev (fun _ _ => rfl)
  have htime : (t - 1) + 1 = t := by omega
  change Canonical (orbit 196 ((t - 1) + 1)) f (nextWidth (columnSum e K) K) at hnext
  rw [htime] at hnext
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hcan
  rw [hW] at hrep hdigits
  refine ⟨e,K,hprev,hW,?_⟩
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum, reflected]
  rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]

private theorem prefix_congr (q r : Nat → Nat) (L k : Nat)
    (hk : k ≤ L) (h : ∀ i, i < L → q i = r i) :
    wordPrefix q k = wordPrefix r k := by
  have he := projectK_congr k q r L h
  simpa only [projectK_long k q L hk, projectK_long k r L hk] using he

private theorem take_prefix (q : Nat → Nat) (k j : Nat) (hj : j ≤ k) :
    (wordPrefix q k).take j = wordPrefix q j := by
  simp only [wordPrefix_eq_range_map, ← List.map_take, List.take_range,
    Nat.min_eq_left hj]

private theorem no_actual_dead_prefix (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L) (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,15,2,0]) : False := by
  obtain ⟨e,K,he,hW,hcols⟩ := previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K + 1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hactual := actual_longCompatible q K 4 ha (by decide) hK
  have hprefix := (prefix_congr (nextColumns q K) (columnSum d L)
    L 4 (by omega) hcols).trans hp
  rw [hprefix] at hactual
  have hm := longCompatible_mem_pred2 hactual
  rw [dead_checked] at hm
  simpa using hm

private theorem carry_of_head_fourteen (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hhead : q 0 = 14) :
    DecimalDigits.carry q L = 1 := by
  have hL : 0 < L := ha.1
  have hs := ha.2.2.2.1 0 ha.1
  simp only [Nat.sub_zero] at hs
  have hlast : q (L - 1) = 14 := hs.symm.trans hhead
  have hb := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have he : DecimalDigits.carry q ((L - 1) + 1) =
      (q (L - 1) + DecimalDigits.carry q (L - 1)) / 10 := rfl
  rw [show (L - 1) + 1 = L by omega, hlast] at he
  have hb' : DecimalDigits.carry q (L - 1) = 0 ∨
      DecimalDigits.carry q (L - 1) = 1 := by omega
  rcases hb' with hzero | hone
  · rw [hzero] at he
    exact he
  · rw [hone] at he
    exact he

/-- A source prefix of either A follower type, with nonempty zero gap,
must have an actual overflowing predecessor once that predecessor itself
has a positive-time ordinary ancestor. All surviving symbolic rows remain
attached to the actual predecessor at widthL-1. -/
theorem previous_source_prefix (t L m a : Nat) (d : Nat → Nat)
    (ht : 1 < t) (hm : 1 ≤ m) (hL : m + 6 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (ha : a = 10 ∨ a = 15)
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapA.source m a) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      columnSum e (L - 1) 0 = 14 ∧
      ((a = 10 ∧ wordPrefix (columnSum e (L - 1)) (m + 5) ∈
          ZeroGapASecond.rowsZero m) ∨
       (a = 15 ∧ wordPrefix (columnSum e (L - 1)) (m + 5) ∈
          ZeroGapASecond.rowsEleven m)) := by
  obtain ⟨e,K,he,hW,hcols⟩ := previous_columns t L d (by omega) hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  have hq : Admissible K q := canonical_admissible _ _ _ he
  have hmax : nextWidth q K ≤ K + 1 := by
    unfold nextWidth
    split <;> omega
  have hfit : m + 5 ≤ K := by omega
  have hactual := actual_longCompatible q K (m + 5) hq (by omega) hfit
  have hprefix := (prefix_congr (nextColumns q K) (columnSum d L)
    L (m + 5) (by omega) hcols).trans hp
  rw [hprefix] at hactual
  have hrows :
      (a = 10 ∧ wordPrefix q (m + 5) ∈ ZeroGapASecond.rowsZero m) ∨
      (a = 15 ∧ wordPrefix q (m + 5) ∈ ZeroGapASecond.rowsEleven m) := by
    rcases ha with rfl | rfl
    · exact Or.inl ⟨rfl,(ZeroGapASecond.compatible_mem m
        (wordPrefix q (m + 5))).1 hactual⟩
    · exact Or.inr ⟨rfl,(ZeroGapASecond.compatible_mem m
        (wordPrefix q (m + 5))).2 hactual⟩
  have hmem : wordPrefix q (m + 5) ∈ ZeroGapASecond.rowsZero m ∨
      wordPrefix q (m + 5) ∈ ZeroGapASecond.rowsEleven m := by
    rcases hrows with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have hhead : q 0 = 14 := by
    rcases rows_head_or_dead m (wordPrefix q (m + 5)) hm hmem with hd | hh
    · have hdead : wordPrefix q 4 = [2,15,2,0] :=
        (take_prefix q (m + 5) 4 (by omega)).symm.trans hd
      exact False.elim (no_actual_dead_prefix (t - 1) K e
        (by omega) (by omega) he hdead)
    · exact (ZeroGapBWhole.prefix_value q (m + 5)
        (wordPrefix q (m + 5)) rfl 0 (by omega)).trans hh
  have hc := carry_of_head_fourteen q K hq hhead
  have hK : K = L - 1 := by
    have hw : K + 1 = L := by simpa [nextWidth,hc] using hW
    omega
  subst K
  exact ⟨e,he,hc,hhead,hrows⟩

#print axioms previous_columns
#print axioms previous_source_prefix
end Direct196Overflow.ZeroGapASecondActual
