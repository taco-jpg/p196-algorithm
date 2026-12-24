import P196.Direct196Overflow.ZeroGapBSecondActual

/-! Bind a third exact ordinary predecessor of the B branch. -/
namespace Direct196Overflow.ZeroGapBThirdActual
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection Agent124.PrefixK Agent124.FastPred
set_option Elab.async false

/-- One fixed lookup in the existing complete prefix predecessor enumerator. -/
theorem predecessors : pred2 [2,17,14] = [[1,8,17]] := by
  decide +kernel

/-- A positive-length B second-inverse run begins with [2,17,14]. -/
theorem language_head (q : Nat → Nat) (m : Nat) (w : List Nat)
    (hm : 1 ≤ m) (hw : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11)
    (hp : wordPrefix q (m + 4) = 2 :: 17 :: w) :
    wordPrefix q 3 = [2,17,14] := by
  have hcons : ∃ v, w = 14 :: v := by
    cases m with
    | zero => omega
    | succ n =>
        simp only [ZeroGapBSecond.language, ZeroGapBSecond.edges,
          List.flatMap_cons, List.flatMap_nil, List.append_nil] at hw
        obtain ⟨v,hv,he⟩ := List.mem_map.mp hw
        exact ⟨v,he.symm⟩
  obtain ⟨v,rfl⟩ := hcons
  have h0 : q 0 = 2 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 4) (2 :: 17 :: 14 :: v) hp 0 (by omega)
  have h1 : q 1 = 17 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 4) (2 :: 17 :: 14 :: v) hp 1 (by omega)
  have h2 : q 2 = 14 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 4) (2 :: 17 :: 14 :: v) hp 2 (by omega)
  change [q 0,q 1,q 2] = [2,17,14]
  rw [h0,h1,h2]

/-- Actual next [2,17,14] forces another zero-carry, same-width step. -/
theorem actual_pair_image (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hfit : 3 ≤ nextWidth q L)
    (hp : wordPrefix (nextColumns q L) 3 = [2,17,14]) :
    DecimalDigits.carry q L = 0 ∧ wordPrefix q 3 = [1,8,17] := by
  have hwidth := nextWidth_le_succ q L
  have h0 : nextColumns q L 0 = 2 := by
    simpa using ZeroGapBWhole.prefix_value (nextColumns q L) 3 [2,17,14] hp 0 (by decide)
  have h1 : nextColumns q L 1 = 17 := by
    simpa using ZeroGapBWhole.prefix_value (nextColumns q L) 3 [2,17,14] hp 1 (by decide)
  have hc := ZeroGapBSecondActual.front_jump_no_overflow q L ha (by omega) (by omega)
  have hfitOld : 3 ≤ L := by simpa [nextWidth,hc] using hfit
  have hcomp := actual_longCompatible q L 3 ha (by decide) hfitOld
  rw [hp] at hcomp
  have hmem := longCompatible_mem_pred2 hcomp
  rw [predecessors] at hmem
  exact ⟨hc,List.mem_singleton.mp hmem⟩

/-- The canonical previous word is fixed at its actual ordinary time. -/
theorem previous_triple (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L)
    (hfit : 3 ≤ L)
    (hp : wordPrefix (columnSum d L) 3 = [2,17,14]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 3 = [1,8,17] := by
  obtain ⟨e,K,hprev,_,_⟩ := numeric196_width_bounds (t - 1)
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ hprev
  obtain ⟨f,hnext,hrep⟩ :=
    representation_next (orbit 196 (t - 1)) e q K hprev (fun _ _ => rfl)
  have htime : (t - 1) + 1 = t := by omega
  change Canonical (orbit 196 ((t - 1) + 1)) f (nextWidth q K) at hnext
  rw [htime] at hnext
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hnext hcan
  rw [hW] at hrep hdigits
  have hcols : ∀ i, i < L → nextColumns q K i = columnSum d L i := by
    intro i hi
    rw [← hrep i hi]
    simp only [columnSum, reflected]
    rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]
  have hfitNext : 3 ≤ nextWidth q K := by omega
  have hproject := projectK_congr 3 (nextColumns q K) (columnSum d L) L hcols
  have hprefix : wordPrefix (nextColumns q K) 3 =
      wordPrefix (columnSum d L) 3 := by
    simpa only [projectK_long 3 (nextColumns q K) L hfit,
      projectK_long 3 (columnSum d L) L hfit] using hproject
  obtain ⟨hc,hs⟩ := actual_pair_image q K ha hfitNext (hprefix.trans hp)
  have hK : K = L := by simpa [nextWidth,hc] using hW
  subst K
  exact ⟨e,hprev,hc,hs⟩

/-- Three actual nonoverflow steps precede an actual B prefix with a
positive gap. Each predecessor is canonical at its stated ordinary time. -/
theorem previous_three_B_prefixes (t L m b : Nat) (d : Nat → Nat)
    (ht : 2 < t) (hm : 1 ≤ m) (hcan : Canonical (orbit 196 t) d L)
    (hb : b = 0 ∨ b = 11) (hfit : m + 4 ≤ L)
    (hp : wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m b) :
    b = 11 ∧ ∃ e f g : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      Canonical (orbit 196 (t - 2)) f L ∧
      Canonical (orbit 196 (t - 3)) g L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      DecimalDigits.carry (columnSum f L) L = 0 ∧
      DecimalDigits.carry (columnSum g L) L = 0 ∧
      wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
      wordPrefix (columnSum f L) 3 = [2,17,14] ∧
      wordPrefix (columnSum g L) 3 = [1,8,17] ∧
      ((L = m + 4 ∧ m % 2 = 0) ∨ 2 * m + 8 ≤ L) := by
  obtain ⟨hb',e,f,he,hf,hce,hcf,hpe,hlang,hwidth⟩ :=
    ZeroGapBSecondActual.previous_two_B_prefixes t L m b d (by omega) hcan hb hfit hp
  obtain ⟨w,hw,hpf⟩ := hlang
  have htriple := language_head (columnSum f L) m w hm hw hpf
  obtain ⟨g,hg,hcg,hpg⟩ := previous_triple (t - 2) L f (by omega) hf (by omega) htriple
  have htime : (t - 2) - 1 = t - 3 := by omega
  rw [htime] at hg
  exact ⟨hb',e,f,g,he,hf,hg,hce,hcf,hcg,hpe,htriple,hpg,hwidth⟩

#print axioms predecessors
#print axioms language_head
#print axioms actual_pair_image
#print axioms previous_triple
#print axioms previous_three_B_prefixes

end Direct196Overflow.ZeroGapBThirdActual
