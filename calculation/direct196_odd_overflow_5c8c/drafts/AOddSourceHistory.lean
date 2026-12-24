import P196.Direct196Overflow.ZeroGapBSecondActual
import P196.Direct196Overflow.ZeroGapASecondActual

/-! Four forced nongrowth predecessors of the surviving complete-A source
prefix. Every step retains the same actual forward and reflected carry ports.
No full-word inverse census or centre feasibility claim is made here. -/
namespace Direct196Overflow.AOddSourceHistory
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization NormalizationBridge CarryHistory
open SevenColumnProjection
set_option Elab.async false

def front : Nat → List Nat
  | 0 => [16,9,13]
  | 1 => [8,4,16]
  | 2 => [4,2,8]
  | 3 => [2,1,4]
  | _ => [1,0,12]

private theorem prefix_three (q : Nat → Nat) :
    wordPrefix q 3 = [q 0,q 1,q 2] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem actual_ports (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) :
    DecimalDigits.carry q 1 = q 0 / 10 ∧
      DecimalDigits.carry q 2 = (q 1 + DecimalDigits.carry q 1) / 10 ∧
      DecimalDigits.carry q 3 = (q 2 + DecimalDigits.carry q 2) / 10 ∧
      DecimalDigits.carry q L =
        (q 0 + DecimalDigits.carry q (L - 1)) / 10 ∧
      DecimalDigits.carry q (L - 1) =
        (q 1 + DecimalDigits.carry q (L - 2)) / 10 ∧
      DecimalDigits.carry q (L - 2) =
        (q 2 + DecimalDigits.carry q (L - 3)) / 10 := by
  have hp0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have hp1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hp2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hp0
  rw [show L - 1 - 1 = L - 2 by omega] at hp1
  rw [show L - 1 - 2 = L - 3 by omega] at hp2
  refine ⟨?_,rfl,rfl,hp0,hp1,hp2⟩
  change (q 0 + 0) / 10 = q 0 / 10
  rw [Nat.add_zero]

private theorem zero_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 0) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 =
        2 * q 0 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 1 + 10 *
          (DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 1)) =
        2 * q 1 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 2) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 2)) =
        2 * q 2 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 3) := by
  have h0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  have h1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have h2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have hc0 : DecimalDigits.carry q 0 = 0 := rfl
  simp only [Nat.zero_add,Nat.sub_zero,hg,hc0,Nat.add_zero] at h0
  simp only [Nat.reduceAdd,show L - 1 - 1 = L - 2 by omega] at h1
  simp only [Nat.reduceAdd,show L - 1 - 2 = L - 3 by omega] at h2
  exact ⟨h0,h1,h2⟩

private theorem one_emissions (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hg : DecimalDigits.carry q L = 1) :
    nextColumns q L 0 + 10 * DecimalDigits.carry q 1 = q 0 + 1 ∧
      nextColumns q L 1 + 10 * (DecimalDigits.carry q 2 + 1) =
        q 1 + q 0 + DecimalDigits.carry q 1 + DecimalDigits.carry q (L - 1) ∧
      nextColumns q L 2 + 10 *
          (DecimalDigits.carry q 3 + DecimalDigits.carry q (L - 1)) =
        q 2 + q 1 + DecimalDigits.carry q 2 + DecimalDigits.carry q (L - 2) := by
  have h0 := next_column_overflow_outer q L ha.1 hg
  have h1 := next_column_overflow_interior q L 1 (by decide) (by omega)
    ha.2.2.2.1 hg
  have h2 := next_column_overflow_interior q L 2 (by decide) (by omega)
    ha.2.2.2.1 hg
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L - 1 + 1 = L by omega,hg] at h1
  simp only [Nat.reduceAdd,Nat.reduceSub,
    show L - 2 + 1 = L - 1 by omega] at h2
  exact ⟨h0,h1,h2⟩

/-- Every port here belongs to the same actual source. -/
theorem forced_front (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hj : j < 4)
    (hp : wordPrefix (nextColumns q L) 3 = front j) :
    DecimalDigits.carry q L = 0 ∧ wordPrefix q 3 = front (j + 1) := by
  have hA := ZeroGapBWhole.prefix_value (nextColumns q L) 3 (front j) hp 0 (by decide)
  have hB := ZeroGapBWhole.prefix_value (nextColumns q L) 3 (front j) hp 1 (by decide)
  have hC := ZeroGapBWhole.prefix_value (nextColumns q L) 3 (front j) hp 2 (by decide)
  obtain ⟨hl1,hl2,hl3,hr0,hr1,hr2⟩ := actual_ports q L ha hL
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hb0 := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hlb1 := DecimalDigits.carry_bounded q L ha.2.2.1 1 (by omega)
  have hlb2 := DecimalDigits.carry_bounded q L ha.2.2.1 2 (by omega)
  have hlb3 := DecimalDigits.carry_bounded q L ha.2.2.1 3 hL
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hrb3 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
    have hvalues : [q 0,q 1,q 2] = front (j + 1) := by
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [front] at hA hB hC ⊢ <;> omega
    exact ⟨hg,(prefix_three q).trans hvalues⟩
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,he2⟩ := one_emissions q L ha hL hone
    have hout0 := DecimalDigits.column_equation q 0
    have hout1 := DecimalDigits.column_equation q 1
    have hout2 := DecimalDigits.column_equation q 2
    have hout0bound := DecimalDigits.output_bounded q 0
    simp only [Nat.reduceAdd, show DecimalDigits.carry q 0 = 0 by rfl,
      Nat.add_zero] at hout0 hout1 hout2
    exfalso
    have hfirstbit : DecimalDigits.carry q 1 = 0 ∨
        DecimalDigits.carry q 1 = 1 := by omega
    rcases hfirstbit with hfirstbit | hfirstbit <;>
      rcases hcases with rfl | rfl | rfl | rfl <;>
        simp [front] at hA hB hC <;> omega

/-- The forced predecessor remains on the same ordinary196 trajectory. -/
theorem previous_front (t L j : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hj : j < 4)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = front j) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) 3 = front (j + 1) ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3 ≤ K := by omega
  have hnext : wordPrefix (nextColumns q K) 3 = front j := by
    calc
      wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
        rw [prefix_three,prefix_three]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
      _ = front j := hp
  obtain ⟨hg,hprefix⟩ := forced_front q K j ha hK hj hnext
  have hKL : K = L := by simpa [nextWidth,hg] using hW
  subst K
  exact ⟨e,he,hg,hprefix,hcols⟩

/-- Four complete canonical predecessors of the same ordinary trajectory. -/
theorem previous_four_prefixes (t L : Nat) (d : Nat → Nat)
    (ht : 4 ≤ t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [16,9,13]) :
    ∃ e1 e2 e3 e4 : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e1 L ∧
      Canonical (orbit 196 (t - 2)) e2 L ∧
      Canonical (orbit 196 (t - 3)) e3 L ∧
      Canonical (orbit 196 (t - 4)) e4 L ∧
      DecimalDigits.carry (columnSum e1 L) L = 0 ∧
      DecimalDigits.carry (columnSum e2 L) L = 0 ∧
      DecimalDigits.carry (columnSum e3 L) L = 0 ∧
      DecimalDigits.carry (columnSum e4 L) L = 0 ∧
      wordPrefix (columnSum e1 L) 3 = [8,4,16] ∧
      wordPrefix (columnSum e2 L) 3 = [4,2,8] ∧
      wordPrefix (columnSum e3 L) 3 = [2,1,4] ∧
      wordPrefix (columnSum e4 L) 3 = [1,0,12] ∧
      (∀ i, i < L → nextColumns (columnSum e1 L) L i = columnSum d L i) ∧
      (∀ i, i < L → nextColumns (columnSum e2 L) L i = columnSum e1 L i) ∧
      (∀ i, i < L → nextColumns (columnSum e3 L) L i = columnSum e2 L i) ∧
      (∀ i, i < L → nextColumns (columnSum e4 L) L i = columnSum e3 L i) := by
  obtain ⟨e1,he1,hg1,hp1,hs1⟩ :=
    previous_front t L 0 d (by omega) hL (by decide) hcan hp
  obtain ⟨e2,he2,hg2,hp2,hs2⟩ :=
    previous_front (t - 1) L 1 e1 (by omega) hL (by decide) he1 hp1
  rw [show (t - 1) - 1 = t - 2 by omega] at he2
  obtain ⟨e3,he3,hg3,hp3,hs3⟩ :=
    previous_front (t - 2) L 2 e2 (by omega) hL (by decide) he2 hp2
  rw [show (t - 2) - 1 = t - 3 by omega] at he3
  obtain ⟨e4,he4,hg4,hp4,hs4⟩ :=
    previous_front (t - 3) L 3 e3 (by omega) hL (by decide) he3 hp3
  rw [show (t - 3) - 1 = t - 4 by omega] at he4
  exact ⟨e1,e2,e3,e4,he1,he2,he3,he4,hg1,hg2,hg3,hg4,
    hp1,hp2,hp3,hp4,hs1,hs2,hs3,hs4⟩

/-- The fifth incoming step is forced to overflow, with prefix [10,9,2]. -/
theorem forced_tail_overflow (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (hp : wordPrefix (nextColumns q L) 3 = [1,0,12]) :
    DecimalDigits.carry q L = 1 ∧ wordPrefix q 3 = [10,9,2] := by
  have hA : nextColumns q L 0 = 1 := by
    simpa using ZeroGapBWhole.prefix_value (nextColumns q L) 3 [1,0,12] hp 0 (by decide)
  have hB : nextColumns q L 1 = 0 := by
    simpa using ZeroGapBWhole.prefix_value (nextColumns q L) 3 [1,0,12] hp 1 (by decide)
  have hC : nextColumns q L 2 = 12 := by
    simpa using ZeroGapBWhole.prefix_value (nextColumns q L) 3 [1,0,12] hp 2 (by decide)
  obtain ⟨hl1,hl2,hl3,hr0,hr1,hr2⟩ := actual_ports q L ha hL
  have hpos := ha.2.1
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hb0 := DecimalDigits.carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hlb1 := DecimalDigits.carry_bounded q L ha.2.2.1 1 (by omega)
  have hlb2 := DecimalDigits.carry_bounded q L ha.2.2.1 2 (by omega)
  have hlb3 := DecimalDigits.carry_bounded q L ha.2.2.1 3 hL
  have hrb1 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hrb2 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hrb3 := DecimalDigits.carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  by_cases hg : DecimalDigits.carry q L = 0
  · obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
    exfalso
    omega
  · have hone : DecimalDigits.carry q L = 1 := by omega
    obtain ⟨he0,he1,he2⟩ := one_emissions q L ha hL hone
    have hv : q 0 = 10 ∧ q 1 = 9 ∧ q 2 = 2 := by omega
    refine ⟨hone,?_⟩
    rw [prefix_three,hv.1,hv.2.1,hv.2.2]

/-- The predecessor of the last forced row is the actual shorter word.
Its parity is not assumed here; an odd target width gives an even source. -/
theorem previous_tail_overflow (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,0,12]) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 1)) e (L - 1) ∧
      DecimalDigits.carry (columnSum e (L - 1)) (L - 1) = 1 ∧
      wordPrefix (columnSum e (L - 1)) 3 = [10,9,2] ∧
      (∀ i, i < L →
        nextColumns (columnSum e (L - 1)) (L - 1) i = columnSum d L i) := by
  obtain ⟨e,K,he,hW,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hcan
  let q := columnSum e K
  change nextWidth q K = L at hW
  change (∀ i, i < L → nextColumns q K i = columnSum d L i) at hcols
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 3 ≤ K := by omega
  have hnext : wordPrefix (nextColumns q K) 3 = [1,0,12] := by
    calc
      wordPrefix (nextColumns q K) 3 = wordPrefix (columnSum d L) 3 := by
        rw [prefix_three,prefix_three]
        rw [hcols 0 (by omega),hcols 1 (by omega),hcols 2 (by omega)]
      _ = [1,0,12] := hp
  obtain ⟨hg,hprefix⟩ := forced_tail_overflow q K ha hK hnext
  have hKL : K = L - 1 := by
    simp only [nextWidth,hg,Nat.one_ne_zero,if_false] at hW
    omega
  subst K
  exact ⟨e,he,hg,hprefix,hcols⟩


/-- The actual low/high carry ports after the same three source columns. -/
theorem forced_front_ports (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hj : j < 4)
    (hp : wordPrefix (nextColumns q L) 3 = front j) :
    (DecimalDigits.carry q 3, DecimalDigits.carry q (L - 3)) =
      (match j with | 0 => (1,1) | 3 => (1,0) | _ => (0,0)) := by
  obtain ⟨hg,hs⟩ := forced_front q L j ha hL hj hp
  have hs0 := ZeroGapBWhole.prefix_value q 3 (front (j + 1)) hs 0 (by decide)
  have hs1 := ZeroGapBWhole.prefix_value q 3 (front (j + 1)) hs 1 (by decide)
  have hs2 := ZeroGapBWhole.prefix_value q 3 (front (j + 1)) hs 2 (by decide)
  have hA := ZeroGapBWhole.prefix_value (nextColumns q L) 3 (front j) hp 0 (by decide)
  have hB := ZeroGapBWhole.prefix_value (nextColumns q L) 3 (front j) hp 1 (by decide)
  have hC := ZeroGapBWhole.prefix_value (nextColumns q L) 3 (front j) hp 2 (by decide)
  obtain ⟨hl1,hl2,hl3,hr0,hr1,hr2⟩ := actual_ports q L ha hL
  obtain ⟨he0,he1,he2⟩ := zero_emissions q L ha hL hg
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [front] at hs0 hs1 hs2 hA hB hC ⊢ <;> omega

#print axioms forced_front
#print axioms forced_front_ports
#print axioms previous_front
#print axioms previous_four_prefixes
#print axioms forced_tail_overflow
#print axioms previous_tail_overflow
end Direct196Overflow.AOddSourceHistory
