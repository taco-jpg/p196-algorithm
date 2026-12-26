import P196.Orbit196.NongrowthWindows.Predecessors.OuterOneSupportScalar
import P196.Prefixes.DecimalPair.AllWidth.Obstructions

/-! A complete seven-column physical source, with an even center resetting
its actual carry. Boundary ports are not selected independently. -/
namespace P196.Direct196Nongrowth.OuterOneSupport
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def witnessY (x c u : Nat) : Nat :=
  if c = 0 then (u + 10 - (x + 1) / 10) % 10
  else 9 + (u + 1 - (x + 1) / 10) % 10

def witnessColumns (x c u : Nat) : Nat → Nat
  | 0 => 10
  | 1 => x
  | 2 => witnessY x c u
  | 3 => 18 * c
  | 4 => witnessY x c u
  | 5 => x
  | 6 => 10
  | _ => 0

theorem witness_y_properties (x c u : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (hu : u < 10) :
    witnessY x c u ≤ 18 ∧
    (witnessY x c u + (x + 1) / 10) % 10 = u ∧
    (witnessY x c u + c) / 10 = c := by
  have hh : (x + 1) / 10 ≤ 1 := by omega
  by_cases hz : c = 0
  · simp only [witnessY, if_pos hz]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · simp only [witnessY, if_neg hz]
    have hone : c = 1 := by omega
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem witness_admissible (x c u : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (hu : u < 10) :
    Admissible 7 (witnessColumns x c u) := by
  have hy := (witness_y_properties x c u hx hc hu).1
  refine ⟨by decide, by change 0 < (10 : Nat); decide, ?_, ?_, ?_⟩
  · intro i hi
    have hcases :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [witnessColumns] <;> omega
  · intro i hi
    have hcases :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro i hi hcenter
    have hi3 : i = 3 := by omega
    subst i
    simp only [witnessColumns]
    omega

theorem witness_carries (x c u : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (hu : u < 10) :
    carry (witnessColumns x c u) 1 = 1 ∧
    carry (witnessColumns x c u) 2 = (x + 1) / 10 ∧
    carry (witnessColumns x c u) 4 = c ∧
    carry (witnessColumns x c u) 5 = c ∧
    carry (witnessColumns x c u) 6 = (x + c) / 10 ∧
    carry (witnessColumns x c u) 7 = 1 := by
  have ha := witness_admissible x c u hx hc hu
  have hy := witness_y_properties x c u hx hc hu
  have hb3 := carry_bounded (witnessColumns x c u) 7 ha.2.2.1 3 (by decide)
  have hb6 := carry_bounded (witnessColumns x c u) 7 ha.2.2.1 6 (by decide)
  have h1 : carry (witnessColumns x c u) 1 = 1 := by
    change (10 + 0) / 10 = (1 : Nat)
    decide
  have h2 : carry (witnessColumns x c u) 2 = (x + 1) / 10 := by
    change (x + carry (witnessColumns x c u) 1) / 10 = (x + 1) / 10
    rw [h1]
  have h4 : carry (witnessColumns x c u) 4 = c := by
    change (18 * c + carry (witnessColumns x c u) 3) / 10 = c
    omega
  have h5 : carry (witnessColumns x c u) 5 = c := by
    change (witnessY x c u + carry (witnessColumns x c u) 4) / 10 = c
    rw [h4]
    exact hy.2.2
  have h6 : carry (witnessColumns x c u) 6 = (x + c) / 10 := by
    change (x + carry (witnessColumns x c u) 5) / 10 = (x + c) / 10
    rw [h5]
  have h7 : carry (witnessColumns x c u) 7 = 1 := by
    change (10 + carry (witnessColumns x c u) 6) / 10 = 1
    omega
  exact ⟨h1,h2,h4,h5,h6,h7⟩

theorem witness_successor (x c u : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (hu : u < 10) :
    carry (witnessColumns x c u) 7 = 1 ∧
    nextWidth (witnessColumns x c u) 7 = 8 ∧
    nextColumns (witnessColumns x c u) 7 0 = 1 ∧
    nextColumns (witnessColumns x c u) 7 1 = scalarFirst x c ∧
    nextColumns (witnessColumns x c u) 7 2 = scalarSecond x c u := by
  rcases witness_carries x c u hx hc hu with ⟨hc1,hc2,_hc4,hc5,hc6,hc7⟩
  have hy := witness_y_properties x c u hx hc hu
  have hhigh : (x + c) / 10 ≤ 1 := by omega
  have hd0 : extended (witnessColumns x c u) 7 0 = 0 := by
    change (10 + 0) % 10 = (0 : Nat)
    decide
  have hd1 : extended (witnessColumns x c u) 7 1 = (x + 1) % 10 := by
    change (x + carry (witnessColumns x c u) 1) % 10 = (x + 1) % 10
    rw [hc1]
  have hd2 : extended (witnessColumns x c u) 7 2 = u := by
    change (witnessY x c u + carry (witnessColumns x c u) 2) % 10 = u
    rw [hc2]
    exact hy.2.1
  have hd5 : extended (witnessColumns x c u) 7 5 = (x + c) % 10 := by
    change (x + carry (witnessColumns x c u) 5) % 10 = (x + c) % 10
    rw [hc5]
  have hd6 : extended (witnessColumns x c u) 7 6 = (x + c) / 10 := by
    change (10 + carry (witnessColumns x c u) 6) % 10 = (x + c) / 10
    rw [hc6]
    omega
  have hd7 : extended (witnessColumns x c u) 7 7 = 1 := by
    change carry (witnessColumns x c u) 7 = 1
    exact hc7
  refine ⟨hc7, ?_, ?_, ?_, ?_⟩
  · simp only [nextWidth, hc7, Nat.one_ne_zero, if_false]
  · simp only [nextColumns, hc7, Nat.one_ne_zero, if_false]
    change extended (witnessColumns x c u) 7 0 +
      extended (witnessColumns x c u) 7 7 = 1
    rw [hd0, hd7]
  · simp only [nextColumns, hc7, Nat.one_ne_zero, if_false]
    change extended (witnessColumns x c u) 7 1 +
      extended (witnessColumns x c u) 7 6 = scalarFirst x c
    simp only [scalarFirst, hd1, hd6]
  · simp only [nextColumns, hc7, Nat.one_ne_zero, if_false]
    change extended (witnessColumns x c u) 7 2 +
      extended (witnessColumns x c u) 7 5 = scalarSecond x c u
    simp only [scalarSecond, hd2, hd5]

theorem scalar_numeric_witness (x c u : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) (hu : u < 10) :
    ∃ n d e, 0 < n ∧ Canonical n d 7 ∧ Canonical (step n) e 8 ∧
      columnSum e 8 0 = 1 ∧ columnSum e 8 1 = scalarFirst x c ∧
      columnSum e 8 2 = scalarSecond x c u := by
  have ha := witness_admissible x c u hx hc hu
  obtain ⟨n,d,hn,hd,hrep⟩ :=
    valid_word_realizable (witnessColumns x c u) 7
      ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨e,he,hout⟩ := representation_next n d (witnessColumns x c u) 7 hd hrep
  rcases witness_successor x c u hx hc hu with ⟨_hg,hw,h0,h1,h2⟩
  rw [hw] at he hout
  refine ⟨n,d,e,hn,hd,he,?_,?_,?_⟩
  · exact (hout 0 (by decide)).trans h0
  · exact (hout 1 (by decide)).trans h1
  · exact (hout 2 (by decide)).trans h2

#print axioms witness_y_properties
#print axioms witness_admissible
#print axioms witness_carries
#print axioms witness_successor
#print axioms scalar_numeric_witness
end P196.Direct196Nongrowth.OuterOneSupport
