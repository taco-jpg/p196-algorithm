import P196.Direct196Nongrowth.IncomingEntryFrontier
import P196.Direct196Nongrowth.Double

/-!
All-width incoming restrictions for the SAME selected three-addition
first-hit segment. These are consequences of the true growing map and
the complete existing postgrowth guard. No column, carry, predecessor,
or first-hit witness is independently selected.

The adjacent families below constrain arbitrary physical positions of
the incoming row, rather than only its first three coefficients.
Coefficient 9 is never assigned a carry from its coefficient alone.
-/
namespace Direct196Nongrowth.ThreeEntryIncomingAdjacent

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.IncomingEntryFrontier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- All four ports are actual carries of one incoming row. The two
backward equations use the genuine shifted reflection at a growth. -/
def IncomingPhysicalCell (W L : Nat) (q r : Nat → Nat) (i : Nat) : Prop :=
  r i + 10 * (carry q (i + 1) + carry q (W - i + 1)) =
    q i + q (i - 1) + carry q i + carry q (W - i) ∧
  carry q i = (q (i - 1) + carry q (i - 1)) / 10 ∧
  carry q (W - i) = (q i + carry q (W - 1 - i)) / 10 ∧
  carry q (i + 1) = (q i + carry q i) / 10 ∧
  carry q (W - i + 1) = (q (i - 1) + carry q (W - i)) / 10 ∧
  carry q i ≤ 1 ∧ carry q (W - i) ≤ 1 ∧
  carry q (i + 1) ≤ 1 ∧ carry q (W - i + 1) ≤ 1 ∧ i < L

/-- A carry-aware restriction, followed by explicit low/low, mixed,
high/high and zero-inlet nine/nine forbidden families. The mixed
orientations are distinct; none of these implications fixes a carry at9. -/
def IncomingPairRestrictions (W : Nat) (q : Nat → Nat) (i : Nat) : Prop :=
  (q (i - 1) + q i + carry q i + carry q (W - i)) % 5 ≠ 3 ∧
  (q (i - 1) ≤ 8 → q i ≤ 8 →
    (q (i - 1) + q i) % 5 ≠ 3) ∧
  (q (i - 1) ≤ 8 → 10 ≤ q i →
    (q (i - 1) + q i) % 5 ≠ 2) ∧
  (10 ≤ q (i - 1) → q i ≤ 8 →
    (q (i - 1) + q i) % 5 ≠ 2) ∧
  (10 ≤ q (i - 1) → 10 ≤ q i →
    (q (i - 1) + q i) % 5 ≠ 1) ∧
  (q (i - 1) = 9 → q i = 9 →
    1 ≤ carry q i + carry q (W - i))

/-- Full input/output admissibility retains both true center conditions.
The complete map and guard include both ends. Interior restrictions
cover every 0<i<W, including a physical center whenever one is interior. -/
def IncomingAdjacentData (W L : Nat) (g e : Nat → Nat) : Prop :=
  let q := columnSum g W
  let r := columnSum e L
  Admissible W q ∧ Admissible L r ∧ W + 1 = L ∧
  (∀ i, i < L → nextColumns q W i = r i) ∧
  (r 0 + 10 * carry q 1 = q 0 + 1) ∧
  r W = r 0 ∧
  (∀ i, i < L →
    DoubleLowGuard (r i)
      (carry r i + carry r (L - 1 - i))
      (carry (nextColumns r L) i +
        carry (nextColumns r L) (L - 1 - i))) ∧
  (∀ i, 0 < i → i < W →
    IncomingPhysicalCell W L q r i ∧ IncomingPairRestrictions W q i)

private theorem incoming_interior_restrictions
    (W L : Nat) (q r : Nat → Nat)
    (admissible : Admissible W q)
    (width : W + 1 = L)
    (growing : carry q W = 1)
    (mapped : ∀ i, i < L → nextColumns q W i = r i)
    (guard : ∀ i, i < L →
      DoubleLowGuard (r i)
        (carry r i + carry r (L - 1 - i))
        (carry (nextColumns r L) i +
          carry (nextColumns r L) (L - 1 - i)))
    (i : Nat) (positive : 0 < i) (room : i < W) :
    IncomingPhysicalCell W L q r i ∧ IncomingPairRestrictions W q i := by
  have outputRoom : i < L := by omega
  have previousRoom : i - 1 < W := by omega
  have reflectedRoom : W - i < W := by omega
  have reflectedInnerRoom : W - 1 - i < W := by omega
  have bounds := admissible.2.2.1
  have symmetry := admissible.2.2.2.1
  have bits := carry_bounded q W bounds
  have previousBit := bits (i - 1) (by omega)
  have innerBit := bits (W - 1 - i) (by omega)
  have lowBit := bits i (by omega)
  have highBit := bits (W - i) (by omega)
  have lowOutBit := bits (i + 1) (by omega)
  have highOutBit := bits (W - i + 1) (by omega)
  have previousBound := bounds (i - 1) previousRoom
  have currentBound := bounds i room
  have previousIndex : i - 1 + 1 = i := by omega
  have reflectedIndex : W - 1 - (W - i) = i - 1 := by omega
  have reflectedSource := symmetry (W - i) reflectedRoom
  rw [reflectedIndex] at reflectedSource
  have lowIn : carry q i = (q (i - 1) + carry q (i - 1)) / 10 := by
    calc
      carry q i = carry q (i - 1 + 1) :=
        congrArg (carry q) previousIndex.symm
      _ = (q (i - 1) + carry q (i - 1)) / 10 := rfl
  have highIn : carry q (W - i) =
      (q i + carry q (W - 1 - i)) / 10 :=
    (folded_carry_transition q W i room symmetry).2
  have lowOut : carry q (i + 1) = (q i + carry q i) / 10 := rfl
  have highOut : carry q (W - i + 1) =
      (q (i - 1) + carry q (W - i)) / 10 := by
    simp only [carry, reflectedSource]
  have emission := next_column_overflow_interior q W i
    positive room symmetry growing
  rw [mapped i outputRoom] at emission
  have forbidden := double_guard_excludes_three
    (r i) (carry r i + carry r (L - 1 - i))
    (carry (nextColumns r L) i +
      carry (nextColumns r L) (L - 1 - i)) (guard i outputRoom)
  have residue :
      (q (i - 1) + q i + carry q i + carry q (W - i)) % 5 ≠ 3 := by
    intro bad
    have outputBad : r i % 5 = 3 := by omega
    exact forbidden outputBad
  have lowFromLow : q (i - 1) ≤ 8 → carry q i = 0 := by
    intro low
    omega
  have lowFromHigh : 10 ≤ q (i - 1) → carry q i = 1 := by
    intro high
    omega
  have highFromLow : q i ≤ 8 → carry q (W - i) = 0 := by
    intro low
    omega
  have highFromHigh : 10 ≤ q i → carry q (W - i) = 1 := by
    intro high
    omega
  refine ⟨⟨emission, lowIn, highIn, lowOut, highOut, lowBit, highBit,
    lowOutBit, highOutBit, outputRoom⟩, residue, ?_, ?_, ?_, ?_, ?_⟩
  · intro left right bad
    have l := lowFromLow left
    have h := highFromLow right
    omega
  · intro left right bad
    have l := lowFromLow left
    have h := highFromHigh right
    omega
  · intro left right bad
    have l := lowFromHigh left
    have h := highFromLow right
    omega
  · intro left right bad
    have l := lowFromHigh left
    have h := highFromHigh right
    omega
  · intro left right
    omega

/-- The original selected k=3 profile stays first. Its canonical incoming
row and exact growing map supply every premise of the spatial restriction. -/
theorem same_selected_three_incoming_adjacent
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t - 3)) g W)
    (growing : carry (columnSum g W) W = 1) :
    IncomingEntryProfiledRun t L 3 W d e g ∧
      IncomingAdjacentData W L g e := by
  have entry := old.strong.entry
  have admissibleQ := NormalizationBridge.canonical_admissible
    (orbit 196 (t - 3)) g W canonical
  have admissibleR := NormalizationBridge.canonical_admissible
    (orbit 196 (t - 3 + 1)) e L entry.full.profiled.run.start
  have width := entry.incoming_width
  have mapped := entry.incoming_columns
  have guard :
      ∀ i, i < L →
        DoubleLowGuard (columnSum e L i)
          (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))
          (carry (nextColumns (columnSum e L) L) i +
            carry (nextColumns (columnSum e L) L) (L - 1 - i)) := by
    intro i room
    exact (entry.full.profiled.three rfl i room).1
  have outer := next_column_overflow_outer
    (columnSum g W) W admissibleQ.1 growing
  rw [mapped 0 admissibleR.1] at outer
  have last : columnSum e L W = columnSum e L 0 := by
    have symmetric := admissibleR.2.2.2.1 0 admissibleR.1
    have endpoint : L - 1 - 0 = W := by omega
    rw [endpoint] at symmetric
    exact symmetric.symm
  refine ⟨old, admissibleQ, admissibleR, width, mapped, outer, last, guard, ?_⟩
  intro i positive room
  exact incoming_interior_restrictions W L (columnSum g W) (columnSum e L)
    admissibleQ width growing mapped guard i positive room

/-- On the SAME actual selected first-hit source, adjacent coefficients
at most8 cannot have sum congruent to3 modulo5. This removes, for example,
the physical pair4,4 at any interior position, not only at the prefix. -/
theorem three_incoming_low_low_family_impossible
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t - 3)) g W)
    (growing : carry (columnSum g W) W = 1)
    (i : Nat) (positive : 0 < i) (room : i < W)
    (left : columnSum g W (i - 1) ≤ 8)
    (right : columnSum g W i ≤ 8)
    (bad : (columnSum g W (i - 1) + columnSum g W i) % 5 = 3) :
    False := by
  have data := (same_selected_three_incoming_adjacent
    t L W d e g old canonical growing).2
  have cut := (data.2.2.2.2.2.2.2 i positive room).2
  exact cut.2.1 left right bad

/-- Both mixed orientations retain their genuine shifted carries.
This removes sums congruent to2, including2,10 and10,2. -/
theorem three_incoming_mixed_family_impossible
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t - 3)) g W)
    (growing : carry (columnSum g W) W = 1)
    (i : Nat) (positive : 0 < i) (room : i < W)
    (mixed :
      (columnSum g W (i - 1) ≤ 8 ∧ 10 ≤ columnSum g W i) ∨
      (10 ≤ columnSum g W (i - 1) ∧ columnSum g W i ≤ 8))
    (bad : (columnSum g W (i - 1) + columnSum g W i) % 5 = 2) :
    False := by
  have data := (same_selected_three_incoming_adjacent
    t L W d e g old canonical growing).2
  have cut := (data.2.2.2.2.2.2.2 i positive room).2
  rcases mixed with lowHigh | highLow
  · exact cut.2.2.1 lowHigh.1 lowHigh.2 bad
  · exact cut.2.2.2.1 highLow.1 highLow.2 bad

/-- Both incoming coefficients at least10 force the actual inlets1,1.
Their sum cannot be congruent to1, excluding10,11 and13,13. -/
theorem three_incoming_high_high_family_impossible
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t - 3)) g W)
    (growing : carry (columnSum g W) W = 1)
    (i : Nat) (positive : 0 < i) (room : i < W)
    (left : 10 ≤ columnSum g W (i - 1))
    (right : 10 ≤ columnSum g W i)
    (bad : (columnSum g W (i - 1) + columnSum g W i) % 5 = 1) :
    False := by
  have data := (same_selected_three_incoming_adjacent
    t L W d e g old canonical growing).2
  have cut := (data.2.2.2.2.2.2.2 i positive room).2
  exact cut.2.2.2.2.1 left right bad

/-- At9, the carry is not inferred from the coefficient. Only the
explicit joint zero-inlet9,9 configuration is excluded; all other
actual9 aliases remain subject to the complete original guard. -/
theorem three_incoming_nine_nine_zero_impossible
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t - 3)) g W)
    (growing : carry (columnSum g W) W = 1)
    (i : Nat) (positive : 0 < i) (room : i < W)
    (left : columnSum g W (i - 1) = 9)
    (right : columnSum g W i = 9)
    (zero : carry (columnSum g W) i +
      carry (columnSum g W) (W - i) = 0) :
    False := by
  have data := (same_selected_three_incoming_adjacent
    t L W d e g old canonical growing).2
  have cut := (data.2.2.2.2.2.2.2 i positive room).2
  have positiveInlets := cut.2.2.2.2.2 left right
  omega

/-- Original profile first, with only a conclusion guard for the SAME
k=3 source. No k=1,2,4 record is removed or replaced. -/
def IncomingAdjacentProfiledRun
    (t L k W : Nat) (d e g : Nat → Nat) : Prop :=
  IncomingEntryProfiledRun t L k W d e g ∧
    (k = 3 → IncomingAdjacentData W L g e)

/-- All original branches and selected actual witnesses remain literal.
The additional interior constraints do not assert an occurrence or
exclude the complete k=3 category. -/
def IncomingAdjacentCases (t L : Nat) (d : Nat → Nat) : Prop :=
  (carry (columnSum d L) L = 1 ∧
    (NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  (carry (columnSum d L) L = 0 ∧
    (∀ i, i < L → columnSum d L i ≤ 9) ∧
    ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
      1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
      carry (columnSum g W) W = 1 ∧
      (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
      IncomingAdjacentProfiledRun t L k W d e g)

/-- The exact original first-hit premises produce the complete old
frontier and its refinement. The old frontier is called once; each
selected k,g,W,e is reused unchanged, including the entire later-zero
corridor and all-column map. -/
theorem first_hit_incoming_adjacent_cases
    (t L : Nat) (d : Nat → Nat)
    (time : 110 ≤ t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (palindrome : Palindrome (orbit 196 (t + 1))) :
    IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d := by
  have parent := first_hit_incoming_entry_cases
    t L d time canonical minimal palindrome
  refine ⟨parent, ?_⟩
  rcases parent with overflow | nongrowing
  · exact Or.inl overflow
  · rcases nongrowing with
      ⟨zero, low, k, g, W, e, one, four, incoming, growing, later, old⟩
    refine Or.inr ⟨zero, low, k, g, W, e, one, four, incoming,
      growing, later, old, ?_⟩
    intro three
    subst k
    exact (same_selected_three_incoming_adjacent
      t L W d e g old incoming growing).2

#print axioms same_selected_three_incoming_adjacent
#print axioms three_incoming_low_low_family_impossible
#print axioms three_incoming_mixed_family_impossible
#print axioms three_incoming_high_high_family_impossible
#print axioms three_incoming_nine_nine_zero_impossible
#print axioms first_hit_incoming_adjacent_cases

end Direct196Nongrowth.ThreeEntryIncomingAdjacent
