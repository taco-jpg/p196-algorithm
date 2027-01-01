import P196.Direct196Nongrowth.ThreeEntryIncomingAdjacent

set_option autoImplicit false
set_option Elab.async false

namespace Direct196Nongrowth.ThreeEntryIncomingAdjacent.PublicAudit

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction
open Direct196Nongrowth.IncomingEntryFrontier

example (W L : Nat) (q r : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell W L q r i ↔
    (r i + 10 * (carry q (i + 1) + carry q (W - i + 1)) =
    q i + q (i - 1) + carry q i + carry q (W - i) ∧
  carry q i = (q (i - 1) + carry q (i - 1)) / 10 ∧
  carry q (W - i) = (q i + carry q (W - 1 - i)) / 10 ∧
  carry q (i + 1) = (q i + carry q i) / 10 ∧
  carry q (W - i + 1) = (q (i - 1) + carry q (W - i)) / 10 ∧
  carry q i ≤ 1 ∧ carry q (W - i) ≤ 1 ∧
  carry q (i + 1) ≤ 1 ∧ carry q (W - i + 1) ≤ 1 ∧ i < L) := by
  exact Iff.rfl

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPhysicalCell

example (W : Nat) (q : Nat → Nat) (i : Nat) :
    Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions W q i ↔
    ((q (i - 1) + q i + carry q i + carry q (W - i)) % 5 ≠ 3 ∧
  (q (i - 1) ≤ 8 → q i ≤ 8 →
    (q (i - 1) + q i) % 5 ≠ 3) ∧
  (q (i - 1) ≤ 8 → 10 ≤ q i →
    (q (i - 1) + q i) % 5 ≠ 2) ∧
  (10 ≤ q (i - 1) → q i ≤ 8 →
    (q (i - 1) + q i) % 5 ≠ 2) ∧
  (10 ≤ q (i - 1) → 10 ≤ q i →
    (q (i - 1) + q i) % 5 ≠ 1) ∧
  (q (i - 1) = 9 → q i = 9 →
    1 ≤ carry q i + carry q (W - i))) := by
  exact Iff.rfl

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingPairRestrictions

example (W L : Nat) (g e : Nat → Nat) :
    Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData W L g e ↔
    (let q := columnSum g W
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
    IncomingPhysicalCell W L q r i ∧ IncomingPairRestrictions W q i)) := by
  exact Iff.rfl

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentData

example
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t - 3)) g W)
    (growing : carry (columnSum g W) W = 1) :
    IncomingEntryProfiledRun t L 3 W d e g ∧
      IncomingAdjacentData W L g e := by
  exact Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent t L W d e g old canonical growing

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.same_selected_three_incoming_adjacent

example
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t - 3)) g W)
    (growing : carry (columnSum g W) W = 1)
    (i : Nat) (positive : 0 < i) (room : i < W)
    (left : columnSum g W (i - 1) ≤ 8)
    (right : columnSum g W i ≤ 8)
    (bad : (columnSum g W (i - 1) + columnSum g W i) % 5 = 3) :
    False := by
  exact Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_low_low_family_impossible t L W d e g old canonical growing i positive room left right bad

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_low_low_family_impossible
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_low_low_family_impossible

example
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
  exact Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_mixed_family_impossible t L W d e g old canonical growing i positive room mixed bad

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_mixed_family_impossible
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_mixed_family_impossible

example
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t - 3)) g W)
    (growing : carry (columnSum g W) W = 1)
    (i : Nat) (positive : 0 < i) (room : i < W)
    (left : 10 ≤ columnSum g W (i - 1))
    (right : 10 ≤ columnSum g W i)
    (bad : (columnSum g W (i - 1) + columnSum g W i) % 5 = 1) :
    False := by
  exact Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_high_high_family_impossible t L W d e g old canonical growing i positive room left right bad

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_high_high_family_impossible
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_high_high_family_impossible

example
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
  exact Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_nine_nine_zero_impossible t L W d e g old canonical growing i positive room left right zero

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_nine_nine_zero_impossible
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.three_incoming_nine_nine_zero_impossible

example (t L k W : Nat) (d e g : Nat → Nat) :
    Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun t L k W d e g ↔
    (IncomingEntryProfiledRun t L k W d e g ∧
    (k = 3 → IncomingAdjacentData W L g e)) := by
  exact Iff.rfl

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentProfiledRun

example (t L : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases t L d ↔
    ((carry (columnSum d L) L = 1 ∧
    (NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  (carry (columnSum d L) L = 0 ∧
    (∀ i, i < L → columnSum d L i ≤ 9) ∧
    ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
      1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
      carry (columnSum g W) W = 1 ∧
      (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
      IncomingAdjacentProfiledRun t L k W d e g)) := by
  exact Iff.rfl

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.IncomingAdjacentCases

example
    (t L : Nat) (d : Nat → Nat)
    (time : 110 ≤ t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (palindrome : Palindrome (orbit 196 (t + 1))) :
    IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d := by
  exact Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases t L d time canonical minimal palindrome

#check Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases
#print axioms Direct196Nongrowth.ThreeEntryIncomingAdjacent.first_hit_incoming_adjacent_cases

end Direct196Nongrowth.ThreeEntryIncomingAdjacent.PublicAudit

/- Exact directly used owner contracts; no inherited audit concatenation. -/

namespace Lychrel196.ThreeEntryIncomingUsedAudit0



example (n : Nat) : Nat → Nat := by
  exact Lychrel196.orbit n

#check Lychrel196.orbit
#print axioms Lychrel196.orbit

end Lychrel196.ThreeEntryIncomingUsedAudit0

namespace Lychrel196.ThreeEntryIncomingUsedAudit1



example (n : Nat) :
    Lychrel196.Palindrome n ↔
    (reverse10 n = n) := by
  exact Iff.rfl

#check Lychrel196.Palindrome
#print axioms Lychrel196.Palindrome

end Lychrel196.ThreeEntryIncomingUsedAudit1

namespace DecimalDigits.ThreeEntryIncomingUsedAudit2



example (n : Nat) (d : Nat → Nat) (L : Nat) :
    DecimalDigits.Canonical n d L ↔
    (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := by
  exact Iff.rfl

#check DecimalDigits.Canonical
#print axioms DecimalDigits.Canonical

end DecimalDigits.ThreeEntryIncomingUsedAudit2

namespace DecimalDigits.ThreeEntryIncomingUsedAudit3



example (d : Nat → Nat) : Nat → Nat := by
  exact DecimalDigits.value d

#check DecimalDigits.value
#print axioms DecimalDigits.value

end DecimalDigits.ThreeEntryIncomingUsedAudit3

namespace DecimalDigits.ThreeEntryIncomingUsedAudit4



example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.reflected d L i =
    (d (L - 1 - i)) := by
  exact rfl

#check DecimalDigits.reflected
#print axioms DecimalDigits.reflected

end DecimalDigits.ThreeEntryIncomingUsedAudit4

namespace DecimalDigits.ThreeEntryIncomingUsedAudit5



example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.columnSum d L i =
    (d i + reflected d L i) := by
  exact rfl

#check DecimalDigits.columnSum
#print axioms DecimalDigits.columnSum

end DecimalDigits.ThreeEntryIncomingUsedAudit5

namespace DecimalDigits.ThreeEntryIncomingUsedAudit6



example (q : Nat → Nat) : Nat → Nat := by
  exact DecimalDigits.carry q

#check DecimalDigits.carry
#print axioms DecimalDigits.carry

end DecimalDigits.ThreeEntryIncomingUsedAudit6

namespace DecimalDigits.ThreeEntryIncomingUsedAudit7



example (q : Nat → Nat) (i : Nat) :
    DecimalDigits.output q i =
    ((q i + carry q i) % 10) := by
  exact rfl

#check DecimalDigits.output
#print axioms DecimalDigits.output

end DecimalDigits.ThreeEntryIncomingUsedAudit7

namespace DecimalDigits.ThreeEntryIncomingUsedAudit8



example (q : Nat → Nat) (L i : Nat) :
    DecimalDigits.extended q L i =
    (if i < L then output q i else carry q L) := by
  exact rfl

#check DecimalDigits.extended
#print axioms DecimalDigits.extended

end DecimalDigits.ThreeEntryIncomingUsedAudit8

namespace FoldedDecimal.ThreeEntryIncomingUsedAudit9

open DecimalDigits

example (L : Nat) (q : Nat → Nat) :
    FoldedDecimal.Admissible L q ↔
    (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := by
  exact Iff.rfl

#check FoldedDecimal.Admissible
#print axioms FoldedDecimal.Admissible

end FoldedDecimal.ThreeEntryIncomingUsedAudit9

namespace FoldedDecimal.ThreeEntryIncomingUsedAudit10

open DecimalDigits

example (q : Nat → Nat) (L : Nat) (i : Nat) :
    FoldedDecimal.nextColumns q L i =
    (if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i) := by
  exact rfl

#check FoldedDecimal.nextColumns
#print axioms FoldedDecimal.nextColumns

end FoldedDecimal.ThreeEntryIncomingUsedAudit10

namespace FoldedDecimal.ThreeEntryIncomingUsedAudit11

open DecimalDigits

example (q : Nat → Nat) (L : Nat) :
    FoldedDecimal.nextWidth q L =
    (if carry q L = 0 then L else L + 1) := by
  exact rfl

#check FoldedDecimal.nextWidth
#print axioms FoldedDecimal.nextWidth

end FoldedDecimal.ThreeEntryIncomingUsedAudit11

namespace OverflowCarryNormalization.ThreeEntryIncomingUsedAudit12

open DecimalDigits FoldedDecimal Lychrel196

example (q : Nat → Nat) (L : Nat) : Nat → Nat × (Nat → Nat) := by
  exact OverflowCarryNormalization.iterPairs q L

#check OverflowCarryNormalization.iterPairs
#print axioms OverflowCarryNormalization.iterPairs

end OverflowCarryNormalization.ThreeEntryIncomingUsedAudit12

namespace DecimalDigits.ThreeEntryIncomingUsedAudit13



example (q : Nat → Nat) (i : Nat) :
    output q i + 10 * carry q (i + 1) = q i + carry q i := by
  exact DecimalDigits.column_equation q i

#check DecimalDigits.column_equation
#print axioms DecimalDigits.column_equation

end DecimalDigits.ThreeEntryIncomingUsedAudit13

namespace DecimalDigits.ThreeEntryIncomingUsedAudit14



example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 := by
  exact DecimalDigits.carry_bounded q L hq

#check DecimalDigits.carry_bounded
#print axioms DecimalDigits.carry_bounded

end DecimalDigits.ThreeEntryIncomingUsedAudit14

namespace FoldedDecimal.ThreeEntryIncomingUsedAudit15

open DecimalDigits

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by
  exact FoldedDecimal.folded_carry_transition q L i hi hs

#check FoldedDecimal.folded_carry_transition
#print axioms FoldedDecimal.folded_carry_transition

end FoldedDecimal.ThreeEntryIncomingUsedAudit15

namespace FoldedDecimal.ThreeEntryIncomingUsedAudit16

open DecimalDigits

example (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hc : carry q L = 1) :
    nextColumns q L 0 + 10 * carry q 1 = q 0 + 1 := by
  exact FoldedDecimal.next_column_overflow_outer q L hL hc

#check FoldedDecimal.next_column_overflow_outer
#print axioms FoldedDecimal.next_column_overflow_outer

end FoldedDecimal.ThreeEntryIncomingUsedAudit16

namespace FoldedDecimal.ThreeEntryIncomingUsedAudit17

open DecimalDigits

example (q : Nat → Nat) (L i : Nat)
    (hi0 : 0 < i) (hi : i < L)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =
      q i + q (i - 1) + carry q i + carry q (L - i) := by
  exact FoldedDecimal.next_column_overflow_interior q L i hi0 hi hs hc

#check FoldedDecimal.next_column_overflow_interior
#print axioms FoldedDecimal.next_column_overflow_interior

end FoldedDecimal.ThreeEntryIncomingUsedAudit17

namespace NormalizationBridge.ThreeEntryIncomingUsedAudit18

open DecimalDigits FoldedDecimal OverflowNormalizationCertificate

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) := by
  exact NormalizationBridge.canonical_admissible n d L hc

#check NormalizationBridge.canonical_admissible
#print axioms NormalizationBridge.canonical_admissible

end NormalizationBridge.ThreeEntryIncomingUsedAudit18

namespace Direct196Nongrowth.GlobalFrontier.ThreeEntryIncomingUsedAudit19

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open OverflowCarryNormalization CarryHistory
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.LastGrowthWindow

example (t L k : Nat) (d e : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) :
    1 ≤ k := by
  exact record.positive

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) :
    Canonical (orbit 196 (t - k + 1)) e L := by
  exact record.start

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) :
    ∀ j, j ≤ k → (iterPairs (columnSum e L) L j).1 = L := by
  exact record.width

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) :
    ∀ j, j ≤ k → ∃ f,
    Canonical (orbit 196 (t - k + 1 + j)) f L ∧
    ∀ i, i < L → columnSum f L i = (iterPairs (columnSum e L) L j).2 i := by
  exact record.actual

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) :
    ∀ j, j < k → carry (iterPairs (columnSum e L) L j).2 L = 0 := by
  exact record.zero

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.GlobalFrontier.NongrowthRun t L k d e) :
    ∀ i, i < L →
    (iterPairs (columnSum e L) L (k - 1)).2 i = columnSum d L i := by
  exact record.final_columns

#check Direct196Nongrowth.GlobalFrontier.NongrowthRun
#print axioms Direct196Nongrowth.GlobalFrontier.NongrowthRun

end Direct196Nongrowth.GlobalFrontier.ThreeEntryIncomingUsedAudit19

namespace Direct196Nongrowth.ProfiledFrontier.ThreeEntryIncomingUsedAudit20

open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier

example (L : Nat) (e : Nat → Nat) :
    Direct196Nongrowth.ProfiledFrontier.ThreeProfile L e ↔
    (∀ i, i < L →
    DoubleLowGuard (columnSum e L i)
      (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))
      (carry (nextColumns (columnSum e L) L) i +
        carry (nextColumns (columnSum e L) L) (L - 1 - i)) ∧
    TwoSourceGuard (columnSum e L i)
      (carry (columnSum e L) i) (carry (columnSum e L) (L - 1 - i)) ∧
    columnSum e L i ≠ 3 ∧ columnSum e L i ≠ 8 ∧
    columnSum e L i ≠ 13 ∧ columnSum e L i ≠ 18) := by
  exact Iff.rfl

#check Direct196Nongrowth.ProfiledFrontier.ThreeProfile
#print axioms Direct196Nongrowth.ProfiledFrontier.ThreeProfile

end Direct196Nongrowth.ProfiledFrontier.ThreeEntryIncomingUsedAudit20

namespace Direct196Nongrowth.ProfiledFrontier.ThreeEntryIncomingUsedAudit21

open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier

example (t L k : Nat) (d e : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e) :
    NongrowthRun t L k d e := by
  exact record.run

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e) :
    ∀ j, j < k - 1 →
    ∃ i, i < L ∧ 10 ≤ (iterPairs (columnSum e L) L j).2 i := by
  exact record.earlier_high

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e) :
    ∀ i, i < L →
    (iterPairs (columnSum e L) L (k - 1)).2 i ≤ 9 := by
  exact record.final_low

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e) :
    k = 2 → TwoProfile L e := by
  exact record.two

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.ProfiledFrontier.ProfiledRun t L k d e) :
    k = 3 → ThreeProfile L e := by
  exact record.three

#check Direct196Nongrowth.ProfiledFrontier.ProfiledRun
#print axioms Direct196Nongrowth.ProfiledFrontier.ProfiledRun

end Direct196Nongrowth.ProfiledFrontier.ThreeEntryIncomingUsedAudit21

namespace Direct196Nongrowth.FullProfiledFrontier.ThreeEntryIncomingUsedAudit22

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier

example (k L : Nat) (e : Nat → Nat) :
    Direct196Nongrowth.FullProfiledFrontier.TerminalGuard k L e ↔
    (match k with
  | 1 => ∀ i, i < L → columnSum e L i ≤ 9
  | 2 => ∀ i, i < L → LowGuard (columnSum e L i)
      (carry (columnSum e L) i) (carry (columnSum e L) (L - 1 - i))
  | 3 => ∀ i, i < L → DoubleLowGuard (columnSum e L i)
      (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))
      (carry (nextColumns (columnSum e L) L) i +
        carry (nextColumns (columnSum e L) L) (L - 1 - i))
  | 4 => ∀ i, i < L → TripleLowGuard (columnSum e L i)
      (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i))
      (carry (nextColumns (columnSum e L) L) i +
        carry (nextColumns (columnSum e L) L) (L - 1 - i))
      (carry (nextColumns (nextColumns (columnSum e L) L) L) i +
        carry (nextColumns (nextColumns (columnSum e L) L) L) (L - 1 - i))
  | _ => False) := by
  exact Iff.rfl

#check Direct196Nongrowth.FullProfiledFrontier.TerminalGuard
#print axioms Direct196Nongrowth.FullProfiledFrontier.TerminalGuard

end Direct196Nongrowth.FullProfiledFrontier.ThreeEntryIncomingUsedAudit22

namespace Direct196Nongrowth.FullProfiledFrontier.ThreeEntryIncomingUsedAudit23

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.ProfiledFrontier

example (t L k : Nat) (d e : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun t L k d e

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun t L k d e) :
    ProfiledRun t L k d e := by
  exact record.profiled

example (t L k : Nat) (d e : Nat → Nat) (record : Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun t L k d e) :
    TerminalGuard k L e := by
  exact record.terminal_guard

#check Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun
#print axioms Direct196Nongrowth.FullProfiledFrontier.FullProfiledRun

end Direct196Nongrowth.FullProfiledFrontier.ThreeEntryIncomingUsedAudit23

namespace Direct196Nongrowth.EntryFrontier.ThreeEntryIncomingUsedAudit24

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection Direct196Overflow
open Direct196Nongrowth.FirstHitReduction Direct196Nongrowth.GlobalFrontier
open Direct196Nongrowth.FullProfiledFrontier

example (t L k W : Nat) (d e g : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g

example (t L k W : Nat) (d e g : Nat → Nat) (record : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) :
    FullProfiledRun t L k d e := by
  exact record.full

example (t L k W : Nat) (d e g : Nat → Nat) (record : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) :
    W + 1 = L := by
  exact record.incoming_width

example (t L k W : Nat) (d e g : Nat → Nat) (record : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) :
    ∀ i, i < L →
    nextColumns (columnSum g W) W i = columnSum e L i := by
  exact record.incoming_columns

example (t L k W : Nat) (d e g : Nat → Nat) (record : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) :
    k = 2 →
    Direct196History100.SourceGuard (columnSum g W) W ∧
    (10 ≤ columnSum g W 0 ∧ columnSum g W 0 ≤ 13) ∧
    ∀ i, 0 < i → i < W → Direct196History100.AllowedPair
      (columnSum g W (i - 1)) (columnSum g W i) := by
  exact record.two_source

example (t L k W : Nat) (d e g : Nat → Nat) (record : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) :
    k = 4 → columnSum e L 0 = 1 ∧ columnSum g W 0 = 10 := by
  exact record.four_outer

example (t L k W : Nat) (d e g : Nat → Nat) (record : Direct196Nongrowth.EntryFrontier.EntryProfiledRun t L k W d e g) :
    k = 4 → columnSum e L 1 = 0 → columnSum e L 3 = 0 →
    columnSum g W 0 = 10 ∧ columnSum g W 1 = 9 ∧
    columnSum g W 2 = 0 ∧ columnSum g W 3 = 0 ∧ columnSum e L 2 = 10 := by
  exact record.four_gap

#check Direct196Nongrowth.EntryFrontier.EntryProfiledRun
#print axioms Direct196Nongrowth.EntryFrontier.EntryProfiledRun

end Direct196Nongrowth.EntryFrontier.ThreeEntryIncomingUsedAudit24

namespace Direct196Nongrowth.StrongEntryFrontier.ThreeEntryIncomingUsedAudit25

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction

example (t L k W : Nat) (d e g : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun t L k W d e g

example (t L k W : Nat) (d e g : Nat → Nat) (record : Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun t L k W d e g) :
    EntryFrontier.EntryProfiledRun t L k W d e g := by
  exact record.entry

example (t L k W : Nat) (d e g : Nat → Nat) (record : Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun t L k W d e g) :
    k = 4 → FourEntryStrong.StrongFourFirstHit t L W d e g := by
  exact record.four

#check Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun
#print axioms Direct196Nongrowth.StrongEntryFrontier.StrongEntryProfiledRun

end Direct196Nongrowth.StrongEntryFrontier.ThreeEntryIncomingUsedAudit25

namespace Direct196Nongrowth.IncomingEntryFrontier.ThreeEntryIncomingUsedAudit26

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction

example (t L k W : Nat) (d e g : Nat → Nat) : Prop := by
  exact Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun t L k W d e g

example (t L k W : Nat) (d e g : Nat → Nat) (record : Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun t L k W d e g) :
    StrongEntryFrontier.StrongEntryProfiledRun t L k W d e g := by
  exact record.strong

example (t L k W : Nat) (d e g : Nat → Nat) (record : Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun t L k W d e g) :
    k = 1 →
    ∃ (p : Nat → Nat) (K : Nat),
      Actual196OneGrowthFirstHitNineZeroExclusion.IncomingWithoutEighteenZeroZero
        t W L K g d p := by
  exact record.one

#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun
#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryProfiledRun

end Direct196Nongrowth.IncomingEntryFrontier.ThreeEntryIncomingUsedAudit26

namespace Direct196Nongrowth.IncomingEntryFrontier.ThreeEntryIncomingUsedAudit27

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction

example (t L : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch t L d ↔
    (carry (columnSum d L) L = 0 ∧
  (∀ i, i < L → columnSum d L i ≤ 9) ∧
  ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
    1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
    carry (columnSum g W) W = 1 ∧
    (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
    IncomingEntryProfiledRun t L k W d e g) := by
  exact Iff.rfl

#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch
#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryNongrowthBranch

end Direct196Nongrowth.IncomingEntryFrontier.ThreeEntryIncomingUsedAudit27

namespace Direct196Nongrowth.IncomingEntryFrontier.ThreeEntryIncomingUsedAudit28

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction

example (t L : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases t L d ↔
    ((carry (columnSum d L) L = 1 ∧
    (NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  IncomingEntryNongrowthBranch t L d) := by
  exact Iff.rfl

#check Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases
#print axioms Direct196Nongrowth.IncomingEntryFrontier.IncomingEntryCases

end Direct196Nongrowth.IncomingEntryFrontier.ThreeEntryIncomingUsedAudit28

namespace Direct196Nongrowth.IncomingEntryFrontier.ThreeEntryIncomingUsedAudit29

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FirstHitReduction

example
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    IncomingEntryCases t L d := by
  exact Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases t L d ht hcan hfirst hpal

#check Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases
#print axioms Direct196Nongrowth.IncomingEntryFrontier.first_hit_incoming_entry_cases

end Direct196Nongrowth.IncomingEntryFrontier.ThreeEntryIncomingUsedAudit29

namespace Direct196Nongrowth.ThreeEntryIncomingUsedAudit30



example (a s t : Nat) :
    Direct196Nongrowth.DoubleLowGuard a s t ↔
    (a % 5 = 0 ∨
  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨
  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨
  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))) := by
  exact Iff.rfl

#check Direct196Nongrowth.DoubleLowGuard
#print axioms Direct196Nongrowth.DoubleLowGuard

end Direct196Nongrowth.ThreeEntryIncomingUsedAudit30

namespace Direct196Nongrowth.ThreeEntryIncomingUsedAudit31



example (a s t : Nat)
    (hg : DoubleLowGuard a s t) : a % 5 ≠ 3 := by
  exact Direct196Nongrowth.double_guard_excludes_three a s t hg

#check Direct196Nongrowth.double_guard_excludes_three
#print axioms Direct196Nongrowth.double_guard_excludes_three

end Direct196Nongrowth.ThreeEntryIncomingUsedAudit31

