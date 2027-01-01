import P196.Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel
import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore
import P196.Agent104P620Witness.ActualPrefix
import P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
import P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
import P196.Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
import P196.Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
import P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
import P196.Direct196History100.Criterion
import P196.Direct196Overflow.MaskPopulation
import P196.Direct196Nongrowth.TwoEntryOriginalStartSelectorImages
import P196.Direct196Nongrowth.TwoEntryFirstReturnActual

set_option autoImplicit false
set_option Elab.async false

/- Compact scope: own declarations plus the 51 explicitly retained direct/obstruction contracts.
No ancestor full-audit concatenation or compilation claim. -/

namespace DecimalDigits

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (n : Nat) (d : Nat → Nat) (L : Nat) :
    DecimalDigits.Canonical n d L ↔
    (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := by
  exact Iff.rfl

#print axioms DecimalDigits.Canonical

end DecimalDigits

namespace FoldedDecimal

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (L : Nat) (q : Nat → Nat) :
    FoldedDecimal.Admissible L q ↔
    (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := by
  exact Iff.rfl

#print axioms FoldedDecimal.Admissible

end FoldedDecimal

namespace DecimalDigits

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (q : Nat → Nat) :
    DecimalDigits.carry q 0 = 0 ∧
      ∀ i, DecimalDigits.carry q (i + 1) = (q i + DecimalDigits.carry q i) / 10 := by
  constructor
  · rfl
  · intro i
    rfl

#print axioms DecimalDigits.carry

end DecimalDigits

namespace DecimalDigits

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (q : Nat → Nat) (i : Nat) :
    DecimalDigits.output q i =
    ((q i + carry q i) % 10) := by
  exact rfl

#print axioms DecimalDigits.output

end DecimalDigits

namespace DecimalDigits

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (q : Nat → Nat) (L i : Nat) :
    DecimalDigits.extended q L i =
    (if i < L then output q i else carry q L) := by
  exact rfl

#print axioms DecimalDigits.extended

end DecimalDigits

namespace DecimalDigits

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.columnSum d L i =
    (d i + reflected d L i) := by
  exact rfl

#print axioms DecimalDigits.columnSum

end DecimalDigits

namespace DecimalDigits

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (d : Nat → Nat) (L : Nat) (i : Nat) :
    DecimalDigits.reflected d L i =
    (d (L - 1 - i)) := by
  exact rfl

#print axioms DecimalDigits.reflected

end DecimalDigits

namespace DecimalDigits

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (d : Nat → Nat) :
    DecimalDigits.value d 0 = 0 ∧
      ∀ L, DecimalDigits.value d (L + 1) =
        DecimalDigits.value d L + d L * 10 ^ L := by
  constructor
  · rfl
  · intro L
    rfl

#print axioms DecimalDigits.value

end DecimalDigits

namespace Lychrel196

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example :
    (∀ n acc, Lychrel196.reverseFuel 0 n acc = acc) ∧
    (∀ fuel n acc, Lychrel196.reverseFuel (fuel + 1) n acc =
      if n = 0 then acc else
        Lychrel196.reverseFuel fuel (n / 10) (10 * acc + n % 10)) := by
  constructor
  · intro n acc
    rfl
  · intro fuel n acc
    rfl

#print axioms Lychrel196.reverseFuel

end Lychrel196

namespace Lychrel196

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (n : Nat) :
    Lychrel196.reverse10 n =
    (reverseFuel n n 0) := by
  exact rfl

#print axioms Lychrel196.reverse10

end Lychrel196

namespace Lychrel196

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (n : Nat) :
    Lychrel196.step n =
    (n + reverse10 n) := by
  exact rfl

#print axioms Lychrel196.step

end Lychrel196

namespace Lychrel196

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (n : Nat) :
    Lychrel196.orbit n 0 = n ∧
      ∀ k, Lychrel196.orbit n (k + 1) =
        Lychrel196.step (Lychrel196.orbit n k) := by
  constructor
  · rfl
  · intro k
    rfl

#print axioms Lychrel196.orbit

end Lychrel196

namespace Lychrel196

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (n : Nat) :
    Lychrel196.Palindrome n ↔
    (reverse10 n = n) := by
  exact Iff.rfl

#print axioms Lychrel196.Palindrome

end Lychrel196

namespace DecimalMass

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (n : Nat) :
    DecimalMass.digitSum n =
      (if h : n = 0 then 0 else n % 10 + DecimalMass.digitSum (n / 10)) := by
  rw [DecimalMass.digitSum]

#print axioms DecimalMass.digitSum

end DecimalMass

namespace NormalizationBridge

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) := by
  exact NormalizationBridge.canonical_admissible n d L hc

#print axioms NormalizationBridge.canonical_admissible

end NormalizationBridge

namespace DecimalWidthGrowth

open Lychrel196
open DecimalDigits
open DecimalDigits FoldedDecimal
open DecimalDigits FoldedDecimal Lychrel196
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate
open OverflowNormalizationCertificate
open DecimalDigits FoldedDecimal OverflowNormalizationCertificate OverflowCarryNormalization
open NormalizationBridge NormalizationReach
open OverflowCarryNormalization NormalizationBridge NormalizationReach
open OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalDigits Lychrel196
open DecimalDigits FoldedDecimal DecimalMass
open DecimalDigits DecimalMass FoldedDecimal OverflowCarryNormalization
open DecimalMass DecimalDigits Lychrel196

example (K : Nat) :
    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧
      K+11 ≤ 4*W ∧ 2*W ≤ K+7 := by
  exact DecimalWidthGrowth.numeric196_width_bounds K

#print axioms DecimalWidthGrowth.numeric196_width_bounds

end DecimalWidthGrowth

namespace Direct196Nongrowth.KFourUnitFourPreviousImageCore

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge

example (w z : Nat → Nat) (K R : Nat)
    (width : nextWidth (columnSum w K) K = R)
    (columns : ∀ i, i < R → nextColumns (columnSum w K) K i = columnSum z R i)
    (carry_bounds : ∀ i, i ≤ K → carry (columnSum w K) i ≤ 1)
    (digits :
      (carry (columnSum w K) K = 0 ∧ R = K ∧
        ∀ i, i < K → output (columnSum w K) i = z i) ∨
      (carry (columnSum w K) K = 1 ∧ R = K + 1 ∧
        ∀ i, i < K + 1 → extended (columnSum w K) K i = z i)) :
    Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits w z K R := by
  exact ⟨width, columns, carry_bounds, digits⟩

#print axioms Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits

end Direct196Nongrowth.KFourUnitFourPreviousImageCore

namespace Direct196Nongrowth.KFourUnitFourPreviousImageCore

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge

example
    (n N K R : Nat) (w z : Nat → Nat)
    (hw : Canonical n w K) (hz : Canonical N z R) (hstep : step n = N) :
    SameIncomingDigits w z K R := by
  exact Direct196Nongrowth.KFourUnitFourPreviousImageCore.canonical_step_digits n N K R w z hw hz hstep

#print axioms Direct196Nongrowth.KFourUnitFourPreviousImageCore.canonical_step_digits

end Direct196Nongrowth.KFourUnitFourPreviousImageCore

namespace SevenColumnProjection

open DecimalDigits FoldedDecimal OverflowCarryNormalization

example (q : Nat → Nat) (k : Nat) :
    SevenColumnProjection.wordPrefix q k =
    (segment q 0 k) := by
  exact rfl

#print axioms SevenColumnProjection.wordPrefix

end SevenColumnProjection

namespace Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Surviving349 q K H ↔
    (H = K + 1 ∧ carry q 0 = 0 ∧ carry q K = 1 ∧
  q 0 = 12 ∧ carry q 1 = 1 ∧
  q 1 = 1 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0 ∧
  q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1 ∧
  (carry q (K - 3) = 0 ∨ carry q (K - 3) = 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Surviving349

end Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

namespace Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Output349Digits d H ↔
    (d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 7 ∧
  d (H - 1) = 1 ∧ d (H - 2) = 2 ∧ d (H - 3) = 2) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Output349Digits

end Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

namespace Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example :
    Agent124.Forward.Mem Agent124.FwdW3.fset [12,1,17] := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.retained_predecessor_word 

#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.retained_predecessor_word

end Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

namespace Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example (tau H : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Actual349Ancestry tau H d ↔
    (Canonical (orbit 196 tau) d H ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    Surviving349 (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    Output349Digits d H) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Actual349Ancestry

end Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.ThreeZeroNinePorts q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 0 ∧
  q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (K - 3) = 0) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.ThreeZeroNinePorts

end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example (q : Nat → Nat) (K H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenPorts q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 6 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 1 ∧
  q 2 = 18 ∧ carry q 3 = 1 ∧ carry q (K - 3) = 1) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenPorts

end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenDigits d H ↔
    (d 0 = 3 ∧ d 1 = 0 ∧ d 2 = 9 ∧
  d (H - 1) = 3 ∧ d (H - 2) = 0 ∧ d (H - 3) = 9) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenDigits

end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example (d : Nat → Nat) (H : Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.TwelveOneSeventeenDigits d H ↔
    (d 0 = 6 ∧ d 1 = 0 ∧ d 2 = 8 ∧
  d (H - 1) = 6 ∧ d (H - 2) = 1 ∧ d (H - 3) = 9) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.TwelveOneSeventeenDigits

end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example :
    Agent124.Forward.Mem Agent124.FwdW3.fset [6,0,18] ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset [3,0,9] := by
  exact Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.retained_further_words 

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.retained_further_words

end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example (tau H : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual12117Ancestry tau H d ↔
    (Canonical (orbit 196 tau) d H ∧
  wordPrefix (columnSum d H) 3 = [12,1,17] ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    SixZeroEighteenPorts (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    TwelveOneSeventeenDigits d H ∧
    ∃ v J, Canonical (orbit 196 (tau - 2)) v J ∧
      step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) ∧
      SameIncomingDigits v w J K ∧
      ThreeZeroNinePorts (columnSum v J) J K ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v J) 3) ∧
      SixZeroEighteenDigits w K) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual12117Ancestry

end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

example (tau H : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual349FurtherAncestry tau H d ↔
    (Canonical (orbit 196 tau) d H ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    Surviving349 (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    Output349Digits d H ∧ Actual12117Ancestry (tau - 1) K w) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual349FurtherAncestry

end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

namespace Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example (H P : Nat) (h p g : Nat → Nat) (growing : Bool) :
    Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.SameGuardContext H P h p g growing ↔
    (3 ≤ H ∧ Admissible H h ∧ Admissible P p ∧ Admissible P g ∧
  P = H + (if growing then 1 else 0) ∧
  carry h H = (if growing then 1 else 0) ∧
  h 0 = (if growing then 15 else 3) ∧
  (growing = false → carry h (H - 1) = 0) ∧
  (∀ i, i < P → nextColumns h H i = p i) ∧
  carry p P = 0 ∧ p 0 = 6 ∧ carry p (P - 1) = 1 ∧
  (∀ i, i < P → nextColumns p P i = g i) ∧
  carry g P = 1 ∧ g 0 = 13 ∧
  carry (nextColumns g P) (P + 1) = 0 ∧
  carry (nextColumns (nextColumns g P) (P + 1)) (P + 1) = 0 ∧
  Direct196History100.SourceGuard g P) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.SameGuardContext

end Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

namespace Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (u v w z : Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.SameGuardProjection H P h p g growing u v w z ↔
    (SameGuardContext H P h p g growing ∧
  u = carry h (H - 3) ∧ v = carry p (P - 3) ∧
  w = carry g (P - 3) ∧ z = carry (nextColumns g P) (P - 2) ∧
  PrefixRelation growing (h 1) (h 2) u v w z) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.SameGuardProjection

end Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

namespace Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example (growing : Bool) (x y u v w z : Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.Survives growing x y u v w z ↔
    ([y, u, v, w, z] ∈ survivingRows growing x) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.Survives

end Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

namespace Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example :
    PrefixRelation false 4 9 1 1 0 1 ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset [3, 4, 9] ∧
    Survives false 4 9 1 1 0 1 := by
  exact Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.nongrowing_partial_survivor 

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.nongrowing_partial_survivor

end Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

namespace Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hctx : SameGuardContext H P h p g growing)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix h 3)) :
    SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) ∧
    Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)) := by
  exact Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.same_guard_survives H P h p g growing hctx hmem

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility.same_guard_survives

end Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

namespace Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

example (H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.Next349GuardPorts H P h p g ↔
    (P = H ∧ h 3 ≤ 17 ∧ p 3 ≤ 15 ∧ g 3 ≤ 11 ∧
  ((carry g (P - 3) = 0 ∧
      carry (nextColumns g P) (P - 2) = 1 ∧ (g 3 ≤ 4 ∨ g 3 = 9)) ∨
    (carry g (P - 3) = 1 ∧
      carry (nextColumns g P) (P - 2) = 0 ∧ 9 ≤ g 3 ∧ g 3 ≤ 11))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.Next349GuardPorts

end Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

namespace Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hpr : SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (hH4 : 4 ≤ H)
    (hprefix : wordPrefix h 3 = [3,4,9])
    (hmax : h 3 ≤ 17)
    (hsurv : Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2))) :
    Next349GuardPorts H P h p g := by
  exact Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.next_guard_ports H P h p g growing hpr hH4 hprefix hmax hsurv

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn.next_guard_ports

end Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

namespace Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

example (P : Nat) (g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.FourthGuardCases P g ↔
    ((carry g (P - 3) = 0 ∧
    carry (nextColumns g P) (P - 2) = 1 ∧
    ((g 3 ≤ 4 ∧
      LowSource (g 4 % 10 + g 3 + carry g (P - 4)) ∧
      ((g 4 % 10 + g 3 + carry g (P - 4) = 4 ∨
        g 4 % 10 + g 3 + carry g (P - 4) = 14) →
        carry (nextColumns g P) (P - 4) = 0)) ∨
    (g 3 = 9 ∧ carry g (P - 4) = 0 ∧
      carry (nextColumns g P) (P - 3) = 1 ∧
      (g 4 ≤ 4 ∨
        (g 4 = 9 ∧ carry g (P - 5) = 0 ∧
          carry (nextColumns g P) (P - 4) = 1))))) ∨
  (carry g (P - 3) = 1 ∧
    carry (nextColumns g P) (P - 2) = 0 ∧
    9 ≤ g 3 ∧ g 3 ≤ 11 ∧
    ((carry g (P - 4) = 0 ∧ 10 ≤ g 3 ∧ g 4 ≤ 9 ∧
      (g 4 + g 3 ≤ 13 ∨ 18 ≤ g 4 + g 3)) ∨
     (carry g (P - 4) = 1 ∧ 9 ≤ g 4 ∧ g 4 ≤ 18 ∧
      (g 4 + g 3 ≤ 22 ∨ 27 ≤ g 4 + g 3))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.FourthGuardCases

end Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

namespace Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

example (H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Third349CarryCases H P h p g ↔
    (((h 3 = 9 ∨ h 3 = 14) ∧
    carry h (H - 4) = 1 ∧ carry p (P - 4) = 1 ∧ p 3 = 9 ∧ g 3 = 9) ∨
  (h 3 = 15 ∧ p 3 = 10 + carry h (H - 4) ∧
    g 3 = 2 * carry h (H - 4) + carry p (P - 4)) ∨
  (h 3 = 16 ∧ carry h (H - 4) = 0 ∧ carry p (P - 4) = 0 ∧
    p 3 = 12 ∧ g 3 = 4) ∨
  (h 3 = 17 ∧
    ((carry h (H - 4) = 0 ∧ carry p (P - 4) = 1 ∧ p 3 = 14 ∧ g 3 = 9) ∨
     (carry h (H - 4) = 1 ∧ p 3 = 15 ∧ g 3 = 10 + carry p (P - 4))))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Third349CarryCases

end Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

namespace Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

example (H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Next349FourthData H P h p g ↔
    (Next349GuardPorts H P h p g ∧
  Third349CarryCases H P h p g ∧
  5 ≤ H ∧
  carry h 4 = h 3 / 10 ∧
  carry p 4 = p 3 / 10 ∧
  carry g 4 = (g 3 + 1) / 10 ∧
  carry (nextColumns g P) 4 = nextColumns g P 3 / 10 ∧
  p 4 + 10 * (carry h 5 + carry h (H - 4)) =
    2 * h 4 + carry h 4 + carry h (H - 5) ∧
  g 4 + 10 * (carry p 5 + carry p (P - 4)) =
    2 * p 4 + carry p 4 + carry p (P - 5) ∧
  nextColumns g P 4 + 10 * (carry g 5 + carry g (P - 3)) =
    g 4 + g 3 + carry g 4 + carry g (P - 4) ∧
  carry h (H - 4) = (h 4 + carry h (H - 5)) / 10 ∧
  carry p (P - 4) = (p 4 + carry p (P - 5)) / 10 ∧
  carry g (P - 4) = (g 4 + carry g (P - 5)) / 10 ∧
  carry (nextColumns g P) (P - 3) =
    (nextColumns g P 4 + carry (nextColumns g P) (P - 4)) / 10 ∧
  LowGuard (nextColumns g P 4) (carry (nextColumns g P) 4)
    (carry (nextColumns g P) (P - 4)) ∧
  FourthGuardCases P g) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.Next349FourthData

end Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

namespace Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (hpr : SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (hH5 : 5 ≤ H)
    (hprefix : wordPrefix h 3 = [3,4,9])
    (hsurv : Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (hports : Next349GuardPorts H P h p g) :
    Next349FourthData H P h p g := by
  exact Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.next_guard_fourth H P h p g growing hpr hH5 hprefix hsurv hports

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn.next_guard_fourth

end Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

namespace Direct196History100

open Lychrel196 DecimalDigits FoldedDecimal Direct196Nongrowth

example (q : Nat → Nat) (L i : Nat) :
    Direct196History100.sourceCoefficient q L i =
    (if i = 0 ∨ i = L then q 0 % 10 + 1
  else mix (q (i - 1)) (q i) (carry q (i - 1)) (carry q (L - 1 - i))) := by
  exact rfl

#print axioms Direct196History100.sourceCoefficient

end Direct196History100

namespace Direct196History100

open Lychrel196 DecimalDigits FoldedDecimal Direct196Nongrowth

example (q : Nat → Nat) (L : Nat) :
    Direct196History100.SourceGuard q L ↔
    (∀ i, i < L + 1 → LowGuard (sourceCoefficient q L i)
    (carry (nextColumns q L) i) (carry (nextColumns q L) (L - i))) := by
  exact Iff.rfl

#print axioms Direct196History100.SourceGuard

end Direct196History100

namespace Direct196History100

open Lychrel196 DecimalDigits FoldedDecimal Direct196Nongrowth

example (n L : Nat) (d : Nat → Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 1)
    (hc1 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0) :
    Palindrome (orbit n 3) ↔ SourceGuard (columnSum d L) L := by
  exact Direct196History100.canonical_hundred_palindrome_iff_sourceGuard n L d hcan hc0 hc1 hc2

#print axioms Direct196History100.canonical_hundred_palindrome_iff_sourceGuard

end Direct196History100

namespace P196.Direct196Overflow.Population

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap NormalizationBridge
open DecimalMass P196.Direct196Overflow.CarryPartition

example (t : Nat) :
    P196.Direct196Overflow.Population.phase t =
    (if t%6=0 then 7 else if t%6=1 then 5 else if t%6=2 then 1 else
  if t%6=3 then 2 else if t%6=4 then 4 else 8) := by
  exact rfl

#print axioms P196.Direct196Overflow.Population.phase

end P196.Direct196Overflow.Population

namespace P196.Direct196Overflow.Population

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap NormalizationBridge
open DecimalMass P196.Direct196Overflow.CarryPartition

example (t : Nat) :
    digitSum (orbit 196 t) % 9 = phase t := by
  exact P196.Direct196Overflow.Population.orbit_mass_phase t

#print axioms P196.Direct196Overflow.Population.orbit_mass_phase

end P196.Direct196Overflow.Population

namespace Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryUniformNineBandStart
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineContext
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryFirstReturnActual

example (H P : Nat) (h p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.StartSelectorImages H P h p g ↔
    (Next349FourthData H P h p g ∧ P = H ∧
  wordPrefix p 3 = [6,9,9] ∧ wordPrefix g 3 = [13,9,9] ∧
  let r := nextColumns g P
  let z := nextColumns r (P + 1)
  carry r 3 = 0 ∧ carry r (P - 3) ≤ 1 ∧
  (carry g (P - 3) = 0 →
    wordPrefix r 3 = [4,3,9] ∧ wordPrefix z 3 = [8,7,9] ∧
    carry r (P - 2) = 1 ∧
    ((g 3 ≤ 4 ∧ r 3 = 10 + g 3 ∧ carry r 4 = 1 ∧
        z 3 = 2 * g 3 + carry r (P - 3) ∧ z 3 ≤ 9) ∨
     (g 3 = 9 ∧ r 3 = 9 ∧ carry r 4 = 0 ∧
        carry r (P - 3) = 1 ∧ z 3 = 9))) ∧
  (carry g (P - 3) = 1 →
    wordPrefix r 3 = [4,4,0] ∧ wordPrefix z 3 = [8,8,0] ∧
    carry r (P - 2) = 0 ∧ 9 ≤ g 3 ∧ g 3 ≤ 11 ∧
    r 3 + 9 = g 3 ∧ carry r 4 = 0 ∧
    z 3 + 18 = 2 * g 3 + carry r (P - 3) ∧ z 3 ≤ 5)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.StartSelectorImages

end Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

namespace Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryUniformNineBandStart
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineContext
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryFirstReturnActual

example
    (H P : Nat) (h p g : Nat → Nat) (growing : Bool)
    (projection : SameGuardProjection H P h p g growing
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (prefix : wordPrefix h 3 = [3,4,9])
    (survivors : Survives growing (h 1) (h 2)
      (carry h (H - 3)) (carry p (P - 3)) (carry g (P - 3))
      (carry (nextColumns g P) (P - 2)))
    (fourth : Next349FourthData H P h p g) :
    StartSelectorImages H P h p g := by
  exact Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.actual_start_selector_images H P h p g growing projection prefix survivors fourth

#print axioms Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.actual_start_selector_images

end Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

namespace Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryUniformNineBandStart
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineContext
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore
open Direct196Nongrowth.TwoEntryFirstReturnActual

example
(t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (((
    (
    (
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d
    ) ∧ Compatible349FurtherEntryCases t L d
    ) ∧ Compatible349GuardEntryCases t L d
    ) ∧ Compatible349FourthEntryCases t L d) ∧ Compatible349ReturnEntryCases t L d) ∧ Compatible349SelectorEntryCases t L d := by
  exact Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.first_hit_start_selector_images t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryOriginalStartSelectorImages.first_hit_start_selector_images

end Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

namespace Direct196Nongrowth.TwoEntryFirstReturnActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryUniformNineBandStart
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineContext
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore

example (tau W : Nat) (g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryFirstReturnActual.HeadThirteen349ReturnAncestry tau W g ↔
    (∃ p P h H,
      Canonical (orbit 196 (tau - 1)) p P ∧
      Canonical (orbit 196 (tau - 2)) h H ∧
      P = W ∧ carry (columnSum p P) P = 0 ∧
      columnSum p P 0 = 6 ∧ carry (columnSum p P) (P - 1) = 1 ∧
      SameIncomingDigits h p H P ∧ SameIncomingDigits p g P W ∧
      ((H = P ∧ carry (columnSum h H) H = 0 ∧
      columnSum h H 0 = 3 ∧ carry (columnSum h H) (H - 1) = 0 ∧
      p 0 = 3 ∧ p (P - 1) = 3) ∨
    (P = H + 1 ∧ carry (columnSum h H) H = 1 ∧
      columnSum h H 0 = 15 ∧ p 0 = 5 ∧ p (P - 1) = 1))
      ∧ 100 ≤ tau - 2 ∧ 3 ≤ H ∧
      ∃ growing : Bool,
        SameGuardProjection H P (columnSum h H) (columnSum p P) (columnSum g W)
          growing (carry (columnSum h H) (H - 3))
          (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
          (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
        Survives growing (columnSum h H 1) (columnSum h H 2)
          (carry (columnSum h H) (H - 3))
          (carry (columnSum p P) (P - 3)) (carry (columnSum g W) (W - 3))
          (carry (nextColumns (columnSum g W) W) (W - 2)) ∧
        (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349Ancestry (tau - 2) H h)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Actual349FurtherAncestry (tau - 2) H h)
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Next349GuardPorts H P (columnSum h H) (columnSum p P) (columnSum g W))
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          Next349FourthData H P (columnSum h H) (columnSum p P) (columnSum g W))
        ∧ (wordPrefix (columnSum h H) 3 = [3,4,9] →
          carry (columnSum g W) (W - 3) = 0 →
          columnSum g W 3 = 9 →
          SameActualReturnPacket tau H P W h p g)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryFirstReturnActual.HeadThirteen349ReturnAncestry

end Direct196Nongrowth.TwoEntryFirstReturnActual

namespace Direct196Nongrowth.TwoEntryFirstReturnActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardActual
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardActual
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryUniformNineBandStart
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineContext
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryFirstCarryReturnCore
open Direct196Nongrowth.TwoEntryPostReturnCarryCore

example
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ((
    (
    (
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d
    ) ∧ Compatible349FurtherEntryCases t L d
    ) ∧ Compatible349GuardEntryCases t L d
    ) ∧ Compatible349FourthEntryCases t L d) ∧ Compatible349ReturnEntryCases t L d := by
  exact Direct196Nongrowth.TwoEntryFirstReturnActual.first_hit_two_source_returns t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryFirstReturnActual.first_hit_two_source_returns

end Direct196Nongrowth.TwoEntryFirstReturnActual

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (j : Nat) :
    Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.exampleValue j =
    (match j with
  | 0 => 309650000003096500000030965000000309650000
  | 1 => 309706903003097069030030970690300309706903
  | 2 => 619314806006193148060061931480600619314806
  | 3 => 1227728722012277287220122772872201227728722
  | 4 => 3506005943035060059430350600594303506005943
  | 5 => 7001011996070010119960700101199607001011996
  | 6 => 13992113003139921130031399211300313992113003
  | 7 => 44023242934440232429344402324293444023242934
  | 8 => 87947474978879474749788794747497887947474978
  | _ => 0) := by
  exact rfl

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.exampleValue

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (j : Nat) :
    Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.exampleWidth j =
    (if j ≤ 2 then 42 else if j ≤ 5 then 43 else 44) := by
  exact rfl

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.exampleWidth

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (j i : Nat) :
    Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.exampleDigits j i =
    ((exampleValue j / 10 ^ i) % 10) := by
  exact rfl

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.exampleDigits

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (j : Nat) :
    Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.exampleColumns j =
    (columnSum (exampleDigits j) (exampleWidth j)) := by
  exact rfl

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.exampleColumns

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (clock : Nat) :
    Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.PhysicalWindow N W d clock ↔
    (110 ≤ clock + 7 ∧
  (∀ j, j ≤ 8 → Canonical (N j) (d j) (W j)) ∧
  (∀ j, j ≤ 8 → Admissible (W j) (columnSum (d j) (W j))) ∧
  (∀ j, j < 8 → step (N j) = N (j + 1)) ∧
  (∀ j, j < 8 → SameIncomingDigits (d j) (d (j + 1)) (W j) (W (j + 1))) ∧
  (∀ j, j < 8 → ¬ Palindrome (N j)) ∧ Palindrome (N 8) ∧
  (∀ j, j ≤ 8 →
    DecimalMass.digitSum (N j) % 9 =
      P196.Direct196Overflow.Population.phase (clock + j)) ∧
  (∀ j, j ≤ 8 → clock + j + 11 ≤ 4 * W j ∧ 2 * W j ≤ clock + j + 7)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.PhysicalWindow

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (W : Nat → Nat) (d : Nat → Nat → Nat) :
    Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.Finite349Images W d ↔
    (ThreeZeroNinePorts (columnSum (d 0) (W 0)) (W 0) (W 1) ∧
  SixZeroEighteenPorts (columnSum (d 1) (W 1)) (W 1) (W 2) ∧
  Surviving349 (columnSum (d 2) (W 2)) (W 2) (W 3) ∧
  SixZeroEighteenDigits (d 1) (W 1) ∧
  TwelveOneSeventeenDigits (d 2) (W 2) ∧
  Output349Digits (d 3) (W 3) ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset
    (wordPrefix (columnSum (d 0) (W 0)) 3) ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset
    (wordPrefix (columnSum (d 1) (W 1)) 3) ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset
    (wordPrefix (columnSum (d 2) (W 2)) 3)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.Finite349Images

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (N W : Nat → Nat) (d : Nat → Nat → Nat)
    (clock : Nat) :
    Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.LocalSelectorAntecedent N W d clock ↔
    (PhysicalWindow N W d clock ∧ Finite349Images W d ∧
  W 3 = W 4 ∧ W 4 = W 5 ∧
  SameGuardContext (W 3) (W 4)
    (columnSum (d 3) (W 3)) (columnSum (d 4) (W 4))
    (columnSum (d 5) (W 5)) false ∧
  wordPrefix (columnSum (d 3) (W 3)) 3 = [3, 4, 9] ∧
  Next349FourthData (W 3) (W 4)
    (columnSum (d 3) (W 3)) (columnSum (d 4) (W 4))
    (columnSum (d 5) (W 5))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.LocalSelectorAntecedent

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (N : Nat → Nat) (clock : Nat) :
    Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.Original196Completion N clock ↔
    (N 0 = orbit 196 clock ∧
  ∀ u, u < clock → ¬ Palindrome (orbit 196 u)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.Original196Completion

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (j : Nat) (hj : j ≤ 8) :
    Canonical (exampleValue j) (exampleDigits j) (exampleWidth j) := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_canonical j hj

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_canonical

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (j : Nat) (hj : j ≤ 8) :
    Admissible (exampleWidth j) (exampleColumns j) := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_admissible j hj

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_admissible

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (j : Nat) (hj : j < 8) :
    step (exampleValue j) = exampleValue (j + 1) := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_steps j hj

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_steps

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (j : Nat) :
    j ≤ 8 → orbit (exampleValue 0) j = exampleValue j := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_orbit j

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_orbit

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (j : Nat) (hj : j < 8) :
    SameIncomingDigits (exampleDigits j) (exampleDigits (j + 1))
      (exampleWidth j) (exampleWidth (j + 1)) := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_incoming j hj

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_incoming

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example :
    (∀ j, j < 8 → ¬ Palindrome (exampleValue j)) ∧
      Palindrome (exampleValue 8) := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_first_hit 

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_first_hit

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example (j : Nat) (hj : j ≤ 8) :
    DecimalMass.digitSum (exampleValue j) % 9 =
      P196.Direct196Overflow.Population.phase (111 + j) ∧
    111 + j + 11 ≤ 4 * exampleWidth j ∧
    2 * exampleWidth j ≤ 111 + j + 7 := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_phase_width j hj

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_phase_width

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example :
    PhysicalWindow exampleValue exampleWidth exampleDigits 111 := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_physical_window 

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_physical_window

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example :
    Finite349Images exampleWidth exampleDigits := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_finite_images 

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_finite_images

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example :
    Direct196History100.SourceGuard (exampleColumns 5) 43 := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_source_guard 

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_source_guard

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example :
    SameGuardContext 43 43 (exampleColumns 3)
      (exampleColumns 4) (exampleColumns 5) false := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_guard_context 

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_guard_context

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example :
    SameGuardProjection 43 43 (exampleColumns 3)
      (exampleColumns 4) (exampleColumns 5) false
      (carry (exampleColumns 3) 40) (carry (exampleColumns 4) 40)
      (carry (exampleColumns 5) 40)
      (carry (nextColumns (exampleColumns 5) 43) 41) ∧
    Survives false (exampleColumns 3 1) (exampleColumns 3 2)
      (carry (exampleColumns 3) 40) (carry (exampleColumns 4) 40)
      (carry (exampleColumns 5) 40)
      (carry (nextColumns (exampleColumns 5) 43) 41) ∧
    Next349FourthData 43 43 (exampleColumns 3)
      (exampleColumns 4) (exampleColumns 5) := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_guard_fourth 

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_guard_fourth

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example :
    LocalSelectorAntecedent exampleValue exampleWidth exampleDigits 111 := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_local_antecedent 

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_local_antecedent

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example :
    LocalSelectorAntecedent exampleValue exampleWidth exampleDigits 111 ∧
    StartSelectorImages 43 43 (exampleColumns 3)
      (exampleColumns 4) (exampleColumns 5) ∧
    carry (exampleColumns 5) 40 = 0 ∧ exampleColumns 5 3 = 2 := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_selector_countermodel 

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.example_selector_countermodel

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

namespace Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenNextGuardColumn
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

example :
    ¬ (∀ (N W : Nat → Nat) (d : Nat → Nat → Nat) (clock : Nat),
      LocalSelectorAntecedent N W d clock →
      carry (columnSum (d 5) (W 5)) (W 5 - 3) = 0 ∧
        columnSum (d 5) (W 5) 3 = 9) := by
  exact Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.local_antecedent_does_not_force_original_nine 

#print axioms Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel.local_antecedent_does_not_force_original_nine

end Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel
