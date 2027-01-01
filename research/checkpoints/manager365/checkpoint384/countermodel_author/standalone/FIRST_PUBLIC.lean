import P196.Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel

set_option autoImplicit false
set_option Elab.async false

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
