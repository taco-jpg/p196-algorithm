import P196.Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

/-!
FULL imported audit. SOURCE_ONLY_UNCOMPILED.
Every public type and every complete predicate body is bound below.
-/
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (K H : Nat) :
    SixZeroEighteenPorts q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 6 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 1 ∧
  q 2 = 18 ∧ carry q 3 = 1 ∧ carry q (K - 3) = 1) := Iff.rfl

example (q : Nat → Nat) (K H : Nat) :
    ThreeZeroNinePorts q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 0 ∧
  q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (K - 3) = 0) := Iff.rfl

example (d : Nat → Nat) (H : Nat) :
    TwelveOneSeventeenDigits d H ↔
    (d 0 = 6 ∧ d 1 = 0 ∧ d 2 = 8 ∧
  d (H - 1) = 6 ∧ d (H - 2) = 1 ∧ d (H - 3) = 9) := Iff.rfl

example (d : Nat → Nat) (H : Nat) :
    SixZeroEighteenDigits d H ↔
    (d 0 = 3 ∧ d 1 = 0 ∧ d 2 = 9 ∧
  d (H - 1) = 3 ∧ d (H - 2) = 0 ∧ d (H - 3) = 9) := Iff.rfl

example (tau H : Nat) (d : Nat → Nat) :
    Actual12117Ancestry tau H d ↔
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
      SixZeroEighteenDigits w K) := Iff.rfl

example (tau H : Nat) (d : Nat → Nat) :
    Actual349FurtherAncestry tau H d ↔
    (Canonical (orbit 196 tau) d H ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    Surviving349 (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    Output349Digits d H ∧ Actual12117Ancestry (tau - 1) K w) := Iff.rfl

example
    (a b K H : Nat) (w d : Nat → Nat)
    (hw : Canonical a w K) (hd : Canonical b d H) (hstep : step a = b)
    (hK : 3 ≤ K)
    (h0 : columnSum d H 0 = 12)
    (h1 : columnSum d H 1 = 1)
    (h2 : columnSum d H 2 = 17) :
    SameIncomingDigits w d K H ∧ SixZeroEighteenPorts (columnSum w K) K H :=
  incoming_12117_ports a b K H w d hw hd hstep hK h0 h1 h2

example
    (a b K H : Nat) (w d : Nat → Nat)
    (hw : Canonical a w K) (hd : Canonical b d H) (hstep : step a = b)
    (hK : 3 ≤ K)
    (h0 : columnSum d H 0 = 6)
    (h1 : columnSum d H 1 = 0)
    (h2 : columnSum d H 2 = 18) :
    SameIncomingDigits w d K H ∧ ThreeZeroNinePorts (columnSum w K) K H :=
  incoming_6018_ports a b K H w d hw hd hstep hK h0 h1 h2

example :
    Agent124.Forward.Mem Agent124.FwdW3.fset [6,0,18] ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset [3,0,9] :=
  retained_further_words

example
    (K H : Nat) (w d : Nat → Nat) (hK : 3 ≤ K)
    (hm : SameIncomingDigits w d K H)
    (hS : SixZeroEighteenPorts (columnSum w K) K H) :
    TwelveOneSeventeenDigits d H :=
  output_12117_digits K H w d hK hm hS

example
    (K H : Nat) (w d : Nat → Nat) (hK : 3 ≤ K)
    (hm : SameIncomingDigits w d K H)
    (hS : ThreeZeroNinePorts (columnSum w K) K H) :
    SixZeroEighteenDigits d H :=
  output_6018_digits K H w d hK hm hS

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17]) :
    Actual12117Ancestry tau H d :=
  actual_12117_ancestry tau H d ht hcan hprefix

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 106 ≤ tau) (hOld : Actual349Ancestry tau H d) :
    Actual349Ancestry tau H d ∧ Actual349FurtherAncestry tau H d :=
  same_349_further tau H d ht hOld

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 106 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [3,4,9]) :
    Actual349Ancestry tau H d ∧ Actual349FurtherAncestry tau H d :=
  actual_349_further tau H d ht hcan hprefix

#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenPorts
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.ThreeZeroNinePorts
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.TwelveOneSeventeenDigits
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.SixZeroEighteenDigits
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual12117Ancestry
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.Actual349FurtherAncestry
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.incoming_12117_ports
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.incoming_6018_ports
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.retained_further_words
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.output_12117_digits
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.output_6018_digits
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.actual_12117_ancestry
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.same_349_further
#print axioms Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry.actual_349_further
