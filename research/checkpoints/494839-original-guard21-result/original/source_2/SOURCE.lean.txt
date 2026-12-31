import P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement

/-!
A local two-anchor representative for one original homogeneous interval.
Only its middle cells are deleted. The literal exterior, true input center,
and original output terminal are retained. Equality of two such input
representatives determines equality of the retained output representatives.
No DFA premise, simultaneous profile normalization, or actual occurrence of
an edited word is asserted.
-/
namespace P196.OriginalArithmeticGuard.OriginalTwoAnchorControl

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.OriginalEighteenInterior
open P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def anchorInput (L : Nat) (q : Nat → Nat) (a R : Nat) :
    Agent107.FoldedTransducer.Word :=
  ⟨inputWindow q 0 (a + 1) ++
    inputWindow q (a + R - 1) (L / 2 - (a + R - 1)),
    inputCenter L q⟩

def anchorOutput (L : Nat) (q : Nat → Nat) (a R : Nat) :
    Agent107.FoldedTransducer.Word :=
  ⟨outputWindow L q 0 (a + 1) ++
    (outputWindow L q (a + R - 1) (L / 2 - (a + R - 1)) ++
      (terminalExtra (actualState L q (L / 2)) (inputCenter L q)).toList),
    terminalCenter (actualState L q (L / 2)) (inputCenter L q)⟩

theorem actual_two_anchor_cut (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (a R digit : Nat) (hR : 3 ≤ R)
    (hbound : a + R ≤ L / 2)
    (hstock : ∀ j : Nat, j < R → q (a + j) = digit) :
    actualState L q (a + R - 1) = actualState L q (a + 1) := by
  have hindex : a + 1 + (R - 2) = a + R - 1 := by omega
  have hlocal : ∀ j : Nat, j < (R - 2) + 2 → q (a + j) = digit := by
    intro j hj
    exact hstock j (by omega)
  have hs := actual_constant_interval_state L q ha a (R - 2) digit
    (by omega) hlocal
  simpa only [hindex] using hs

theorem actual_two_anchor_semantics (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (a R digit : Nat) (hR : 3 ≤ R)
    (hbound : a + R ≤ L / 2)
    (hstock : ∀ j : Nat, j < R → q (a + j) = digit) :
    Ready (anchorInput L q a R) ∧
      stepWord (anchorInput L q a R) = anchorOutput L q a R := by
  have hindex : a + 1 + (R - 2) = a + R - 1 := by omega
  have hstate : actualState L q (a + 1 + (R - 2)) =
      actualState L q (a + 1) := by
    simpa only [hindex] using
      actual_two_anchor_cut L q ha a R digit hR hbound hstock
  have hfirst : q a = digit := by
    simpa only [Nat.add_zero] using hstock 0 (by omega)
  have hmiddle : ∀ j : Nat, j < R - 2 → q (a + 1 + j) = digit := by
    intro j hj
    simpa only [Nat.add_assoc] using hstock (1 + j) (by omega)
  have hs := actual_replacement_semantics L q ha a (R - 2) digit 0
    (by omega) (by omega) hfirst hmiddle hstate
  simpa only [replacementInput_zero, replacementOutput_zero,
    hindex, anchorInput, anchorOutput] using hs

theorem two_anchor_pair_count (L : Nat) (q : Nat → Nat)
    (a R : Nat) (hR : 3 ≤ R) (hbound : a + R ≤ L / 2) :
    (anchorInput L q a R).pairs.length + (R - 2) = L / 2 := by
  have hindex : a + 1 + (R - 2) = a + R - 1 := by omega
  have hs := replacement_pair_count 0 L q (a + 1) (R - 2) 0 (by omega)
  simpa only [replacementInput_zero, hindex, anchorInput,
    Nat.zero_mul, Nat.add_zero] using hs

theorem actual_two_anchor_original_coordinates (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (a R digit : Nat) (hR : 3 ≤ R)
    (hbound : a + R ≤ L / 2)
    (hstock : ∀ j : Nat, j < R → q (a + j) = digit) :
    Admissible (width (anchorInput L q a R)) (columns (anchorInput L q a R)) ∧
      foldPrefix (width (anchorInput L q a R)) (columns (anchorInput L q a R)) =
        anchorInput L q a R ∧
      foldPrefix
        (nextWidth (columns (anchorInput L q a R)) (width (anchorInput L q a R)))
        (nextColumns (columns (anchorInput L q a R)) (width (anchorInput L q a R))) =
          anchorOutput L q a R := by
  have hs := actual_two_anchor_semantics L q ha a R digit hR hbound hstock
  refine ⟨ready_admissible hs.1, ready_fold hs.1, ?_⟩
  change stepWord (anchorInput L q a R) = anchorOutput L q a R
  exact hs.2

theorem actual_two_anchor_compatible
    (L L' : Nat) (q q' : Nat → Nat)
    (ha : Admissible L q) (ha' : Admissible L' q')
    (a R digit a' R' digit' : Nat) (hR : 3 ≤ R) (hR' : 3 ≤ R')
    (hbound : a + R ≤ L / 2) (hbound' : a' + R' ≤ L' / 2)
    (hstock : ∀ j : Nat, j < R → q (a + j) = digit)
    (hstock' : ∀ j : Nat, j < R' → q' (a' + j) = digit')
    (hcontrol : anchorInput L q a R = anchorInput L' q' a' R') :
    anchorOutput L q a R = anchorOutput L' q' a' R' := by
  have hs := actual_two_anchor_semantics L q ha a R digit hR hbound hstock
  have ht := actual_two_anchor_semantics L' q' ha' a' R' digit' hR' hbound' hstock'
  exact hs.2.symm.trans ((congrArg stepWord hcontrol).trans ht.2)

theorem actual_two_anchor_caps_compatible
    (L L' : Nat) (q q' : Nat → Nat)
    (ha : Admissible L q) (ha' : Admissible L' q')
    (a R digit a' R' digit' : Nat) (hR : 3 ≤ R) (hR' : 3 ≤ R')
    (hbound : a + R ≤ L / 2) (hbound' : a' + R' ≤ L' / 2)
    (hstock : ∀ j : Nat, j < R → q (a + j) = digit)
    (hstock' : ∀ j : Nat, j < R' → q' (a' + j) = digit')
    (hprefix : inputWindow q 0 (a + 1) = inputWindow q' 0 (a' + 1))
    (hsuffix : inputWindow q (a + R - 1) (L / 2 - (a + R - 1)) =
      inputWindow q' (a' + R' - 1) (L' / 2 - (a' + R' - 1)))
    (hcenter : inputCenter L q = inputCenter L' q') :
    anchorOutput L q a R = anchorOutput L' q' a' R' := by
  apply actual_two_anchor_compatible L L' q q' ha ha'
    a R digit a' R' digit' hR hR' hbound hbound' hstock hstock'
  simp only [anchorInput, hprefix, hsuffix, hcenter]

#print axioms actual_two_anchor_cut
#print axioms actual_two_anchor_semantics
#print axioms two_anchor_pair_count
#print axioms actual_two_anchor_original_coordinates
#print axioms actual_two_anchor_compatible
#print axioms actual_two_anchor_caps_compatible

end P196.OriginalArithmeticGuard.OriginalTwoAnchorControl
