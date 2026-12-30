import P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
import P196.Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

set_option autoImplicit false
set_option Elab.async false

/- Full12/50 imported audit. Every definition binds its complete predicate body. -/

example (q : Nat → Nat) (K H : Nat) :
    Nongrowing349 q K H ↔
    (H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 1 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 1 ∧
  q 1 = 12 ∧ carry q 2 = 1 ∧ carry q (K - 2) = 0 ∧
  ((q 2 = 4 ∧ carry q 3 = 0 ∧ carry q (K - 3) = 0) ∨
    (q 2 = 9 ∧ carry q 3 = 1 ∧ carry q (K - 3) = 0))) := Iff.rfl

example (q : Nat → Nat) (K H : Nat) :
    Growing349 q K H ↔
    (H = K + 1 ∧ carry q 0 = 0 ∧ carry q K = 1 ∧ q 0 = 12 ∧ carry q 1 = 1 ∧
  ((q 1 = 1 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0) ∨
    (q 1 = 10 ∧ carry q 2 = 1 ∧ carry q (K - 1) = 1)) ∧
  ((q 2 = 8 ∧ carry q 3 = 0 ∧ carry q (K - 2) = 0) ∨
    (q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1)) ∧
  (carry q (K - 3) = 0 ∨ carry q (K - 3) = 1)) := Iff.rfl

example (q : Nat → Nat) (K H : Nat) :
    Surviving349 q K H ↔
    (H = K + 1 ∧ carry q 0 = 0 ∧ carry q K = 1 ∧
  q 0 = 12 ∧ carry q 1 = 1 ∧
  q 1 = 1 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0 ∧
  q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1 ∧
  (carry q (K - 3) = 0 ∨ carry q (K - 3) = 1)) := Iff.rfl

example (d : Nat → Nat) (H : Nat) :
    Output349Digits d H ↔
    (d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 7 ∧
  d (H - 1) = 1 ∧ d (H - 2) = 2 ∧ d (H - 3) = 2) := Iff.rfl

example (tau H : Nat) (d : Nat → Nat) :
    Actual349Ancestry tau H d ↔
    (Canonical (orbit 196 tau) d H ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    Surviving349 (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    Output349Digits d H) := Iff.rfl

example
    (a b K H : Nat) (w d : Nat → Nat)
    (hw : Canonical a w K) (hd : Canonical b d H) (hstep : step a = b)
    (hK : 3 ≤ K)
    (h0 : columnSum d H 0 = 3)
    (h1 : columnSum d H 1 = 4)
    (h2 : columnSum d H 2 = 9) :
    SameIncomingDigits w d K H ∧
      (Nongrowing349 (columnSum w K) K H ∨ Growing349 (columnSum w K) K H) := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.incoming_349_cases a b K H w d hw hd hstep hK h0 h1 h2

example :
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [1,12,4] ∧
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [1,12,9] ∧
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [12,1,8] ∧
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [12,10,8] ∧
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [12,10,17] := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.excluded_predecessor_words

example :
    Agent124.Forward.Mem Agent124.FwdW3.fset [12,1,17] := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.retained_predecessor_word

example
    (q : Nat → Nat) (K H : Nat)
    (hcases : Nongrowing349 q K H ∨ Growing349 q K H)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    Surviving349 q K H := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.forward_cases_force_growing q K H hcases hmem

example
    (K H : Nat) (w d : Nat → Nat) (hK : 3 ≤ K)
    (hm : SameIncomingDigits w d K H)
    (hS : Surviving349 (columnSum w K) K H) :
    Output349Digits d H := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.surviving_output_digits K H w d hK hm hS

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 106 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [3,4,9]) :
    Actual349Ancestry tau H d := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.actual_349_ancestry tau H d ht hcan hprefix

example
    (t H : Nat) (h : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 (t - 4)) h H) :
    wordPrefix (columnSum h H) 3 = [3,4,9] →
      Actual349Ancestry (t - 4) H h := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.original_seven_oldest_349 t H h ht hcan

#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Nongrowing349
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Growing349
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Surviving349
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Output349Digits
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.Actual349Ancestry
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.incoming_349_cases
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.excluded_predecessor_words
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.retained_predecessor_word
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.forward_cases_force_growing
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.surviving_output_digits
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.actual_349_ancestry
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry.original_seven_oldest_349

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.TwoEntryHeadThirteenPrefixCompatibility
open Direct196Nongrowth.TwoEntryHeadThirteenCompatibilityActual
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility

set_option autoImplicit false
set_option Elab.async false

/- Full4/18 imported audit. Every definition binds its complete predicate body. -/

example (tau W : Nat) (g : Nat → Nat) :
    HeadThirteen349Ancestry tau W g ↔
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
          Actual349Ancestry (tau - 2) H h)) := Iff.rfl

example (t L : Nat) (d : Nat → Nat) :
    Compatible349EntryCases t L d ↔
    ((carry (columnSum d L) L = 1 ∧
    (FirstHitReduction.NonfullA t L d ∨ EntryFrontier.NonfullB t L d)) ∨
  (carry (columnSum d L) L = 0 ∧
    (∀ i, i < L → columnSum d L i ≤ 9) ∧
    ∃ (k : Nat) (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
      1 ≤ k ∧ k ≤ 4 ∧ Canonical (orbit 196 (t - k)) g W ∧
      carry (columnSum g W) W = 1 ∧
      (∀ s, t - k < s → s ≤ t → ∀ (f : Nat → Nat) (K : Nat),
        Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) ∧
      IncomingEntryProfiledRun t L k W d e g ∧
      (k = 2 → TwoSourceResidual L W e g) ∧
      (k = 2 → columnSum g W 0 = 13 →
        HeadThirteen349Ancestry (t - 2) W g))) := Iff.rfl

example
    (tau W : Nat) (g : Nat → Nat)
    (ht : 108 ≤ tau) (hOld : HeadThirteenAncestry tau W g) :
    HeadThirteenAncestry tau W g ∧ HeadThirteen349Ancestry tau W g := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.same_head13_oldest_349 tau W g ht hOld

example
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    ((IncomingEntryCases t L d ∧ RefinedEntryCases t L d) ∧
      CompatibleEntryCases t L d) ∧ Compatible349EntryCases t L d := by
  exact Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.first_hit_two_source_349 t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.HeadThirteen349Ancestry
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.Compatible349EntryCases
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.same_head13_oldest_349
#print axioms Direct196Nongrowth.TwoEntryActualThreeFourNineCompatibility.first_hit_two_source_349
