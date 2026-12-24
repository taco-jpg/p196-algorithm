import P196.Direct196Nongrowth.OriginalNongrowthNineRuns
import P196.Direct196Nongrowth.Original0110Grammar
import P196.Direct196Nongrowth.Original0110Canonical
import P196.Direct196Nongrowth.Original0110ModularControl

/-!
Imported intended-type and axiom audit for exactly five new endpoints.
Inactive until executed against the actual compiled source objects.
Every example restates its complete arguments and intended proposition.
The finite control retains its full literal conjunction; no computation
or alternate proof is performed by this audit.
-/

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L a b : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hg : DecimalDigits.carry q L = 0) :
    Direct196Nongrowth.OriginalNongrowthNineRun q L a b ↔
      RunAncestry.MaximalRun (FoldedDecimal.nextColumns q L) L 9 a b :=
  Direct196Nongrowth.original_nongrowth_nine_run_iff q L a b ha hg

#print axioms Direct196Nongrowth.original_nongrowth_nine_run_iff

example (r : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L r) :
    (DecimalDigits.carry r L = 0 ∧
      Direct196Nongrowth.Original110Grammar (FoldedDecimal.nextColumns r L) L) ↔
      Direct196Nongrowth.Original0110Grammar r L :=
  Direct196Nongrowth.nongrowth_then_original110_iff_original0110 r L ha

#print axioms Direct196Nongrowth.nongrowth_then_original110_iff_original0110

example (n : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i < L → DecimalDigits.columnSum d L i = r i) :
    (DecimalDigits.carry r L = 0 ∧
      DecimalDigits.carry (FoldedDecimal.nextColumns r L) L = 1 ∧
      DecimalDigits.carry
        (FoldedDecimal.nextColumns (FoldedDecimal.nextColumns r L) L)
        (L + 1) = 1 ∧
      Lychrel196.Palindrome (Lychrel196.orbit n 4)) ↔
      Direct196Nongrowth.Original0110Grammar r L :=
  Direct196Nongrowth.canonical_nongrowth_two_overflows_fourth_palindrome_iff_original
    n d r L hcan hrep

#print axioms Direct196Nongrowth.canonical_nongrowth_two_overflows_fourth_palindrome_iff_original

example (t : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : DecimalDigits.Canonical (Lychrel196.orbit 196 t) d L)
    (hrep : ∀ i, i < L → DecimalDigits.columnSum d L i = r i) :
    (DecimalDigits.carry r L = 0 ∧
      DecimalDigits.carry (FoldedDecimal.nextColumns r L) L = 1 ∧
      DecimalDigits.carry
        (FoldedDecimal.nextColumns (FoldedDecimal.nextColumns r L) L)
        (L + 1) = 1 ∧
      Lychrel196.Palindrome (Lychrel196.orbit 196 (t + 4))) ↔
      Direct196Nongrowth.Original0110Grammar r L :=
  Direct196Nongrowth.actual196_nongrowth_two_overflows_fourth_palindrome_iff_original
    t d r L hcan hrep

#print axioms Direct196Nongrowth.actual196_nongrowth_two_overflows_fourth_palindrome_iff_original

example :
    (List.range 5).map (Lychrel196.orbit 464090) =
      [464090,554554,1010009,10010110,11111111] ∧
    (List.range 3).map (fun t =>
      Agent109.pairWord (Lychrel196.orbit 464090 t)) =
      [[4,15,4,4,15,4],
       [9,10,9,9,10,9],
       [10,0,1,0,1,0,10]] ∧
    (List.range 4).map (fun t =>
      (Agent109.norm (Agent109.pairWord (Lychrel196.orbit 464090 t)) 0).2) =
      [0,1,1,0] ∧
    (List.range 5).map (fun t => Lychrel196.orbit 464090 t % 11) =
      [0,0,0,0,0] ∧
    (List.range 5).map (fun t => Lychrel196.orbit 464090 t % 9) =
      [5,1,2,4,8] ∧
    (∀ t : Fin 5, Lychrel196.orbit 464090 t.val % 3 ≠ 0) ∧
    (∀ t : Fin 4, ¬ Lychrel196.Palindrome (Lychrel196.orbit 464090 t.val)) ∧
      Lychrel196.Palindrome (Lychrel196.orbit 464090 4) :=
  Direct196Nongrowth.original0110_modular_first_hit_control

#print axioms Direct196Nongrowth.original0110_modular_first_hit_control
