import P196.OriginalMotifNinePrefixBoundary

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifNinePrefixBoundary

set_option autoImplicit false
set_option Elab.async false

example : ∀ (xs ys : List Nat),
    Prop :=
  @P196.OriginalMotifNinePrefixBoundary.NinePrefixTransition

#print axioms P196.OriginalMotifNinePrefixBoundary.NinePrefixTransition

example : Prop :=
  @P196.OriginalMotifNinePrefixBoundary.NinePrefixAcyclic

#print axioms P196.OriginalMotifNinePrefixBoundary.NinePrefixAcyclic

example : ∀ (h : Nat) (s : State) (xs ys : List Nat)
    (hp : PairPath (initial h) xs ys s)
    (hloop : PairPath s [9] [9] s) (hgrowth : h = 1),
    ∃ L : List Nat, xs = L ++ [9] :=
  @P196.OriginalMotifNinePrefixBoundary.preserving_nine_growth_prefix_last

#print axioms P196.OriginalMotifNinePrefixBoundary.preserving_nine_growth_prefix_last

example : ∀ {a b : Frame}
    (e : MotifEdge a b) (hInput : a.motif = [9])
    (hOutput : e.outMotif = [9]) (hgrowth : e.overflow = 1),
    ∃ L : List Nat, a.left = L ++ [9] :=
  @P196.OriginalMotifNinePrefixBoundary.motif_nine_growth_prefix_last

#print axioms P196.OriginalMotifNinePrefixBoundary.motif_nine_growth_prefix_last

example : ∃ xs : Nat → List Nat, xs 12 = xs 0 ∧
      (∀ j, j ≤ 12 → (xs j).length = 53) ∧
      (∀ j, j < 12 → NinePrefixTransition (xs j) (xs (j + 1))) :=
  @P196.OriginalMotifNinePrefixBoundary.p53_prefix_cycle

#print axioms P196.OriginalMotifNinePrefixBoundary.p53_prefix_cycle

example : ¬ NinePrefixAcyclic :=
  @P196.OriginalMotifNinePrefixBoundary.not_nine_prefix_acyclic

#print axioms P196.OriginalMotifNinePrefixBoundary.not_nine_prefix_acyclic
