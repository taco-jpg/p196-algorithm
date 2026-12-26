# Minimal prospective Lean obligation

This is a specification for possible later formalization, not a compiled Lean module or a new proof claim. No graph replay is being implemented here.

## One mathematical coverage lemma

Use a total finite `predecessorCover : List Nat → List (List Nat)` implementing the reviewed two-ended carry cases. It should have no candidate cap or truncation parameter. Ordinary structural recursion over the unfilled half-length suffices; both carry variables range over `Fin 2`, 和 new columns range over `Fin 19`.

The needed statement has the following shape. The names `finiteRow` 和 `predecessorCover` below are proposed, not existing Foundation APIs:

```lean
def finiteRow (p : Nat → Nat) (L : Nat) : List Nat :=
  (List.range L).map p

theorem predecessor_cover_complete
    (q : List Nat) (p : Nat → Nat) (L : Nat)
    (ha : FoldedDecimal.Admissible L p)
    (hw : FoldedDecimal.nextWidth p L = q.length)
    (hq : ∀ i, i < q.length →
      FoldedDecimal.nextColumns p L i = q.getD i 0) :
    finiteRow p L ∈ predecessorCover q
```

Its proof splits on the outer carry. Accepted `DecimalDigits.carry_bounded` gives the exhaustive 0/1 split. The nongrowth induction retains `a=c_i,b=c_(N-i)`; the growth induction retains `a=c_i,b=c_(G-i),prev=p_(i-1)`. The reviewed center tests terminate those inductions. Positive outer column 和 even odd-width center follow directly from `Admissible`.

Only coverage is necessary for exclusion. The cover may contain additional rows, so a separate inverse-soundness theorem is not required for this application.

## Minimal finite certificate

The existing graph can be represented more simply as nine lists of complete rows `F_9,...,F_1`, with `F_0=[]`. The layer sizes are `1,19,284,52,53,93,44,28,12`. Graph IDs, growth labels, edge counts, 和 the 13,749 recursion-state statistic are useful provenance but are not necessary for the exclusion proof.

The finite checker needs only:

1. The exact full 30-column Q is in `F_9`.
2. For every `d=1,...,9` 和 every row `q∈F_d`, every member of `predecessorCover q` is in `F_(d-1)`.
3. `F_0=[]`.

An ordinary induction on remaining depth then excludes a nine-step admissible predecessor chain ending in Q. For an actual `iterPairs` chain, accepted `CarryHistory.iterPairs_admissible` supplies admissibility at each intermediate state. Only the finite below-width row is transported; values outside width do not enter the theorem.

A possible final statement is:

```lean
¬ ∃ (p : Nat → Nat) (L : Nat),
  FoldedDecimal.Admissible L p ∧
  (OverflowCarryNormalization.iterPairs p L 9).1 = 30 ∧
  (∀ i : Fin 30,
    (OverflowCarryNormalization.iterPairs p L 9).2 i.val =
      fixedQ.getD i.val 0)
```

The layer checks can be split into per-row closed lemmas rather than one large reduction. Any such implementation still requires genuine compilation 和 kernel verification under the established limits. This audit makes no performance or native-acceptance claim.

## Exact boundary of the result

A theorem for this certificate would exclude nine ancestors only for this complete fixed Q. It would not exclude nine ancestors for another row sharing Q's first 11 entries, for a different central completion, or for a different actual-196 clock window. It does not contradict the newly authored 8-ancestor witness.

The recorded JavaScript graph is not itself a Lean proof. The present audit validated its stored edges 和 source algorithm without rerunning predecessor enumeration; proving the coverage lemma 和 kernel-checking all finite coverage obligations remain separate work.
