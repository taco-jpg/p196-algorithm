# Actual196VariableWidthRank — source review notes

Status: SOURCE_ONLY_UNCOMPILED. Author comparison 173/14; one comparison, no source or audit changes. No native invocation, inverse calculation, rank induction, or orbit50 calculation.

## Exact interface

The source contains two public theorems in Direct196Nongrowth.Actual196VariableWidthRank.

```lean
theorem checked_prefix_rows_closed
    (tree : RankTree) (k : Nat)
    (hRows : CheckedRows tree SevenColumn.prefixPredecessors) :
    RowsClosed k (lookup tree)

theorem numeric196_time_le_rank
    (tree : RankTree) (k : Nat) (hk1 : 1 ≤ k) (hk24 : k ≤ 24)
    (hRows : CheckedRows tree SevenColumn.prefixPredecessors)
    (t : Nat) (ht : 50 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (r : Nat)
    (hRank : lookup tree (wordPrefix (columnSum d L) k) = some r) :
    t - 50 ≤ r
```

The imported audit supplies every argument of both publics (3 + 12 operands) 和 prints their fully qualified axiom reports. The source itself contains no axiom-report command.

## Closure transport

The exact existing definition of RowsClosed quantifies a successor word, a successful rank lookup, 和 each member of longPred k. The exact definition of longPred is prefixPredecessors under the word-length guard 和 the empty list otherwise. Splitting that guard leaves the same complete-prefix membership, or an impossible empty-list membership. The imported checkedRows_closed supplies the required strictly smaller predecessor rank. No rank function, tree ordering condition, or short-row certificate is added.

The bounded source search located CycleFormats.rowsClosed_of_checked, whose premise is CheckedRows tree (longPred k), rather than CheckedRows tree prefixPredecessors. Its concrete cycle imports are avoided. The new adapter uses the lower-level existing closure theorem directly.

## SAME actual representation

For t >= 50, the local natural-number identity 50 + (t - 50) = t allows the existing orbit_add 和 orbit196_50 theorems to rewrite orbit 196 t as orbit N50 (t - 50). The existing iterPairs_representation at canonical50 returns a canonical digit function e 和 in-range equality to iterPairs q50 24 (t - 50).

The original requested canonical d,L is transported to that same numeral. Existing PalindromeBridge.canonical_unique supplies L = trajectory width 和 equality of every digit inside that width. Its module is already imported through PrefixK. After substituting the width, equality is used at i 和 width-1-i to obtain equality of pair-columns. The second index is valid because i < width; no outside-range equality is used.

Existing iterPairs_width_ge, combined with k <= 24, gives the required prefix room. projectK_congr 和 two exact projectK_long applications transport the original lookup to the trajectory prefix. Finally, the existing rank_long is called at elapsed time t - 50, with the original k, same tree lookup, q50, width24, canonical admissibility, 和 internally established closure.

## Scope of validation

The saved author comparison checks all complete bodies against their pins, both complete public types, all imported audit applications, ten old supplier calls with56 operands, the new closure call with3 operands, the literal time/canonical/column/projection bindings, 和 three elementary coefficient identities. It does not invoke a Lean elaborator or rerun any imported mathematical proof.

The exact Foundation body at ref cf12cdd8 equals8a865176625283648a8a20dd2411ed77670eb0a2. Current native compatibility of Long196 和 its transitive object cone is unbound. Root reported365's bounded source/object lookup; the absence of an object in that bounded search is not a global absence claim. No new compile allowance or queue state is inferred.
