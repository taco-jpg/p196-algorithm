# Canonical sharpness of the nonnine 010 pair projection

## Verification status

This checkpoint contains a complete proposed Lean proof script, not an accepted Lean theorem. No compiler, kernel replay, or imported axiom audit has run on `CanonicalPadding.lean`. Its two owned dependencies, `CompleteCore` and `FunctionalFirstHit`, must also have exact successful native gates before this new module can be accepted. The ordinary numeral, list normalization, and local grammar interfaces are reused from existing accepted modules; their source and artifact provenance is recorded in the linked evidence manifests. No numeric witness search, new pair enumeration, or triple query was performed for this construction.

The draft is excluded from the verified build tree. This child has not edited `CompleteCore.lean`. Its original grouped baseline is SHA256 `958a66fb271c222e4c0f02f6e96bd81a4efff02b854eee81d17ddb5ee7344d58`; the parent manages subsequent gate corrections. The exact parent-managed source observed when this checkpoint is written is preserved separately in `dependency_sources` and pinned in `checkpoint.json`. That source observation is not a native acceptance claim.

## Exact claim

Let `Allowed x w` be the previously saved 233-pair local projection. The proposed endpoint `CanonicalPadding.allowed_pair_first_hit_three` constructs natural numbers `n,L,j` and decimal digits `d` with:

- `0 < n`, `Canonical n d L`, even `L`, and `L ≤ 30`;
- `j+1 < L`, `columnSum d L j = x`, and `columnSum d L (j+1) = w`;
- every coefficient of `nextColumns (columnSum d L) L` below `L` is different from nine;
- final carries exactly `0,1,0`, at widths `L,L,L+1` respectively;
- `n`, `step n`, and `step (step n)` are not palindromes, while `step (step (step n))` is a palindrome.

The stronger endpoint `CanonicalPadding.local_pair_first_hit_three` starts with a *specified original* pair

```
Local y p q x
Local z q r w
y.val ≠ 9
z.val ≠ 9
reduced y.val + reduced z.val ≤ 9
```

and places that same pair at the explicit positions

```
j = 6 + (prefixInputs p).length
j + 1
```

in the canonical source. The emitted values at those same positions are exactly `y.val,z.val`. The intermediate `CanonicalPaddingWitness` stores equality of *every in-range source column* and *every in-range first-successor column* with the corresponding full mirrored padded lists. It therefore retains the complete physical construction, not merely a pair of abstract values.

These are freely constructed ordinary decimal integers. No premise or conclusion states reachability from 196. This sharpness result cannot by itself resolve P196 or establish a global source grammar for all 010 histories.

## Construction and proof

Set

```
X = [9,0,0,10,0,0] ++ prefixInputs p ++ [x,w] ++ suffixInputs r
S = [18,0,1,0,1,0] ++ prefixOutputs p ++ [y,z] ++ suffixOutputs r
W = X ++ X.reverse
V = S.map Fin.val ++ (S.map Fin.val).reverse
L = W.length
```

The already prepared `Padding.padded_path` and `padded_realizes` give an original complete folded path and its exact original realization. `ActualWords.realizes_actual` converts that existing realization to

```
Agent8.stepWord W = V
X.length = S.length
∀ a ∈ X, a < 19
```

without a new normalization proof. Both lists have width `2*X.length`. The existing theorem `Agent1.Periodic.stepWord_length_nextWidth` therefore forces the first final carry to be zero: a nonzero final carry would make the successor width `L+1`.

The padded source begins with nine, is bounded by eighteen, and is symmetric by literal reversal. Its width is even, so the fixed-center parity premise of `FoldedDecimal.valid_word_realizable` is vacuous. That existing theorem supplies a positive canonical integer and exact equality of all finite source columns. `carry_congr_upto` and `output_congr_upto` transport the existing list statement to those actual canonical columns. `Agent1.Periodic.stepWord_getD_nextColumns` supplies the exact finite first-successor columns. No equality of irrelevant infinite tails is assumed.

The existing `padded_reset_chain` gives every half-word symbol different from nine and every adjacent reduced sum at most nine. The new `mirrored_reset_grammar` proof handles all indices of the full symmetric successor. On the first half it reads the original reset chain. On the second half it reflects a pair and reverses the order of addition. At the even central seam, the two symbols are both zero because every `suffixOutputs r` ends in zero. Thus the full successor is globally nonnine and satisfies the existing `Direct196Nongrowth.LocalSmallGrammar`. The nine-centered clause is vacuous for this constructed word.

The source half has length at most fifteen by the existing `padded_half_length_le`, hence the canonical width is even and at most thirty. Literal prefix/index identities preserve the original pair at `j,j+1` in both words. The source also has coefficient ten at index three and the successor begins with eighteen.

Finally, the separate source-only helper `canonical_010_first_hit` consumes these full-column facts. Its accepted foundation inputs establish the remaining arithmetic:

1. Odd exterior source coefficient nine excludes an initially palindromic numeral.
2. The inserted source coefficient ten, together with the first zero carry, excludes a palindrome at addition one.
3. Exterior successor coefficient eighteen forces the second carry to be one, using the existing `OverflowNormalizationNine.outer_large_overflow`. It also contradicts the exterior-eleven condition for a palindrome at addition two.
4. The complete local grammar and second carry one imply that every second-successor coefficient at width `L+1` is at most nine, using the accepted `overflow_small_iff_local`.
5. Small complete coefficients force the third carry to be zero, and the accepted researcher26 canonical 010 equivalence gives the palindrome at addition three.

## Reuse, scope, and remaining obligation

The proof reuses `ActualWords`, `Agent1PeriodicZeroNumeric`, `LychrelDigitSums`, the accepted `Direct196Nongrowth.LocalGrammar`, and accepted `Direct196History010.Canonical` through `FunctionalFirstHit`. The full existing API inventory is `evidence/canonical_padding/existing_api_inventory.json`; the original object-closure inventory for the list bridges is `evidence/canonical_padding/existing_bridge_dependencies.json`. The LocalGrammar import recovery is `evidence/actual_dependency_reuse/manifest.json` and `gate6_reuse_evidence.json`.

The distinct accepted researcher17 construction covers 169 pairs in the 000 branch using a numeric table. It supplies no generic Path/list realization theorem needed here and is not re-enumerated or re-proved. This checkpoint concerns the 233-pair nonnine 010 projection and a uniform construction for every original shared-state witness.

All mathematical argument steps have proposed Lean proof bodies. The outstanding obligation is actual elaboration, compilation, same-object official kernel replay, and imported axiom audit of this new module after its owned dependencies are accepted. No native outcome or theorem acceptance is inferred from static source review. Any subsequent source correction must receive a new digest and must not reuse receipts for older bytes.
