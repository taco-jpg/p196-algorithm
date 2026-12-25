# Conditional Survivor34 filter

The new theorem has exactly six arguments: natural numbers `a b c d`, membership `h111` in the full original111 list, and the expanded prefix hypothesis `hf`. The coordinate order remains (initial fourth, initial fifth, row6 fourth, row6 fifth). Both the source header and imported example display all111 input tuples and all34 output tuples.

## Logical content

`FifthPrefixFilter a b` is exactly
`((a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8) → b < a ∨ b = 9) ∧ (a = 9 → 6 ≤ b)`.
A constructive `Decidable` instance unfolds that proposition and uses the standard natural-number decision procedures. There is no Classical or native_decide invocation.

The private lists hold the literal input and result. The private theorem `filtered_candidates34` states that stable filtering the111 list by `decide (FifthPrefixFilter q.1 q.2.1)` equals the34 list; its proof is `decide +kernel`. This is a new, closed finite-list equality in the source, not a recomputation of any physical history or accepted theorem.

The public proof changes the displayed output list to its definitionally identical private list, rewrites by that equality, then applies `List.mem_filter.mpr`. Its two obligations are exactly the supplied original membership and the supplied filter predicate. The standard `decide_eq_true_eq` simp rule, with the filter unfolded, justifies the latter.

## Exact intersection and order

The original111 literal is copied byte-for-byte from source511d92293b8c14e3dba9ccedb71c2fa874a4c5ab. It is2359 UTF-8 bytes, SHA256 `1f890f2ff0c79679e78b399cd13998fe98dcd4ec7b8aefec2812c80554f5abf8`. No tuple is reordered.

For initial fourth2, the existing list contains allowed fifth0 or9, leaving5 tuples. For fourth4, allowed fifth0,1,3 leaves12. Existing fourth6/8 entries fail both alternatives of the first implication, leaving none. For fourth9, the second implication retains fifth6,7,8,9, leaving17. Total:34. FILTER_DATA.json records the output and its original indices; it is explanatory metadata, not an imported premise or proof oracle.

## Interface boundary

This theorem is conditional on `h111` and `hf`. It establishes no actual196 entry, selected clock, first hit, physical realization, or universal orbit exclusion. Root's scalar and R126's physical filter suppliers are separate native-pending sources. This module imports only Std and can be reviewed independently of their object custody.

45 author static checks verified the complete literal identity/order, the45 listed source/API predicates, and the3287-byte public/example type equality. Those checks are not a Lean compilation. Strict compilation, official same-object replay, printed axiom audit and independent source review remain pending. No native command, original validator or accepted proof rerun occurred.
