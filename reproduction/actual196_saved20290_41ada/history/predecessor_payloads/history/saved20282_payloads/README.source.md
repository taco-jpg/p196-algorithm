# Original saved action 20282: source preparation

Status: SOURCE_ONLY_UNCOMPILED. Scope: two new modules, six endpoints.

The saved action has learned index 819, clause `[-5773,-3837,5020]`,
183 ordered initial hints, 和 separate deletion `20282 d 18212 0`.
The local formula preserves those hints followed by the three negated
learned literals, for 186 clauses.

`SavedRup20282Literal.literal_unsat` reuses the accepted
`SavedRup20279Literal.literal_unsat` through the fixed map
`3770 -> 3836`, `5283 -> 5772`, `5338 -> 5772` on zero-based variables.
Every mapped donor clause occurs in the new formula except the explicit
tautology `[(5326,false),(5772,false),(5772,true)]`.
The finite coverage 和 tautology are obligations inside the new Lean proof.
The generator performs exact source correspondence, with no SAT/RUP call.

`SavedRup20282Original` binds this literal formula to the unchanged
`SavedLocalBindings.localFormula` 和 original `compactCore`. Its five
endpoints are `formula_exact`, `local_unsat`, `hint_indices_exact`,
`hint_indices_initial`, 和 `compactCore_entails`.

The original accepted donor, saved core/LRAT/projection hashes, all records,
literal signs, 和 exact original-binding source inverse are retained.
Ownership is action 20282; no later action or shape family is reserved.
First compilation, same-object official replay, 和 ordered axiom audits
remain pending. The full saved Native22 refutation remains UNPROVED;
P196 remains UNRESOLVED.
