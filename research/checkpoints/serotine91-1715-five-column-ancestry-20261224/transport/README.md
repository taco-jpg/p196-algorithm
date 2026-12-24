# Actual-orbit transport for the eight closed five-prefix roots

Status: complete excluded Lean source and two expanded intended-type examples. This source has not been compiled or accepted. The original rank certificate and all saved computation files remain unchanged.

## Statements

For every positive ordinary seed n and time t >= 6, a canonical row of width at least five with first coefficients (1,7,15) cannot have either:
- fourth coefficient 10 and fifth coefficient in 1..5; or
- fourth coefficient 11 and fifth coefficient in 9..11.

The second public theorem gives the same exclusion for every time in the orbit starting at 196. Neither statement assumes a growth clock, a first palindrome time, or any palindrome condition.

## Exact physical transport

The private induction proves t <= r when the SAME actual canonical row's five-word prefix has lookup rank r. The stored short-width conflicts rule out width five using the two reflected equalities and even center, and width six using its two reflected equalities. Thus each stored actual target has width at least seven. Its actual canonical predecessor has width at least six because reverse-and-add increases width by at most one.

The proof uses representation_next and canonical_columns_agree to identify the target prefix produced by that exact predecessor. Existing SevenColumnProjection.actual_mem_prefixPredecessors then supplies the actual edge for k=5, with its real carries already handled by the accepted generic theorem. Existing checkedRows_closed produces a strictly smaller rank for the SAME predecessor. The induction applies to that predecessor and concludes the time bound. No inverse completeness proof or graph search is repeated.

The eight initial roots are selected from the existing checked_initials theorem. The all-time196 wrapper reuses the already accepted early-time0..4 theorem. Its only new literal calculation is the canonical time-five row 52514, whose outer paired coefficient is 9.

## Scope retained

The nine remaining roots are still unresolved: (1,7,15,10,e) for e=6..9 and (1,7,15,11,e) for e=4..8. This transport neither discards them nor asserts a P196 verdict.

The source is sources/NeighborFiveActualAncestry.lean.txt. Its separate audit is audit/ActualTransportImportedAudit.lean.txt; the original four-type rank audit is untouched. transport/checkpoint.json preserves all source pins, exact public types, existing API identities and the mathematical argument. transport/obligations.json distinguishes complete proof text from pending native acceptance and records the remaining dependencies. No workflow, branch ref or native process was changed.
