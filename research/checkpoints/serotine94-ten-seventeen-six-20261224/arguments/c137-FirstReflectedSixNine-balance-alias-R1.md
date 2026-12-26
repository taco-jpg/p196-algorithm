# FirstReflectedSixNineContinuation: explicit common balance expressions

## Observed failure and bounded scope

The original native run 51965323905, job 160667642616, failed while compiling the second selected module, P196.Direct196Overflow.AZeroJ4P1FirstReflectedSixNineContinuation. The original compiler receipt reports return code 1 after 0.46762794899998994 seconds. Its 1,104-byte log contains exactly two omega failures, at original lines 71:6 and 75:6. Both diagnostics treat the high and delay projections of the beta-redex
`((fun r => actualState (W r) (q r) (W 1-j+1+1)) 1)`
and the explicit state
`actualState (W 1) (q 1) (W 1-j+1+1)`
as separate atoms.

This repair addresses only those two proof-local balance contradictions. The original failed source is 61bc79df7dd2b51053a9e0c81e46100048113251. The selected successor is 3247954df01daede8d5daf26e835c0ea0200eae2. The complete full11 public type, the definition P1FirstReflectedSixNineContinuation, both imports, all namespace opens and options, and the existing imported audit 32fc416c1764d8c0217805db19626bbce865825f are unchanged.

## Exact supplied predicates

The existing accepted ZBalance predicate is
`s.overflow=1 ∧ s.low≤1 ∧ s.high≤1 ∧ s.delay.toNat+s.low=B+s.high`.
The already supplied CrossedNineContinuingSuccessors is the complete disjunction of its balance8, balance3 and balance6 CrossedNineCase alternatives. CrossedNineCase retains its four input equalities before the P balance, so the existing destructuring gives pc with precisely the relevant balance8 or balance3. The selected hsix is the original balance6 hypothesis on the explicit actual P state at the same i+1, where i is the unchanged local definition W1-j+1.

## Two proof-local replacements

In the balance8 branch, previousBalance is now explicitly typed as
`(actualState (W 1) (q 1) (i+1)).delay.toNat + (actualState (W 1) (q 1) (i+1)).low = 8 + (actualState (W 1) (q 1) (i+1)).high`.
It is supplied directly by the same pc.2.2.2 term. selectedBalance receives the identical state expression and left side, with 6 in place of 8, directly from the same hsix.2.2.2 term. The existing omega call then sees the same natural-number atoms on both equations.

The balance3 branch uses the identical annotation pattern, with 3 and 6. Both annotations require only definitional beta reduction and unfolding of the existing local i abbreviation. No new theorem, arithmetic lemma, premise or alternate witness is introduced. The contradiction is the cancellation of a common left side and common high term from balances 8 versus 6, or 3 versus 6.

The successful balance6 branch, extraction of the whole successor lower profile, all original current-fit projections, the physical mixed-six-nines supplier application, and the final complete retained return are byte-literal.

## Preservation and evidence

The repair record contains both complete source versions, the unchanged audit, both unique replacement spans and their full reverse replay, the exact original compiler receipt and log, all public type/application bindings, and the exact existing predicate owner definitions. Removing the two annotations recovers the original source byte-for-byte. The source grows by 620 UTF-8 bytes; no resource limits, compiler options or external controls change.

The root owns the complete original run intake and any selection of the accepted first target. This repair does not reconstruct an original producer row, rerun that accepted target, access an archive or object payload, execute Lean, or alter a ref. The successor remains source-only and native-pending until its independent review and a later actual native result.
