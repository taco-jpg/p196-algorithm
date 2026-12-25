# Actual-error-directed arithmetic repair

Status: complete excluded source; independent review 和 actual native verification pending. P196 remains unresolved.

## Original observed failure

The immutable original execution is run 51708169187, job 159845604295, head f1419562751a5169a975678a609e179883554b17. The source was e9e5546ef2db19fbec9f5f38b14c3d6296f015ce, SHA256 edb28a4e92bd301cee5094ee62409411833ae8be43d4d5abeb7b25003ac8eaf8. Its actual strict compile failed after 3.229511760 seconds. The twelve errors occur at 81:60 (two), 86:60 (four), 90:60 (two), 和 95:60 (four). There was no target object; replay 和 imported audit were unattempted.

All newly inserted local quotient constraints compiled. The remaining failures were the final symbolic omega calls after splitting hstart 和 hend. Their reported possible constraints still contain separate symbolic quotients of x1+1, x1+b1, x3+1, 和 x3+b3. These diagnostics do not establish a mathematical counterexample. The failed compile's sorryAx report is retained only as failed evidence.

Exact original diagnostics, raw log 和 parsed stage metadata remain in parent commit 778e28ff33a6de23a258e0db1c97ae0e3278bcb0 under research/checkpoints/serotine95-fourth-pair-arithmetic-gate/evidence/run-51708169187-1/. CHECKPOINT.json binds their exact hashes.

## Replacement proof

Only the theorem proof body changes. The import, namespace, options, declaration comment, every parameter, all hypotheses, complete conclusion, fully qualified axiom query, namespace closing, 和 expanded imported audit are unchanged.

Each original bound bi <= 1 yields bi = 0 or bi = 1 by a small Nat arithmetic proof. These six dichotomies are established once before branching. The five original hstart alternatives 和 six binary alternatives give at most 320 closed cases.

In each case, substitute x1, x2, x3, x4, x5, 和 x6 in that order using the six supplied exact recurrence equalities. Every occurrence remains part of the same recurrence chain. After these substitutions all coordinates 和 boundary values are closed numeral expressions. The final simp_all reduces their ordinary Nat additions, products, quotients, remainders, comparisons, equalities, 和 propositional connectives. A true conclusion closes the branch; an inconsistent original premise also closes the branch.

There is no final omega invocation over symbolic quotient variables, no change in the theorem's assumptions, no new helper theorem, no custom axiom, no sorry/admit, 和 no native_decide. The existing maxHeartbeats 4000000 和 maxRecDepth 100000 remain unchanged.

## Exact source check

The saved JavaScript producer evaluates exactly these 5 * 64 arithmetic cases with nonnegative BigInt division/remainder. This diagnostic-directed check evaluates the theorem's own substituted recurrences, without repeating any inverse-graph census or the prior 9728-input classifier computation.

There are 320 cases, 52 satisfying all original premises, 和 zero violations. Their distinct (x0,x6) pairs are:

- (2,4), (2,5), (2,9)
- (4,9)
- (6,4), (6,5), (6,9)
- (8,9)
- (9,4), (9,5), (9,6), (9,7), (9,9)

The complete case data includes all seven coordinates, all six actual binary choices, false-premise labels, 和 the conclusion truth value. This is computational source validation only. It is not a Lean receipt or an accepted theorem.

## Exact preservation 和 remaining verification

PROOF_ONLY_DELTA.json records the complete replaced old/new proof bodies, hashes for the unchanged prefix/suffix, unchanged source origin, unchanged audit identity, 和 the new source hash. The imported example's full binder/statement text is byte-identical to the source theorem type.

Independent source review is pending. The existing strict compile, official replay of that exact produced object, 和 full imported type/axiom audit must still run under the separately authorized original 1-module/1-endpoint gate. No new runtime, dependency rebuild, workflow activation, ref mutation, or main-tree edit occurred while preparing this checkpoint.
