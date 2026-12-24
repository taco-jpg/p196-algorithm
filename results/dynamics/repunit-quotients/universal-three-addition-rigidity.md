# PaperX07Rigidity

**LEAN-VERIFIED.** Every actual three-addition return from a nonpalindromic X07 guard exit to a larger guarded exponent has `h>=3`, `k=h+1` and quotient `11*10^(h-1)`; its exit difference ends in five and determines a canonical palindromic inner word of length `h-1`.
One or two ordinary additions cannot give such a guarded return, so three is minimal; examples at every `h>=3` are already proved by `PaperX07ShortReturns`.
This covers [AgentY13X07Renewal](../../../reports/dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md) Sections 4–5 and the repaired [AgentY13FirstExitRepunitRigidity](../../../reports/dynamics/repunit-quotients/repunit-quotient-three-step-return.md) shortest-return claim for every width and source.
The public hypotheses concern only actual source/target guards, the first exit and the ordinary orbit; canonical digits, complete zero borrows, exact step equations and both valuation eliminations are proved.
Input iff classification, unrestricted second-step divisor census, Sections 6–7 predecessor exclusions, indefinite repetition and Lychrel existence are outside this package.
Lean: `lean/P196/Dynamics/RepunitQuotients/Rigidity/`; root `Main.lean`; 15 modules, 22 registered endpoints.
Main endpoints: `three_addition_classification`, `three_addition_rigidity`, `shortest_return_classification` in namespace `PaperX07Rigidity`.
Registry: `lean/registry.d/dynamics/repunit-quotients/rigidity/RepunitQuotientThreeStepRigidity.json`. [Detailed proof map](../../../reports/dynamics/repunit-quotients/universal-three-addition-rigidity.md).
