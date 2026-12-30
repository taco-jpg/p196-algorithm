# PaperX07ShortReturns

**LEAN-VERIFIED.** At every `h >= 3`, an explicit guarded source `(10^h-1)*q` with `0<q<10^h` and `q%9=2` exits on its first addition and reaches `(10^(h+1)-1)*(11*10^(h-1))` after three ordinary decimal additions; all four terms are nonpalindromic and the endpoint satisfies the new guard.
This covers the complete constructive existence claim in Section 5 of the repaired [AgentY13FirstExitRepunitRigidity](../reports/dynamics/repunit-quotients/repunit-quotient-three-step-return.md), including every bounded palindromic interior of digit-sum 3 modulo 9.
The source digits and both carry transitions are proved at all widths; finite samples and assumed orbit equalities are not premises.
Companion coverage: [PaperX07Rigidity](dynamics/repunit-quotients/universal-three-addition-rigidity.md) proves three-addition minimality and classification; [PaperX07NextExit](dynamics/repunit-quotients/next-exit-after-shortest-return.md) and [PaperX07Predecessors](dynamics/repunit-quotients/actual-predecessor-restrictions.md) prove the stated next-exit exclusions. Indefinite repetition remains open.
Lean: `lean/P196/PaperX07ShortReturns/{Rows,Source,Construction}.lean`.
Main endpoint: `PaperX07ShortReturns.guarded_three_addition_return`.
Registry: `lean/registry.d/PaperX07ShortReturns.json`. [Proof map and remaining obligations](../reports/PaperX07ShortReturns.md).
