# PaperX07ShortReturns

**LEAN-VERIFIED.** At every `h >= 3`, an explicit guarded source `(10^h-1)*q` with `0<q<10^h` and `q%9=2` exits on its first addition and reaches `(10^(h+1)-1)*(11*10^(h-1))` after three ordinary decimal additions; all four terms are nonpalindromic and the endpoint satisfies the new guard.
This covers the complete constructive existence claim in Section 5 of the repaired [AgentY13FirstExitRepunitRigidity](../../../reports/dynamics/repunit-quotients/repunit-quotient-three-step-return.md), including every bounded palindromic interior of digit-sum 3 modulo 9.
The source digits and both carry transitions are proved at all widths; finite samples and assumed orbit equalities are not premises.
Companion coverage: [PaperX07Rigidity](universal-three-addition-rigidity.md) proves three-addition minimality and classification; [PaperX07NextExit](next-exit-after-shortest-return.md) and [PaperX07Predecessors](actual-predecessor-restrictions.md) prove the stated next-exit exclusions. Indefinite repetition remains open.
Lean: `lean/P196/Dynamics/RepunitQuotients/ShortReturns/{Rows,Source,Construction}.lean`.
Main endpoint: `PaperX07ShortReturns.guarded_three_addition_return`.
Registry: `lean/registry.d/dynamics/repunit-quotients/short-returns/RepunitQuotientThreeStepReturns.json`. [Proof map and remaining obligations](../../../reports/dynamics/repunit-quotients/three-addition-return-construction.md).
