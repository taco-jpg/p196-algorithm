# AgentY13FirstExitRepunitRigidity

<!-- organization:coverage start -->
> **Coverage cross-reference:** Mapped subsets and supporting results: [PaperX07NextExit](../../../lean/registry.d/dynamics/repunit-quotients/next-exit/RepunitQuotientNextExit.json), [PaperX07Predecessors](../../../lean/registry.d/dynamics/repunit-quotients/predecessors/RepunitQuotientPredecessors.json), [PaperX07Rigidity](../../../lean/registry.d/dynamics/repunit-quotients/rigidity/RepunitQuotientThreeStepRigidity.json), [PaperX07SecondDivisors](../../../lean/registry.d/dynamics/repunit-quotients/second-divisors/RepunitQuotientSecondStepDivisors.json), [PaperX07ShortReturns](../../../lean/registry.d/dynamics/repunit-quotients/short-returns/RepunitQuotientThreeStepReturns.json). See the [statement-level coverage evidence](../../../reports/verification/paper-coverage/source-inventory-and-conversion-coverage.md) and [remaining obligations](../../../docs/FORMALIZATION_BACKLOG.md). This cross-reference does not promote every claim or computation in the original source below to a Lean theorem.
<!-- organization:coverage end -->

**PAPER PROOF · all decimal widths · [#478](https://github.com/taco-jpg/p196-algorithm/issues/478).** Put `M_j=10^j-1`, `H=10^h`. Start at the last [X07](scalar-repunit-quotient-renewal.md) input `M_h*q` before exit, with `0<q<H`, `q≡2 (mod 9)`. An exit means the next quotient at exponent `h` reaches or exceeds `H`.

- The broad interval claim was false. For `g=gcd(h,k)`, multiplying `M_k/M_g` by `M_h` gives `M_k*(M_h/M_g)`. For example, `99*111=999*11=10989`.
- At a genuine exit, a divisor `M_k` with `k>h` occurs exactly when `H-q` reads the same backwards in precisely `h` digits. The result then equals `M_(2h)`. Every other exit avoids a palindrome.
- One addition after a nonpalindromic exit, the only larger-factor case is `h=3`, `1494504 -> 5549445 = 9999*555`, `k=4`. The quotient has residue 6 modulo 9.
- A palindrome-free return at a larger X07 exponent with quotient 2 modulo 9 therefore takes **at least three additions counting the exit**.
- **Sharp for every $h\ge3$.** Set $L=10^{h-1}$. Take $q=10^h-A$ with padded $A$ starting in 0, ending in 5, enclosing a palindrome of digit sum 3 modulo 9. Three additions give $M_{h+1}\cdot11L$ without a palindrome. The next exit differs, so indefinite renewal remains open.

[Full proof](../../../reports/dynamics/repunit-quotients/repunit-quotient-three-step-return.md) · **COMPUTED** via `python3 calculation/dynamics/repunit-renewal/first-exit-rigidity/first_exit_rigidity.py` for all 123,456 inputs at `h=1..6`. Of 61,222 exits, 222 yield all nines. Five inputs yield the same second-step exception. The construction was checked at every width 3 through 100.
No Lean verification or decimal Lychrel certificate is claimed.
