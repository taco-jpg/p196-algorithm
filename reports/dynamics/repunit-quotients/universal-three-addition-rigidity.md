# Universal X07 three-addition rigidity: formal proof map

## Actual orbit theorem

The universal rigidity claim in [AgentY13X07Renewal](repunit-quotient-eleven-step-exponent-doubling.md), Sections 4–5, and the shortest-return minimality claim in the repaired [AgentY13FirstExitRepunitRigidity](repunit-quotient-three-step-return.md) are now formalized for every width and every guarded source.

Write `H=10^h`, `M_h=H-1`, and let `S` be ordinary decimal reverse-and-add. The public theorem `PaperX07Rigidity.three_addition_classification` assumes:

- `Guarded h q`: `0<q<10^h` and `q%9=2`;
- the next quotient leaves the old guard, `10^h <= quotientStep q`;
- the first actual sum `S(M_h*q)` is nonpalindromic;
- `k>h` and `Guarded k Q`;
- the actual ordinary orbit identity `orbit(M_h*q,3)=M_k*Q`.

It proves `h>=3`, `k=h+1`, and `Q=11*10^(h-1)`. Let `A=H-q` and `delta=R_h(A)-A`, where `R_h` reverses exactly `h` padded decimal digits. It also proves `delta%10=5` and the existence of an ordinary palindrome `x` with exact canonical length `h-1`:

`0<x`, `10^(h-2)<=x<10^(h-1)`, and

`x + R_(h-1)(delta/10) = 10^(h-1) + delta/10`.

This last equality states the paper's signed formula without truncated subtraction. The source requires every term through a return to be nonpalindromic. The Lean necessary theorem needs only the nonpalindromic first sum, so it applies to every return in that source definition.

`PaperX07Rigidity.return_length_at_least_three` proves that any positive-length return satisfying those source and target conditions uses at least three additions. `shortest_return_classification` combines minimality and rigidity for every return using at most three additions. The separately registered [PaperX07ShortReturns](three-addition-return-construction.md) supplies actual examples at each `h>=3`, with all four terms nonpalindromic; together these settle the claimed minimum and its complete endpoint classification.

## Source argument and Lean endpoints

| Paper step | Formal implementation | What is proved |
|---|---|---|
| Guarded source and first exit | Existing `X07GuardBridge` plus `actual_exit_data` | Every nonpalindromic exit has full quotient width, positive mirror difference, residue zero modulo nine, and the exact first actual sum. |
| Padded blocks and borrows | `Padded.lean` | Arbitrary block reversal, reversal involution, complement identities, canonical ordinary reversal and the complete predecessor borrow across any number of trailing zeroes. |
| Matching outer digits | `mirror_difference_width`, `mirror_difference_reverse_bounds` | Exact `10^z` divisibility gives `h>=2z+2`; both the difference and its reversal are positive multiples below `K=10^(h-z)`, with the required leading-digit bound. The one-central-digit case is explicitly excluded. |
| Second addition | `actual_second_step`, `mirror_scalar_data` | The actual sum is `Z=11H^2-(H-1)P-11K`, with `P=10R_h(delta)-delta`, `C=11K-P`; all bounds, residues and exact trailing-zero counts for `P,C` are proved. |
| Canonical second iterate | `canonical_exit` | Actual numerical bounds and the exact balance give `Z=aH^2+bH+H-c`, with `1<=a<=10`, `b<H`, `0<c<H`, and the paper's top-block relation. |
| Third addition and carry parameter | `ThirdStep.actual_third_step`, `actual_return_parameters` | Ordinary reversal at a one- or two-digit head gives the exact `J,G` formula and an integer `r` with both return equations and both residues. All width-based quotient bounds are also proved from the actual integer. |
| First trailing-zero scale | `UElimination.valuation_zero_of_source_return` | The whole `U>1` branch is impossible. The head, reversal corrections, divisibility `U | TQ`, unit residue, exponent bound and final contradiction are derived, rather than assumed. |
| Forced head and units | `zero_scale_head` | The exceptional two-digit head is excluded using an actual width lower bound; the remaining case forces `delta%10=ell=a=5` and `b+6=c`. |
| Second trailing-zero scale | `VReversal.lean`, `zero_scale_return_data` | Exact borrow identities supply both scalar equations. The large-scale estimate comes from matching outer digits of the actual inner word. The only remaining scales are `V=T=10`; the quotient and canonical palindromic inner word follow. |
| Minimality | `Minimality.one_addition_no_larger_guard`, `two_additions_no_larger_guard`, `no_guard_return_before_three` | No actual one- or two-addition guarded return to any larger exponent exists. The proof uses the target charge-two guard and covers all widths. |

The arithmetic module isolates integer elimination lemmas, but none is presented as a substitute for the actual-orbit statement. The public root constructs their hypotheses from canonical decimal semantics. No local carry check, numerical recurrence, value equality, nonzero trailing-digit assumption or fixed-width enumeration is taken as an unproved premise.

## Verification and exact scope

The package has 15 Lean modules and 22 registered endpoints, rooted at `P196.RenewalSourceObstructions.SourceRigidity.Main`. The complete root builds under Lean 4.19.0 with Std only. Its five public theorem axiom reports contain only the permitted `propext`, `Classical.choice` and `Quot.sound`. The repository's official verification and independent kernel replay remain the publication gate.

This establishes the universal necessary classification, including the paper's palindromic inner-word consequence; it does not assert that every candidate satisfying those necessary conditions yields a return. Its minimality endpoint proves precisely the guarded-return statement, using the required `Q%9=2` condition. The stronger unrestricted larger-repunit-divisor census is now independently proved in [PaperX07SecondDivisors](first-two-exit-repunit-divisors.md), including the unique second-sum multiplier 555 and all five source inputs.

[PaperX07NextExit](next-exit-after-shortest-return.md) now derives the exact guarded next-exit chain from every classified shortest return and excludes another three-addition return there. [PaperX07Predecessors](actual-predecessor-restrictions.md) now proves the actual predecessor calculations, preceding-return length bounds and both next-exit nonrestart conclusions in Sections 6–7 of AgentY13X07Renewal. [PaperX07PalindromicSources](palindromic-count-source-construction.md) now proves the entire arbitrary palindromic-count source construction and applies the predecessor restrictions to every alternative guarded realization. Neither this package nor the explicit three- and eleven-addition construction packages prove indefinite repetition or the existence of a decimal Lychrel number.
