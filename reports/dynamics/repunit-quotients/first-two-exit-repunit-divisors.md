# First two X07 exit sums: complete repunit-divisor classification

## Exact public claims

This package formalizes the complete divisor census in Sections 1–4 of the repaired [AgentY13FirstExitRepunitRigidity](repunit-quotient-three-step-return.md). The public statements use ordinary decimal reverse-and-add `S`, the actual X07 source guard `0<q<10^h`, `q%9=2`, and the condition that the next quotient exits its old guard. The larger repunit exponent satisfies `k>h`.

| Actual sum | Complete larger-repunit divisor classification |
|---|---|
| First sum `Y=S((10^h-1)*q)` | `(10^k-1) | Y` iff `k=2h` and `Y` is palindromic. In that case `Y=10^(2h)-1` and the multiplier is one. |
| Second sum `Z=S(Y)`, assuming `Y` nonpalindromic | `(10^k-1) | Z` iff `h=3`, `k=4` and `q` belongs to the exact set `{965,884,713,632,551}`. |

Every exceptional source has `Y=1494504` and `Z=5549445=(10^4-1)*555`. All five inputs satisfy the actual source guard and exit condition. The quotient 555 has residue six modulo nine.

The second target multiplier has no guard assumption. In particular, neither its residue nor a numerical size bound is supplied by the public theorem. Its positivity and the required bounds are derived from the actual sum. This closes the stronger divisor-census obligation that the separate [PaperX07Rigidity](universal-three-addition-rigidity.md) guarded-return minimality theorem deliberately left open.

## All-width proof

The package reuses the frozen `PaperX07Rigidity` canonical source, complete borrow, valuation, and actual second-step identities. It introduces no alternative decimal dynamics.

For the first sum, an unrestricted factorization forces `Q+H=F` and `(T-1)Q=H-1`, where `H=10^h` and `T=10^(k-h)`. If `k-h<h`, divisibility forces matching low outer blocks of the actual source complement. The existing `mirror_difference_width` theorem then bounds its difference below `H/T`, contradicting the factor equation. Therefore `k-h=h`, `Q=1`, and the actual first sum is palindromic.

For the second sum, the actual scalar equations first eliminate every positive trailing-zero valuation. The remaining bounds force comparison parameter five and exponent increment one. The multiplier and scalar block satisfy

`9*Q=5*(10^h-1)` and `9*C=5*(10^(h+1)-1)`.

The source residue then gives `h%9=3`. This residue step uses the proved identity `10^n%81=(1+9*n)%81`.

The width obstruction uses actual digit blocks. If a padded word has low digit `a`, high digit `b`, and inner word `v` of length `m`, its signed mirror difference is

`D_(m+2) = (a-b)*(10^(m+1)-1) + 10*D_m(v)`.

For a positive difference ending in a nonzero digit `f`, the proof forces outer coefficient `10-f` and both sharp bounds. Applying the literal stripping identity twice to the scalar difference required by a second-step factor produces a positive inner difference ending in six that violates its forced upper bound. Every width above three is thereby excluded without a finite width search.

At width three, the inner digit cancels, forcing the actual source difference to equal 495. Literal outer digits and the source charge determine exactly five input quotients. The corresponding concrete converse sums are kernel checked. These five checks follow the unbounded width classification; they do not replace it.

## Main endpoints and modules

| Endpoint | Scope |
|---|---|
| `first_factor_classification` | Exact exponent, multiplier, palindrome and all-nines value at the first exit. |
| `larger_first_repunit_divisor_iff` | Complete first-sum divisor equivalence. |
| `second_factor_classification` | Exact width, exponent, unrestricted multiplier, source set and both ordinary sums. |
| `larger_second_repunit_divisor_iff` | Complete second-sum divisor equivalence. |
| `exceptional_inputs_complete` | Actual guard, exit, nonpalindromic first sum and factorized second sum for every listed source. |
| `positive_difference_outer`, `nested_difference_impossible` | Actual padded outer-pair semantics and the all-width contradiction. |

All endpoints above use namespace `PaperX07SecondDivisors`. The eight modules are `SignedOuter`, `Width`, `Inputs`, `Source`, `FirstExit`, `ScalarInt`, `Scalar`, and `Main`. The registry lists 16 endpoints.

## Verification and remaining scope

The full root builds under Lean 4.19.0 with Std only. All five public theorem axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`; the five-input converse requires only `propext` and `Quot.sound`. The scalar wrapper's modular arithmetic is isolated so it builds within the repository memory budget. Repository-wide rule checks and independent kernel replay remain the publication gate.

The report's three-addition existence claim is already formalized in `PaperX07ShortReturns`; universal three-addition rigidity and minimality are formalized in `PaperX07Rigidity`. The final next-exit recurrence and no-three-addition restart are separately formalized in [PaperX07NextExit](next-exit-after-shortest-return.md). The predecessor-prefix calculations and actual nonrestart consequences in AgentY13X07Renewal Sections 6–7 are separately formalized in [PaperX07Predecessors](actual-predecessor-restrictions.md). [PaperX07PalindromicSources](palindromic-count-source-construction.md) separately completes the full palindromic-count source construction and every alternative guarded realization in the renewal report. Indefinite repetition and decimal Lychrel existence remain outside these packages.
