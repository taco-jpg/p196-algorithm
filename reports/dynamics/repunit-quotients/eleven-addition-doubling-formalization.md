# X07 eleven-addition doubling: formal proof map

## Exact original claim covered

The headline doubling claim in [AgentY13X07Renewal](repunit-quotient-eleven-step-exponent-doubling.md), Sections 2–3, is now formalized: for every even exponent `h >= 42`, there is a guarded input `N=(10^h-1)*q` with `0<q<10^h` and `q%9=2`, its very first addition exits the old guard, and eleven ordinary decimal reverse-and-add steps reach `17039*(10^(2*h)-1)`. Every term from the initial input through the final endpoint is nonpalindromic. The final quotient 17039 satisfies the guard at exponent `2*h`.

The theorem uses the repository's actual canonical `Agent120.Neutral.digits`, `step`, `orbit` and `IsPal`. Neither source realization nor a desired orbit equality is a hypothesis. Its only hypotheses are the stated lower bound and evenness of `h`.

## Statement-to-endpoint map

| Paper component | Lean endpoint | Exact strength |
|---|---|---|
| Repeated block insertion, Section 3 | `pump_run`, `row_step` | Every finite `List Bool` of X/Y blocks, without a length bound or symmetry assumption, supports all ten literal row transitions. |
| Numeric interpretation | `row_orbit` | Ten actual ordinary additions from the value of row zero reach row ten. The value of row zero is already the first sum of a realizing input. |
| Terminal nines and repunit | `terminal_actual_digits`, `row_ten_value` | Exact canonical terminal digits and the symbolic value `17039*(10^len(row0)-1)`, for arbitrary block strings. |
| Construction of signed-difference source | `source_digit_pairword`, `source_pairword` | Explicit digit construction with count list consisting of `u` zeroes, `v`, `u` zeroes has exactly the entire row-zero pair word. |
| Genuine decimal source and guard | `source_actual_digits`, `source_factorization`, `source_guard` | Canonical input, actual product `(10^h-1)*q`, positive quotient below `10^h`, residue 2 modulo 9. |
| Last guarded source / exit addition | `source_exits_guard` | The first sum is strictly greater than `(10^h-1)*10^h`, beyond every quotient permitted by the old guard. |
| Eleven-addition identity | `source_eleven_additions` | For every `u,v >= 0`, the explicit source reaches the claimed repunit multiple at exponent `2*(14+16*u+6*v)`. |
| Safety through both endpoints | `source_all_nonpal` | Every orbit index `0 <= t <= 11` is nonpalindromic, including the source and terminal value. |
| Width coverage | `covered_widths` | The choices `u=0,1,2` cover every even `h >= 42`. |
| Complete doubling theorem | `guarded_eleven_addition_doubling` | Conjunction of all source, exit, numeric return, safety and endpoint guard statements, quantified over every stated width. |

## How the finite table supports an unbounded theorem

The local data give four exact runs per row edge: the exterior prefix, the X loop, the Y loop and the inner suffix. `runCheck_sound` proves the supplied binary upper-carry path is an actual `MultiCounterJunction.TRun`. `pump_run` then inducts over the entire arbitrary block string. It composes these runs and invokes the existing `transducer_sound` theorem for the ordinary numeric step and a witnessed digit mismatch.

This proof handles two details that cannot be omitted from the paper-to-Lean translation. When there is no overflow, the stored lag digit is irrelevant, although the transducer still updates it; `PortEq` records exactly the information that remains relevant. On rows 2→3 and 7→8, an odd input with overflow adds the centre output to the target half-word. `TargetShape` verifies that full target shape instead of treating it as an ordinary centre symbol.

## Explicit canonical input

Let `c=(4+5*u+6*v)%9`, `a=min c 4`, and `b=c-a`. Let `Eplus=[0,0,0,9,6,0]` and `Bplus(v)=[7] ++ Eplus^(v+1) ++ [0]`. In least-significant-first order the complement block is

`A=[7,a,b] ++ Bplus(0)^u ++ Bplus(v) ++ Bplus(0)^u ++ [2+b,5+a,0]`.

Its length is `h=14+16*u+6*v`, every digit is between zero and nine, its final digit is zero, and its digit sum is `36+44*u+15*v+2*c`, congruent to 8 modulo nine. The source digits are `A ++ map(9-·) A`, a canonical decimal word with last digit nine. With `q=10^h-val(A)`, the value of this word is exactly `(10^h-1)*q`. The source pair word matches row zero with block string `Y^u X^v Y^u`; `naturalHalf_eq_row` proves the cut-rotation identities needed for that equality.

For the width coverage, `u=0` gives `14+6*v`, `u=1` gives `30+6*v`, and `u=2` gives `46+6*v`. These represent residues 2, 0, and 4 modulo six and cover the first eligible widths 44, 42, and 46 respectively, then all later even widths.

## Companion formalizations and limits

The separate universal three-addition classification in Sections 4–5 and shortest-return minimality are now proved in [PaperX07Rigidity](universal-three-addition-rigidity.md), with actual source/target guards and the ordinary orbit as its public premises. The [PaperX07ShortReturns](three-addition-return-construction.md) package supplies examples at every `h>=3`. These results are independent of the eleven-addition construction above.

[PaperX07NextExit](next-exit-after-shortest-return.md) now formalizes the exact next-exit chain after every shortest return and excludes a second three-addition return there. [PaperX07Predecessors](actual-predecessor-restrictions.md) now proves the actual predecessor exclusions, exact preceding-return length bounds, and both next-exit nonrestart conclusions in Sections 6–7, including existence of the next exit and a direct bridge from the constructed eleven-addition sources. [PaperX07PalindromicSources](palindromic-count-source-construction.md) now completes the source's construction for every arbitrary nonempty palindromic count list. It proves the literal signed word and least-residue adjustment, and proves that every other bounded realization has the same actual first sum. Its actual prefix bridge extends the history and nonrestart conclusions to every guarded realization of the entire family. This package's frozen two-parameter construction remains sufficient for the full all-even-width existence theorem; its unrestricted block-string transition theorem is reused by the new package.

No indefinite repetition or decimal Lychrel existence is claimed. The paper itself explicitly says that the eleven-addition family cannot simply restart after its next guarded exit.

## Validation

All six modules build with Lean 4.19.0 and the repository's Std-only dependencies. The main endpoints print only `propext`, `Classical.choice`, and `Quot.sound`; the symbolic terminal-value theorem requires only `propext` and `Quot.sound`. Finite carry certificates are checked with `decide +kernel`, followed by ordinary inductive proofs over unbounded block strings and width parameters. The registry fragment lists the exact public endpoints; repository-wide verification and `lean4checker` replay are run by the parent integration task.
