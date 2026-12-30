# Repaired Y13 three-addition construction: formal proof map

## Exact covered statement

[AgentY13FirstExitRepunitRigidity](dynamics/repunit-quotients/repunit-quotient-three-step-return.md), Section 5, gives a guarded three-addition return at every decimal width `h >= 3`. This constructive theorem is formalized in `PaperX07ShortReturns.guarded_three_addition_return`:

There exists `q` with `0<q<10^h` and `q%9=2` such that the actual canonical integer `N=(10^h-1)*q` has `2*h` digits, its first reverse-and-add step exceeds `(10^h-1)*10^h`, and

`orbit 10 N 3 = (10^(h+1)-1)*(11*10^(h-1))`.

Every term at indices zero through three is nonpalindromic. The final quotient is positive, below `10^(h+1)`, and congruent to 2 modulo nine. The theorem assumes only `h >= 3`; source realization, intermediate digit identities and numeric steps are all proved.

This package proves existence after three additions. The separate [PaperX07Rigidity](dynamics/repunit-quotients/universal-three-addition-rigidity.md) package now proves that three additions are minimal and that every possible three-addition guarded return has this endpoint form.

## Construction and numeric bridge

Choose any palindromic digit word `C` of length `h-2`, with each digit less than ten and digit sum 3 modulo nine. Put `A=[5] ++ C ++ [0]`, in least-significant-first order. The source digit word is `A ++ map(9-·) A`, and its value is proved to be `(10^h-1)*(10^h-val(A))`. This word is canonical: its most significant digit is nine, and every digit is valid. The quotient satisfies the source guard because `val(A)%9=8`.

The source pair word has half `[14] ++ 9^(h-2) ++ [4]`. It depends only on `h`, so every allowed interior follows the same three-addition segment. Writing `k=h-3`, the two remaining actual reverse-and-add steps are certified by these coefficient halves:

| Row | Half | Centre | Meaning of its value |
|---|---|---|---|
| 0 | `[14,9] ++ 9^k ++ [4]` | none | First sum of the actual source |
| 1 | `[5,4] ++ 9^k ++ [14]` | 8 | Second sum |
| 2 | `[10,9] ++ 9^k ++ [8]` | 18 | Third sum |

Each literal edge has a fixed prefix, a neutral-nine carry loop, and a fixed suffix accepted by the existing exact two-ended transducer. The `PaperX07Renewal.pump_numeric` theorem lifts the local paths to every natural `k`.

The final canonical digits are proved to be, least significant first,

`0^(h-1) ++ [9,8] ++ 9^(h-1) ++ [0,1]`.

Their symbolic value is exactly the required repunit multiple. The source has unequal outer digits; the two transducer edges witness nonpalindromicity of their inputs; and the terminal digit word has unequal first and last digits.

For existence at each width, an odd interior length uses a central 3 with equal zero padding. An even interior length uses central 66 with equal zero padding. Both have the required residue, and `middle_exists` proves the exact length, symmetry and digit bounds for every width parameter.

## Endpoints

| Claim | Endpoint |
|---|---|
| Every-width carry transitions | `row_step`, `row_two_steps` |
| Exact terminal digits and value | `final_actual_digits`, `final_value` |
| Canonical physical source | `seed_actual_digits`, `seed_pairword`, `seed_factorization` |
| Source guard and first exit | `seed_guard`, `seed_exits` |
| Entire three-addition segment | `three_steps`, `four_terms_nonpal` |
| Guard at the new exponent | `return_quotient_guard` |
| Every `h >= 3` | `guarded_three_addition_return` |

## Universal classification now separately formalized

[PaperX07Rigidity](dynamics/repunit-quotients/universal-three-addition-rigidity.md) proves the stronger statement from [AgentY13X07Renewal](dynamics/repunit-quotients/repunit-quotient-eleven-step-exponent-doubling.md), Sections 4–5: every actual three-addition guarded return from any nonpalindromic last guarded input has `h>=3`, new exponent `h+1`, and quotient `11*10^(h-1)`. It also proves that the actual exit difference ends in five and determines an ordinary palindromic inner word with exact length `h-1`.

The universal source bridge comes from `X07GuardBridge`; the new package proves the matching-outer-digit valuation bound `h>=2*z+2`, complete predecessor borrows, actual second and third integer formulas, canonical block widths, both trailing-zero eliminations, and all quotient bounds. None of those identities is assumed in its public theorem.

Its `Minimality.no_guard_return_before_three` proves the required no-return statement for one or two additions at every width, using the target's charge-two guard directly. The repaired first-exit report's stronger unrestricted larger-repunit-divisor census is now independently proved in [PaperX07SecondDivisors](dynamics/repunit-quotients/first-two-exit-repunit-divisors.md), including the exceptional second-step quotient 555 and all five source inputs. The final next-exit recurrence and no-three-addition restart are now formalized in [PaperX07NextExit](dynamics/repunit-quotients/next-exit-after-shortest-return.md). [PaperX07Predecessors](dynamics/repunit-quotients/actual-predecessor-restrictions.md) separately proves the literal predecessor exclusions and both next-exit nonrestart results. [PaperX07PalindromicSources](dynamics/repunit-quotients/palindromic-count-source-construction.md) completes the arbitrary palindromic-count doubling construction and connects every guarded realization to those obstructions. Indefinite repetition remains open.

## Validation

All three modules build under Lean 4.19.0 with the repository's Std-only toolchain. The exact pairword and terminal-value proofs print only `propext` and `Quot.sound`; the actual-orbit endpoints print only the three allowed axioms `propext`, `Classical.choice`, and `Quot.sound`. The two finite local carry certificates are kernel checked, then lifted to unbounded widths. Repository-wide checks and `lean4checker` replay are performed by the integration task before publication.
