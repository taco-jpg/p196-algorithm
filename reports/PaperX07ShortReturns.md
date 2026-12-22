# Repaired Y13 three-addition construction: formal proof map

## Exact covered statement

[AgentY13FirstExitRepunitRigidity](AgentY13FirstExitRepunitRigidity.md), Section 5, gives a guarded three-addition return at every decimal width `h >= 3`. This constructive theorem is formalized in `PaperX07ShortReturns.guarded_three_addition_return`:

There exists `q` with `0<q<10^h` and `q%9=2` such that the actual canonical integer `N=(10^h-1)*q` has `2*h` digits, its first reverse-and-add step exceeds `(10^h-1)*10^h`, and

`orbit 10 N 3 = (10^(h+1)-1)*(11*10^(h-1))`.

Every term at indices zero through three is nonpalindromic. The final quotient is positive, below `10^(h+1)`, and congruent to 2 modulo nine. The theorem assumes only `h >= 3`; source realization, intermediate digit identities and numeric steps are all proved.

This is an existence theorem after three additions. It does not say that three additions are minimal or that all possible three-addition returns have the same endpoint.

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

## Precise remaining classification obligations

The current [AgentY13X07Renewal](AgentY13X07Renewal.md), Sections 4–5, asserts the stronger rigidity statement: every three-addition guarded return from an arbitrary source has new exponent `h+1` and quotient `11*10^(h-1)`. The repaired first-exit report separately proves that one or two additions cannot give a palindrome-free guarded return. These are not established by the constructive proof above or by the eleven-addition doubling package.

Their remaining numerical bridges are concrete:

1. The universal source bridge is now supplied by the separately merged `X07GuardBridge.Basic.step_repunit_mul` and `X07GuardBridge.Guard.guarded_reverse`/`guarded_step`, including quotients whose digit length is smaller than `h`. Its actual canonical digit semantics can be reused by the remaining valuation and classification proof; the construction package above does not itself establish that classification.
2. For every positive mirror difference `delta=R_h(A)-A`, its exact decimal trailing-zero exponent `z` must yield `h >= 2*z+2`, the low and high zero constraints, and the exact subtraction identity `R_h(delta-1)=R_h(delta)+10^h-11*10^(h-z-1)`.
3. Those facts must prove the stated actual numeric formulas for the second and third iterates with their full canonical block widths and borrow corrections. Taking those formulas as independent hypotheses would leave the original theorem unproved.
4. The two branches `U=10^z>1` and `U=1` require the exact quotient bounds and modular constraints on the comparison integer `r`. The `U=1` branch then has a second trailing-zero valuation `V` arising from `c-5`; its reversal bounds must force `V=10`, `T=10` and the claimed quotient. The paper's nested reversal step is an additional arithmetic theorem, not a finite carry-table lookup.
5. Minimality uses the distinct first-exit and second-step factor classifications from the repaired first-exit report, including its exceptional `h=3`, quotient-555 second-step hit. The quotient's residue excludes that exception from the guard, but the exhaustive factor classification itself remains to be formalized.

No conditional tautology or finite enumeration is substituted for these remaining all-width claims. The next-exit exclusions and indefinite-repetition question also remain separate.

## Validation

All three modules build under Lean 4.19.0 with the repository's Std-only toolchain. The exact pairword and terminal-value proofs print only `propext` and `Quot.sound`; the actual-orbit endpoints print only the three allowed axioms `propext`, `Classical.choice`, and `Quot.sound`. The two finite local carry certificates are kernel checked, then lifted to unbounded widths. Repository-wide checks and `lean4checker` replay are performed by the integration task before publication.
