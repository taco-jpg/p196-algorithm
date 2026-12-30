# Remaining150 persistent-column DP: independent source/math review

## Verdict

PASS for exact program `3b3bb32996f3bc1e823d1d5901b694e6f3361a94` and pre-invocation boundary `470640ee9c793157b42cefb8c266423b1b81baad`, as a computational feasibility query over the exact saved DAG. The full function, all inner functions, every state field and both return classifications were read. The verdict was sent to the parent before its sole query. The reviewer did not invoke the program, selected lift, transition model, enumeration, native proof or original-artifact intake.

No source or mathematical blocker was found. The qualification is essential: a negative actual-cap conclusion still needs exact finite partial-edge/guard completeness certificates, including verified reuse of the prior100-source through45 closure. Positive masks represent partial-prefix paths, not complete caps.

## Exact inputs and static coverage

The program uses `d28845cb5f2c91f06c0fdbfc08d9fdc8d7f2c5ee.source_stages`, the150 surviving parameter records from `5775f5ba8a65fcd717fb680cb224f7e59d25d2fb`, and all8898 nodes of the prior selected lift `800d7a8a0604cd2ee062dd2e1e7aed8864368853`. The literal8-by20 leftRows table matches exact Spec `de7351243e4138128234e625253cd72c0a45e6e8`.

The independent static utility completed332261 structural/source assertions without evaluating transition arithmetic. It checked32 stages,52955 saved old-row records,87045 saved edges, all8898 prior row projections, all150 current labels, and the full literal input binding. There are755 repeated row aliases across these stages; the program retains their separate old indices.

The finite allocation bound is1006145 phase/index/extra memo states and at most2006856 new nonterminal carry attempts before prior-cache savings. These are structural bounds, not new feasibility results.

## Persistence of the added coefficient

For old source prefix `p`, added actual coefficient `q`, and actual inward bit `eta`, the old-prefix inward carry is exactly

`c = (q+eta)/10`.

The source low carry at the added coordinate is

`L = (norm p (leftLow t (cut t))).2`.

The program's exact formula is byte-identical to the previously reviewed selected lift:

- odd phase, clock0: `(q+L)%10 + (q+eta)%10`;
- even phase, clock1: `(q+L)%10 + (p.last+c)%10`.

These are the same last-coordinate formulas exposed by the accepted partialRaw/physical APIs. Every old source prefix through the last evaluated phase52 is nonempty. Dropping `advance t` shortens the old prefix and the extended prefix together, leaving exactly one additional retained coordinate. The next value remains in0..18.

For bases0/80/160, phase mod8/mod4/mod2 and cut modulo20 agree with the normalized phase. The horizon ends at53, so the actual offsets do not cross240.

## Sound reuse of all8898 dead states

Let D_t be the prior extended row family at phase t. The old closure starts at22 and ends with D_45 empty. Its finite source obligations quantify both actual carry values and show that every original partialEdgeB successor satisfying the exact extendedGuard lies in D_(t+1).

Once those obligations are verified, backward induction makes every member of every D_t impossible under the same future guards. This fact does not depend on which initial root reached that member. Therefore another root can safely stop when it reaches the same phase, old-row index and extra coefficient.

The new program checks each prior node against the unchanged saved row plus its extra coefficient, checks uniqueness, and imports exactly8898 such states. It does not import merely a row index or a carry-masked subset. Phase remains part of the key, and each old-row alias remains distinct. No extra label-dependent assumption from the old selected root enters that through45 closure.

This is reuse of an existing source-qualified computational closure. It is not a claim that the prior100 pending finite sources have already passed native Lean verification.

## Memoization and complete negative exploration

The recursive phase strictly increases by one. Consequently a state marked visited on entry cannot be encountered again while its own evaluation is still unfinished; the graph has no recursive cycle. Later cache hits see a completed result.

For a fresh nonterminal state, both eta=0 and eta=1 are considered before returning false. A true branch may stop early, but its chosen eta is retained in witness_eta_one. All19 possible initial actual coefficients are queried for every root. Terminal phase53 is accepted freely, adding no unrecorded tail condition.

Masks use only bits0..18. Their maximum is0x7ffff, so all JavaScript bitwise operations and popcount remain nonnegative and exact within signed32-bit arithmetic. The slot key2*i+c is also an exact small integer.

An absent saved prefix edge is treated as computationally dead. That absence is not itself an accepted Lean premise. New negative cap theorems must establish coverage using the exact inherited guards and original partialEdgeB. Conditional historical restrictions, if used when formalizing a particular late branch, must retain the same branch provenance; row aliases must not be silently merged or replaced by a weaker unproved table.

## Width13 and the25 boundary cases

The accepted exact API is W20ScalarT240.caps_scalar_tail in the Tail source `97668da27ed54afada5cd9f98cce6cf5fdbc9d4f`:

`tailDigit width (rows.getD t []) = scalar t`.

Here `tailDigit width Q = Q.getD (width-1) 0`. If width=12 at actual phase b+22, the given last retained coordinate y must therefore equal scalar(b+22). The exact Spec yields:

| Base b | scalar(b+22) | Only possible width12 y |
|---|---:|---:|
| 0 | 2 | 2 |
| 80 | 8 | 8 |
| 160 | 14 | 14 |

With the original width>=12 premise, y outside{2,8,14} forces width>=13. This covers125 of the150 saved roots. The remaining25 consist of9 roots with y2,7 with y8 and9 with y14. Even those retain a width12 case only at their matching base.

The output field excluded_requiring_width12_resolution and the qualification preserve this distinction. The counter named excluded_width12_boundary counts width13-negative roots that still need a separate boundary resolution; it must not be read as an already proved width12 exclusion. Construction's independent width>=23 premise supplies width13 for all150 candidates.

## Scope and later work

The full source/API comparison retains27 complete Lean declarations, the current and earlier full programs, exact guards, and the source-only current selected-width proof as a reference pattern. No private lemma is promoted into a new public API.

The parent subsequently reported its one713ms query and saved result `d5e9fa65544e5cf19fa7b282b784d9355fa9faff`. That execution and its result are parent-owned and were not replayed or used to generate this pre-invocation source verdict. The new PrefixTreeUnion helper and any extracted negative-state certificates require their separate source/API reviews.
