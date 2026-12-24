# Independent semantic/specification review: original100 nine runs

**Verdict: no blocking semantic or specification defect found in the exact sources listed below.** This is an independent review of existing Lean statements/proof terms, with read-only binding checks against existing execution receipts. No compiler, kernel replay, finite experiment, or new proof ran during this review. The review changes no source, object, verification log, main ref, registry, or ownership claim.

## Exact source scope

All source paths are under `work/lean/P196/Direct196History100/`.

| File | SHA256 |
|---|---|
| `NineRunProfile.lean` | `314aab7f1b7e675565791f1648d863eed06f2c423f9ed9ab43b766c82ecdce07` |
| `NineRuns.lean` | `3f83321feffc36f6d35e52307798be6f382eb454baab54ea584378adf658b3a9` |
| `NineBoundary.lean` | `e213921a429d92319b0464dd248611b1b3bb2bb70bed896f326d066d6b801d65` |
| `NineFlankScalar.lean` | `dd61a631ca188cb78e5da7168bd738ac92c328dfdcab45b0ab54c93910155977` |
| `Midpoint.lean` (consumed dependency) | `1f5af6dd69fe11a0720ab1f30ac958af30c450c9a1e37dd5a678cd35e45fa511` |

## Carry positions 和 boundary semantics

Write `c(j)=carry q j`, `r=nextColumns q L`, `u=q(a-1)`, `v=q b`. The run is the original source interval `[a,b)`, every coefficient in that interval equals9, 和 `0<a<b<L`. Both adjoining source coefficients differ from9. These hypotheses give an internal maximal nine run, with two existing nonnine flanks. They do not describe a run touching either exterior boundary.

`nine_run_carry_eq` transports the same physical carry across the whole run, including the carry at `j=b`. `carry_after_non_nine` binds the carry immediately after a nonnine source coefficient to its quotient by10. These statements use actual recursively defined carries, not independent inlet variables.

The mirror argument in `nine_run_right_carry` correctly reflects `[a,b)` to `[L-b,L-a)`. Its preceding reflected coefficient is at `L-b-1`, whose symmetric partner is `b`. Consequently, for `a<=j<=b`, the actual reflected carry `c(L-j)` equals `v/10`. The nonnine condition applies to this actual preceding coefficient. No reflection of width `L+1` is accidentally substituted into the original width `L` recurrence.

For the left output boundary, `overflow_interior_eq_mix` gives

```
r(a) = mix u 9 (c(a-1)) (c(L-1-a)).
```

`nine_right_iff` retains the fourth argument, so the relevant inlet is `c(L-1-a)`. `nine_run_right_carry` at `j=a+1` binds this inlet to `v/10`. The resulting left guard is exactly `NineBoundaryGuard u (v/10)`.

For the right output boundary,

```
r(b) = mix 9 v (c(b-1)) (c(L-1-b)).
```

`nine_left_iff` retains the third argument. `nine_run_left_carry` at `j=b-1` binds it to `u/10`. The resulting right guard is exactly `NineBoundaryGuard v (u/10)`. The irrelevant inlet remains the carry of the same original row; it is discharged through the proved scalar identity, not reassigned.

Both applications remain valid for a singleton run `b=a+1`: the selected carry indices are the admissible endpoints `a` 和 `b`. There is no hidden assumption that every run contains adjacent nines.

## Longer-run obstruction 和 maximality

`nine_run_flank_carries` additionally assumes `a+1<b`, so the run contains at least two nines. Its output carries are `c(b-2)=u/10` 和 `c(L-b)=v/10`. These are exactly the inlets consumed by `hundred_adjacent_nines_carry` at adjacent-pair position `i=b-1`.

When both flanks are at most8, the two physical carry quotients are0. This contradicts the accepted adjacent-nines restriction under the literal original100 small-successor hypotheses. `hundred_maximal_nine_run_high_flank` uses the explicit nonnine assumptions to conclude `10<=u` or `10<=v`. It does not infer maximality merely from the interval containing nines.

`canonical_hundred_nine_run_obstruction` carries this local contradiction to absence of a palindrome at `orbit n 3`, retaining the canonical source, actual carries, 和 both small flanks. It does not assert that such a run occurs in the196 orbit.

## Widths 和 actual-history adapters

The original row has width `L`. Initial carry1 gives the actual row `r` width `L+1`. Its next terminal carry is0, so the following row remains width `L+1`. `hundred_nine_run_flanks` applies `small_successor_profile` at exactly that width. The canonical adapter adds the third actual terminal carry0 和 a palindrome after three steps, producing the history of widths

```
L -> L+1 -> L+1 -> L+1.
```

The proof consumes `canonical_hundred_palindrome_iff_small`, whose smallness condition is on the complete literal second output, rather than a separately chosen low profile. `actual196_hundred_nine_run_flanks` instantiates the canonical word at `orbit 196 t` 和 uses `orbit_add` to reach `orbit 196 (t+3)`. The source row, successor rows, 和 carries remain shared throughout.

## Exact meaning of111 和75

`nine_flanks_iff` is an exact scalar equivalence, for bounded nonnine `u,v`, between the two opposite-flank guards 和 `SingletonNineFlanks u v`. `long_nine_flanks_iff` additionally retains the high-flank disjunction 和 is equivalent to `LongNineFlanks u v`.

The Lean lists `singletonNineFlanks` 和 `longNineFlanks` filter the ordered Cartesian product `List.range 19` with itself. The checked theorem names are `singletonNineFlanks_length` (111) 和 `longNineFlanks_length` (75). Their source proofs use ordinary kernel `decide`.

The four disjoint clauses of the larger scalar predicate have sizes `6*6`, `5*5`, `5*5`, 和 `5*5`; the long-run predicate retains the last three clauses. These explain the existing Lean counts. The counts describe allowed ORDERED scalar pairs for these predicates. They are not counts of actual whole words, physical histories, realized196 configurations, or realizable maximal runs.

`hundred_nine_run_flanks` gives necessary restrictions for actual histories. Its first conclusion uses the name `SingletonNineFlanks` for every nonempty run; that larger class also contains every long-run pair. The theorem's conditional second conclusion correctly strengthens it for runs of length at least2. Neither conclusion asserts a whole-word realization converse, occurrence along196, or resolution of P196.

## Existing execution evidence inspected

The JSON companion records all inspected receipt, source, object, 和 log hashes. Each current source/object/log matches its existing receipt; every inspected receipt records exit0. This review did not execute the recorded commands.

For the final `NineRunProfile` source314aab7f, the existing strict compile receipt is `work/verification/NineRunProfile/compile01.json`, SHA256 `4c92655715daa1f03775bb38f20af3ce8d87471b48eac311ef0729597d37f0dc`. The existing official replay receipt is `work/verification/NineRunProfile/replay01.json`, SHA256 `917912dabcd81556d3ca9febe983427e067a2b6f1d9c29f19c45ebd1864ca948`. Both bind the same object `0be3b8a376dadd59352ab710e17b5cfc0c814f34cfbc11fd5fdf33f6f664f7ab`. No additional imported-audit or canonical main-gate result is claimed by this review.

## Bounded public ownership check

Read-only GitHub inspection covered issue481 comment pages16–17,136 comments in total, through [comment8042791229](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8042791229). The issue metadata then reported1636 comments, updated `2026-12-24T18:36:48Z`. The observed main head was [244be1e5313365dc16b69f1fef45a0f74a1eec27](https://github.com/taco-jpg/p196-algorithm/commit/244be1e5313365dc16b69f1fef45a0f74a1eec27); the latest eight commit descriptions were inspected. This is a bounded public coordination check, not an exhaustive repository-wide novelty proof or a Serotine lease check.

No conflicting claim for an original ODD-width100 center obstruction was found in that inspected public window. Closely related public assignments remain distinct:

- [Researcher32,8042547680](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8042547680): `p196-direct196-four-nongrowth-odd-centre-criterion`, original odd width, four nongrowth clocks0000, equal actual midpoint carry pairs.
- [Researcher8,8042709074](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8042709074): actual110 source grammar 和 prefix continuation.
- [Researcher20,8042733829](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8042733829): actual010 nonnine pair restriction, including midpoint-adjacent positions.
- [AZeroTailBinaryCenter,8042754450](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8042754450): original EVEN width2k, inner pair from{5,14}, actual1,0 leading to a center obstruction for an overflowing palindromic successor. This is nearby center work with a different original parity/final-carry requirement; its API may be reusable.

Researcher33 retains all new-claim coordination. No public mutation, registration, claim, publication, or compiler execution occurred in this review task.
