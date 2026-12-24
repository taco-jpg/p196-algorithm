# Accepted tenth-predecessor classification and exact control core

This checkpoint publishes the three genuinely accepted subresults of [run 51664353056](https://github.com/taco-jpg/p196-algorithm/actions/runs/51664353056), source commit `cc43c239cf8ebe4d8c3ced3bfa6d2dd93efb39f8`. The original aggregate remains **FAILED** at the later `BTenthFibreActual` compilation. That final wrapper has no accepted object in this checkpoint.

| Accepted module | Public endpoints | Compile / official replay / imported audit | Object SHA-256 |
|---|---:|---|---|
| `P196Research13.BDeltaOneTenthProfiles` | 4 | 0 / 0 / 0 | `fcd0dfab78e88c49523d22b54ebbda8a420396207b770edb6ddaae6bdec1643d` |
| `P196Research13.BDeltaOneTenthClock` | 1 | 0 / 0 / 0 | `6ef1e117afa917cfa373ba4425738e53c1ae5704856552843e7bc8d47a270bf9` |
| `P196Research13.BTenthFibreCore` | 7 | 0 / 0 / 0 | `e7790fc26398efa5bda5c11a2e552a93f79ae8bec4c73a21501304c62aceff8c` |

All twelve imported endpoint audits passed. Their axioms are subsets of `propext`, `Classical.choice`, `Quot.sound`; several fixed computations are axiom-free. The same object bytes were retained through compilation, official replay and imported audit. No previously accepted native proof stage was repeated.

## Exact predecessor classification

`BDeltaOneTenthProfiles.original_ten_prefix_source` starts with one admissible physical source of width at least three. If its actual successor begins with `[10,3,9]` or `[10,12,18]`, that same source satisfies exactly the following alternative:

- Carry zero, with prefix `[5,1,9]`, `[5,1,14]`, or `[5,6,9]`.
- Carry one, with prefix `[9,13,5]` or `[9,13,14]`.

The actual196 wrapper applies this classification to an original canonical row at time at least 100. The two fixed lookup theorems also prove the complete predecessor lists and record that all five candidate prefixes survive the old FwdW3 guard. They do not assert that any candidate occurs on 196.

`BDeltaOneTenthClock.actual_delta_one_tenth_predecessor` binds the classification to the original tenth predecessor. Its hypotheses are `t>=110`, `m>=4`, a canonical current ordinary196 row of width `2*m+9`, B target prefix `ZeroGapB.target m 11`, current carry one, and a palindromic next iterate. It retains the same canonical ninth predecessor at width `2*m+6`, its carry one, its two possible prefixes, a canonical tenth predecessor at time `t-10`, and every coefficient of the full tenth-to-ninth successor join. The tenth source has either width `2*m+6` with the three zero-carry alternatives, or width `2*m+5` with the two carry-one alternatives.

This checkpoint accepts that five-way classification. A separate ten-row obstruction consumer is being verified elsewhere; its stronger exclusion is not presumed by these records.

## Exact different-seed control core

`BTenthFibreCore` defines two ordinary reverse-and-add seeds:

```
5199992249998500581000
5690942997630530090000
```

For both seeds, the third iterate equals the second iterate of the already accepted `BNineClockControl.seed`. An induction proves equality of every later corresponding iterate. Consequently both controls have their first palindrome at step 11, and both have value

```
6600000000550660000000055
```

at step 10. The first three iterates are also proved divisible by 11, and their residues modulo 9 equal the ordinary196 residues at times `k+1`, for `k=0,1,2`.

These are exact controls for different seeds. No membership in the actual196 orbit is claimed. The later `BTenthFibreActual` wrapper intended to package additional physical row witnesses failed compilation in this run; its pending assertions are not included in the accepted core's scope.

## Preserved original evidence

The complete unmodified artifact is `artifact17799987556.zip`, 2,998,221 bytes, SHA-256 `e950ef7792ff3bb1aa957a4f16b1da418d240821846dca746304cba91340aa02`. The complete original receipt, all stage logs, source snapshots, accepted objects, runtime and dependency provenance, and failed final compilation remain inside it. Selected originals are also readable directly beside this document.

The original run started ten native processes: nine passed stages for these three modules, then one failed compile. It restored 48 accepted research objects and 91 accepted P196 modules with zero repeated accepted compilations or replays. Compiler and official checker identities are recorded unchanged in the original receipt. The review script verified every regular archive member, all frozen packet files, all accepted source/object tuples, all nine successful stage logs and commands, exact imported endpoint coverage, standard or empty axiom sets, and preservation of the final failed stage. It starts no native proof process.

The aggregate failure, the three accepted subresults and the unaccepted final wrapper remain separately attributed. No whole-project PASS or proof/disproof of P196 is asserted.
