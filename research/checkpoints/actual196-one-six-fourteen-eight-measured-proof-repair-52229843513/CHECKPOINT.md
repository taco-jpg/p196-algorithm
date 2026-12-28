# Task32 measured proof repair

Status: source-only, current independent review and native verification pending.

The current source is `eb30f5992743926c18bac411658fece69b598a22`, under this checkpoint. Its sole parent is the approved retired commit `5c7810f318212de6b41be858fc4132f6d1aca79e`. The original source and the continuing audit authority are `a8b4023437003c7663f88c71febb2cac6802cf90`. The exact 1,600-byte audit and the one complete endpoint are unchanged: raw type 1,154 UTF-8 bytes, trimmed type 1,148 bytes, with all nine explicit callers in the original order.

## Repair scope

The saved Task32 excerpt records seven error records from run 52229843513, job 161514930156. Six reversible source frames address them:

1. Rename the unused second-scalar carry-bound binder to `_ha`, matching the already accepted repaired Task16 source text. Its proposition, position and proof body remain unchanged.
2. Keep the fourth-scalar equalities in the context and return `hx9` and `hc0` explicitly. This prevents `subst c` from selecting the quotient equation and turning the intended reflexive conjunct into an unresolved quotient. The bound hypotheses on x and t remain in their original positions under `_hx` and `_ht`; no linter setting is disabled.
3. Replace the unavailable `by_contra` tactic with `by_cases h5 : W = 5`. The W=5 branch uses the same reflection equation, which equates the values 6 and 8. The remaining branch combines W>=5 with W!=5.
4. Remove the extra `decide` after the low-third `rw`, which the actual compiler says already closed the goal.
5. Remove the analogous extra `decide` after the low-fourth `rw`.
6. Give the final high-port simplification the explicit local form `show carry q (W-1) = 1 from hg`. The local q is the same definitionally equal column-sum function already used in the proof.

The full inverse recovers all 11,824 original source bytes. The current source is 11,802 bytes. Ten other private declarations, the entire public statement, imports, source options and both axiom-print commands are literal. Three public proof fragments change; the clocks, canonical predecessor, admissibility, exact nextWidth, all-column join and correlated carry parameter remain the original endpoint.

## Scalar justification and attribution

For the fourth scalar, c<=1 gives (18+c)%10 = 8+c. The emission at value 8 forces c=0 and (x+1)%10=0. With x<=18, the latter forces x=9. The unchanged quotient c=(x+t)/10 then forces t=0. Keeping the equalities explicit avoids dependence on substitution order. v1 supplied a bounded algebra cross-check of this scalar and the proposed proof tail only. It was not a whole-source independent review and involved no enumeration or native process.

Root's historical 50-check review applies to the original a8b40234 source only. The current repair requires a fresh independent review. Neither the historical report nor the author checker is native acceptance. Task16's accepted object remains outside this source repair and is not rebuilt or replayed.

## Reproduction

`author_checks/INPUTS.json` names twelve complete immutable ordinary text inputs totalling 93,551 bytes. It includes only the exact already saved 5,427-byte Task32 diagnostic excerpt, not a full original job log. It excludes archive bodies and opaque objects.

Materialize those exact UTF-8 texts at the manifest keys, then run:

```sh
node author_checks/reproduce.mjs author_checks/INPUTS.json COMPLETE_INPUT_DIRECTORY
```

The reproducer performs no network requests. The source checker returned 135/0. The complete exported runner returned 149/0, comprising 135 source checks, twelve whole-reference checks and two manifest checks. It verifies full forward/inverse frames, actual core leaves, exact provenance and all four complete type maps; it does not execute Lean. The hash runtime and returned-runner adapter are provided in full.

No original endpoint, parser, archive, opaque body, native process, accepted-proof replay, workflow or ref operation was performed by this repair author. The original 196 question remains undecided.
