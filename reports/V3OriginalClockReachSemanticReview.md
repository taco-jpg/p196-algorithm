# Independent semantic review: finite original-source reach

Reviewer: `/root/cap_return`. Status: semantic/API PASS; no build, numerical iteration, or finite-check recomputation performed. Compilation of the new checks remains with the parent-owned gate.

Reviewed exact blobs: `OriginalClockDigits.lean` c1373f2539bacd3db75ab60e886055b65c43cbe9 和 `OriginalClockReach.lean` 7782b90a2377d3a13809a04431271c8d9d94c99b. Local copies differ only by one final newline; the pinned remote contents were also read directly.

## Source identity

`rawSeed` is exactly the coefficient word defining `SourceCapture.originalValue`: B4/U4, `originalJunction (neutral i) c`, V4/C4, with the specified outer 和 inner parameters. `seed_eq_val_raw` is definitional equality. No actual pairword is substituted for this raw defining word.

The four parameter triples are precisely `(0,1,0)`, `(9,1,2)`, `(0,2,0)`, `(9,3,2)`. The neutral parameter remains the argument of `originalJunction`; it is not reinterpreted as a literal current neutral-run length. Source c=0 is U0++[16,4,7]; c=1 is U0++[7].

## Canonical normalization 和 ordinary time

`seed_carry_one` establishes outgoing carry1 for each exact raw seed. `LatticeBand.digits_of_norm` then proves that `seedDigits` is the canonical digit list of the same integer seed. Its zero-carry canonicality premise is discharged by contradiction with the established carry1; no leading-zero assumption is dropped.

`normDigits` appends1 for a nonzero exit. This is sound at every used application: initial exits are checked equal1, while `NoGo.digits_step_eq_norm` proves exit≤1 和 the exact canonical digits for each actual positive ordinary successor.

`digitRun D 0=D`; `digitStep_actual` identifies exactly one ordinary step; `digitRun_actual` inducts using positivity of the same ordinary orbit. Therefore `reachedDigits` represents time T, without an initial extra pairword or normalization step.

`pairs (reachedDigits c i)` is exactly `sourceWord` of that same time-T ordinary integer. The proof never evaluates that pairword as a replacement starting number.

## Exact selected times

| Source | outer1 | outer2 | outer3 |
| --- | --- | --- | --- |
| c=0, offset275 after contact | 442 | 530 | 618 |
| c=1, offset293 after contact | 460 | 548 | 636 |

These equal `88*outer+79+offset`. The two outer1 stock choices share the displayed time. The explicit eight endpoints correctly specialize these parameters 和 times.

## Verification scope

The eight private checks start from `seedDigits`, which is computed from the exact raw original seed. No saved numerical state, selected inward carry, continuation JSON, or independent trace premise is assumed. `checked_prefix` covers every c:Fin2 和 i:Fin4, then `original_prefix_reached` transports the closed result through the proved canonical-digit bridge.

The endpoint proves a selected reached prefix, [8,9,0] for c=0 or [8,8] for c=1. It does not assert an earliest event, an exact clock-loss time, an all-parameter theorem, infinite continuation, or a P196 verdict. A clock-loss conclusion requires its separate consumer.

The remaining implementation risk is evaluation cost of the eight closed kernel checks, not an identified mathematical gap. No source edit or competing gate was initiated.
