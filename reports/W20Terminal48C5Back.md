# Shared sixth-column restrictions for the C5 source48 branch

Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.

## Original actual-row hypotheses

The two-module package uses the original `capsB width rows = true`, an independent offset `b ∈ {0,80,160}`, 和 the exact actual48 five-prefix `[7,3,14,10,5]`. Write `Q_s = rows[b+s]` 和 `H_s(k)` for its actual high suffix-normalization carry. No phase53 forward law or replacement carry is assumed.

The accepted head theorem supplies actual47 head13 和 actual46 head9. Generic bounded physical equations then force

- `Q_47.take 5 = [13,1,7,5,2]` 和 `H_47(5)=1`;
- actual46 second11, third5 or14, fourth0 or9, 和 fifth2 or11;
- actual47 sixth at most12.

The actual46 constraints are necessary coordinate restrictions; their Cartesian combinations are not asserted to be realizable. Width5 is ruled out by the SAME actual47 fifth2 versus its established scalar-tail values4,16,10 at the three independent offsets. Therefore the six-prefixes used below are in range without a separate width premise.

## One shared sixth coefficient per row

Set `v=Q_47[5]`, `w=Q_48[5]`, `c=H_47(6)`, `d=H_48(6)`, 和 `r=Q_49[4]`. The actual carry recurrence 和 the two physical edges give

```text
(v+c)/10 = 1
w = v%10 + (v+c)%10
r = w%10 + (5 + (w+d)/10)%10
v ≤ 12, w ≤ 18, c ≤ 1, d ≤ 1
```

Under the additional original-row condition `r=5 or r=7`, these equations retain exactly the following necessary alternatives.

| Actual49 fifth | Actual47 sixth | H47(6) | Actual48 sixth | H48(5) |
|---:|---:|---:|---:|---:|
| 5 | 10 | 0 | 0 | 0 |
| 7 | 11 | 0 | 2 | 0 |

The moving edge initially permits sixth `w=11`; the preceding actual46 bound excludes the larger `v` required to produce it. The `v=9,c=1,w=9` wrap branch is also incompatible with target fifth5/7 for this C5 prefix. The final conclusion does not assign `H48(6)` or any target49 carry.

## Lean interfaces 和 scope

`Terminal48C5BackFinite.lean` contains four symbolic implications: the two predecessor restrictions, the earlier sixth bound, 和 the adjacent-edge classification. `Terminal48C5Back.lean` exposes `caps_phase48_c_five_history` 和 `caps_phase49_c_five_sixth_branches`. They instantiate the accepted `caps_window_partial_edge`, `caps_scalar_tail`, `caps_head_bulk_except45`, 和 exact same-row carry recurrence.

The six registered endpoints use only bounded symbolic equations 和 the established literal ports; no22/58-row census, solver, constructor or native payload is introduced. This is a necessary restriction for the displayed C5 source, not a full C5 exclusion, a cap witness, or a resolution of P196. The existing verified source tree 和 frozen23/50 packets remain unchanged.

<!-- w20-post23-31:start -->

## Changed-only canonical verification

Verification: source 186a3e7aa576fc345706d59a7d2f8dc7be610c2b against adopted accepted foundation 50c9b5e5f5a7872302ffd8e61d67d1b0f0106ee5 passed the unchanged verifier for31 new modules,21 groups and63 endpoints. All31 received first official replay. All112 authentic foundation objects and75 prior selected keys remained unchanged, with zero new foundation compiler/checker invocations. Thirty genuine unreplayed objects were retained without recompilation; the remaining module was prebuilt in dependency order with complete compiler output retained before canonical verification. All five original compilation cost histories (7+7+10+2+4 objects) were added to their first official replay costs. Failed original-source, diagnostic and later prebuild costs remain separately preserved history. The seven peer ledger absences retain their original receipt-authenticated object provenance. Only the two Fourth53 entries read from the genuine original saved ledger were merged before this gate. Historical object-bound resource costs and original limit qualifications remain explicit; the new modules satisfy the unchanged6GiB/1200-second resource contract. No cap witness or P196 resolution is asserted.

[Canonical receipt](research/W20Post23Integration/verification.json) | [Source manifest](research/W20Post23Integration/source_manifest.json) | [Object and resource binding](research/W20Post23Integration/cache-binding.json)

<!-- w20-post23-31:end -->
