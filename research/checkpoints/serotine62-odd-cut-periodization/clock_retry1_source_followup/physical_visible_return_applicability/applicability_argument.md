# Physical visible-return applicability: exact cap-coordinate boundary

Status: SOURCE-ONLY APPLICABILITY ANALYSIS. Existing accepted source statements are reused. The coordinate deductions below are explicit paper arguments, not newly compiled Lean theorems. The reviewed physical consumers, absolute visible-cycle consumer, 和 repaired clock normalization remain pending their assigned verification gates. No compiler, kernel replay, workflow, ref update, or new theorem module was run or created for this review.

## Finding

The inspected original `First228` 和 cap interfaces do not instantiate the simultaneous fixed-column uniformity 和 visible-return premises at the returned nonuniform cap observations for `PhysicalThreeVisibleReturnCore.fields_three_visible_return_in_saved_core` or its four-observation corollary. They do supply the genuine physical laws. A sufficiently wide seam can satisfy the finite origin margins; origin drift alone is not a contradiction.

The precise mismatch is between a returning seam-word position 和 a fixed absolute physical column. Following the returning cap positions retains a moving-cut relation, with `m = true` already at phase 7. Holding the physical column fixed instead samples different positions of the returned word: 30 positions apart after 228 steps, or 60 after the full 456-step raw-edge period. Neither equality is a supplied return certificate. The general H/m complement primitive remains applicable to the moving relation; the stationary saved-core API requires `m = false`.

No concrete successful `capsB = true` data witness was supplied by the inspected files. This is a bounded source-intake finding, not a repository-wide nonexistence assertion or a disproof of a cap witness.

## 1. Exact supplied 和 missing premises

Accepted `First228Fields.first228_column_laws Q h T` supplies

```lean
Fields.Laws (edge228 Q) (Q 0).length T
```

for every finite `T`, using the SAME original stream. Accepted `first228_constant_width` identifies every original seam width with `(Q 0).length`. Neither theorem asserts uniform-right columns or returned observations. [S1]

The pending three-visible physical consumer uses `E = edge228 Q`, fixed `K`, absolute start `s`, positive `N` divisible by 6, 和 these additional conditions:

| Condition | What the original interface supplies |
| --- | --- |
| `s + N ≤ T` | Choose the law horizon using `first228_column_laws`. |
| `K + 5 < (Q 0).length` | An explicit width choice; not an existence theorem for such K. |
| `origin (s+j) + 1 ≤ K` for `j < N`, plus `origin (s+N) ≤ K` | Explicit finite coordinate bounds. |
| `column E (s+j) (K+3)` 和 `(K+4)` equal `sixValue rotation (s+j)` for `j < N`; terminal K+3 equality | Not supplied by `First228`. Cap padding only locates such values inside a moving uniform interval. |
| Returns at K, K+1, K+2 from `s+N` to `s` | Additional SAME-absolute-coordinate equalities. Seam-word periodic indexing does not establish them. |
| Return of `inlet E (s+N) K` for the four-visible corollary | An additional actual carry-prefix equality. The three-visible consumer does not need it. |

The current source identities are three-visible `21c2bf48a3e3e067e743f7494415322f02eea6a518f4fa2d7dd6102accca755b` 和 four-visible `11fb053637d15d6ea9c96085b509b7bc59dda1e5d66f95fb3d75f3ab5259bff5`. Their conclusions retain the actual inlet at K. This review makes no terminal Step or hidden-port return claim.

## 2. Trace of the SAME physical positions

Write `d(t) = displacement t` 和 `Qhat(t) = Q (t % 228)`. The accepted definitions give

```text
(edge228 Q t).J = (pieces t).left ++ Qhat(t) ++ (pieces t).right
column (edge228 Q) t c = coeff (edge228 Q t) (c - origin t)
coeff E i = E.J.getD i 0
origin t + (pieces t).left.length = d(t).
```

Consequently, under the explicit inside-seam bounds `d(t) ≤ c < d(t) + Qhat(t).length`, list indexing gives

```text
column (edge228 Q) t c = Qhat(t).getD (c - d(t)) 0.
```

This is an unformalized direct list-index deduction from the accepted definitions, with the subtraction bounds stated rather than assumed. [S1–S4]

Accepted `displacement_rate` gives `d(t) = t*30/228`; hence `d(t+228) = d(t)+30`. At any pair of times separated by 228, when the SAME c lies inside both seams, the returned word is read at indices differing by 30. For `s=0`, `c≥30`, 和 `c<(Q 0).length`, the prospective fixed-column return is precisely

```text
(Q 0).getD (c-30) 0 = (Q 0).getD c 0.
```

If `c<30`, the endpoint may lie in the left background instead; the inside-seam formula cannot be used across that case. This qualification matters because the origin margin alone permits some K below 30. [S2–S4]

At 456 the stronger accepted `edge_period456` returns the entire raw edge, while `origin (t+456)=origin t+60`. For `c≥origin t+60`, the exact coordinate comparison is

```text
column (edge228 Q) (t+456) c = column (edge228 Q) t (c-60).
inlet  (edge228 Q) (t+456) c = inlet  (edge228 Q) t (c-60).
```

At `t=0` 和 the consumer's admissible `K≥60`, the three coefficient returns therefore demand equality of `(Q 0)` at positions `K-60+i` 和 `K+i`, `i=0,1,2`. The fourth return compares the actual low carries at raw prefix lengths `K-60` 和 `K`. From the accepted `lowCarry` definition, these are normalization exits of different prefixes with the same original inlet. Equality of three final coefficients alone does not identify these prefix exits. [S2, S4]

## 3. The original cap relation is already moving at phase 7

The exact accepted `N76LiteralBridge.Adapter.frame7_eq` states `tableFrame 7 = f7`. Accepted `SevenFrameLiteralBridge` defines

```lean
def f7 : Frame :=
  ⟨0,0,1,[5],[],[5],true,true,[6],[],[5],false,true,[17],[]⟩
```

so its `move` is 1 和 `targetLeft` is `[17]`. The accepted WidthFourFrames source independently contains that identical row. [S5–S7]

Both accepted cap-tail extraction APIs retain the premise

```lean
(hM : f.targetLeft.length = if m then 1 else 0)
```

(`accepted_two_tail_relation` 和 `accepted_left_third_tail`). At phase 7 this requires `m = true`; replacing it by `false` would require `1 = 0`. The exact third-target equation also branches on m. Thus the returned cap-tail data cannot be fed into stationary `ThreeTailStep ... false ...` merely by renaming its time or coefficient variables. [S8–S9]

For a glued seam `P(t%228) ++ replicate (n+4) (U(t%228)) ++ R(t%228)`, its uniform middle begins at the absolute position

```text
B(t) = d(t) + (P (t%228)).length.
```

The SAME cap phase returns after 228, but `B(t+228)=B(t)+30`. Choosing K so that `K+3=B(s)` initially places the prescribed uniform column 30 cells before that boundary at the endpoint. An extra equality of actual entries would be needed there. This conclusion does not require guessing that every cap width is large or that every endpoint remains inside Q. [S3, S10]

## 4. Full-period origin bounds can hold

For positive N the finite origin premises reduce, using monotonicity, to

```text
max (origin (s+N-1) + 1) (origin (s+N)) ≤ K.
```

The exact displacement/origin formulas give the following source-derived arithmetic at start 0:

| N | Last source origin | Terminal origin | Least admissible K | Width required by K+5<M |
| --- | ---: | ---: | ---: | ---: |
| 228 | `origin 227 = 20` | `origin 228 = 20` | 21 | M≥27 |
| 456 | `origin 455 = 40` | `origin 456 = 60` | 60 | M≥66 |

These are not separately Lean-verified additions. They demonstrate why an unconditional origin contradiction would be wrong. In particular, the 456 endpoint permits K=60 because the terminal row needs `origin ≤ K`, not the strict source margin. [S2–S3]

A short motion-free restriction also does not automatically recover the required cap trajectory. The same formula implies `d(s+8)≥d(s)+1`; a fixed seam-word index therefore cannot remain at one absolute coordinate through eight physical edges. A 2/6 Core interior point already needs at least eight Step edges. This is an arithmetic obstruction to that simple coordinate-identification argument, not a claim that the physical fields fail to exist.

## 5. The return-free interior route is already available

Accepted `FinitePhysicalTripleProjection.fields_finite_projection` 和 `first228_finite_projection` use arbitrary absolute start s. With reference-clock uniform columns, the laws, 和 their explicit margins, they supply `Step (phase6 (s+j))` for `j<n` from a physical horizon through `s+n+1`. [S11]

Accepted `StationaryTripleCore.finite_path_in_saved_core` accepts ANY phase stream p with `p(j+1)=next(p j)` for `j<n`. It yields saved-core membership at `2≤j` 和 `j+6≤n`; it imposes no `p 0 = 0` premise. Applying it to the existing finite projection needs no visible return. [S12]

The additional physical edge is essential to this particular composition. Step needs Valid of its SAME target row. Outgoing physical ThreeTailStep at that target supplies it. With N available physical edges, the automatic Core horizon is `n=N-1`, so the physical bound is

```text
2 ≤ j   和   j + 7 ≤ N.
```

It would be incorrect to claim `j+6≤N` from N physical edges without separately supplying terminal Valid. Pending `StationaryClockCore.finite_three_tail_in_saved_core_with_terminal_edge` makes the same distinction: original ThreeTailStep is assumed at every source `s≤T`, not merely `s<T`. [S13]

For arbitrary rotation 和 absolute start, the pending one-edge physical extraction 和 `normalized_step rotation (s+j)` can feed the SAME accepted Core theorem at phase `normalizedPhase rotation (s+j)`. This retains physical parity 和 clock at absolute time; it does not reindex `Fields.Laws`. No extra interior wrapper was implemented, 和 this already-covered direction is closed.

## 6. What padding can supply, 和 what it does not identify

Given an actual successful SixChecker cap certificate, `first228_of_checked` supplies a genuine seam for every padding n. A sufficient bulk placement condition is that the complete interval `[K-1,K+4]` lie inside `[B(s+j),B(s+j)+n+4)` for every `j≤N`, together with the width bound. Then the three coefficients are the uniform six-cycle throughout, so `6∣N` gives their return. The actual inlet at K is reset by the preceding uniform coefficient using the accepted carry recurrence 和 `six_reset`; for an original First228 stream, all-time acceptance also supplies the terminal carry bounds. [S1, S4, S10]

Large padding can make that finite intersection compatible with the origin margins. This is a conditional uniform-bulk application. It does not identify the original nonuniform cap-tail entries with those fixed columns, 和 it does not produce the missing successful cap certificate. Moving the chosen column back to the nonuniform boundary reintroduces the explicit 30/60 spatial-return conditions 和 moving m relation.

## Scope 和 ownership

No new missing thin bridge theorem was found: the reference-clock interior composition already exists, while the nonuniform returned cap needs substantive simultaneous realization/return information. The inspected mathematical sources contain no current Serotine owner or issue identifier for that cap-consumer obligation. Namespace names such as Agent120 are not treated as current ownership. Coordination remains with the parent's existing cap discussions 和 GitHub #481/comment 8044594708; this review made no external post or ownership claim.

## Exact source bindings

All full identities, immutable Git blob locators, local copies, 和 verification classifications are in `source_index.json`. The pending consumer 和 normalization sources are explicitly distinguished from accepted dependencies.

- [S1] `P196.UniformSixRelaxationProbe.First228Fields`, source SHA256 `2c5185a7fa5f16ffdaedd8af4a43ccf35f200714eb63cfb8616d47ac7c7b88c6`, blob `6c614322307a9ea55f88ac542594b992bdf594c3`.
- [S2] `P196.UniformTwoCap.Geometry`, `bf02bbfb…`, blob `ae6293d9a5c8f6a283b1f3b548d55b9da5a82a4a`.
- [S3] `P196.N228CycleLift.Target`, `6eb18af0…`, blob `9c5414b2dcc136bc569278d265063c2b9526f5e2`.
- [S4] `P196.N76PhysicalBridge.Core`, `7ff8e7fe…`, blob `a9ee65ac9a8a987caac4b2bd48407a7340666798`; Fields definitions are the accepted `6fb60195…` source.
- [S5] `P196.N76LiteralBridge.Adapter`, `192947e5…`, blob `12d944b6ba5a79625465fc312a284b5141ae013e`.
- [S6] `P196.N152CarrySeparation.SevenFrameLiteralBridge`, `29cf012f…`; immutable blob is recorded in the exact index.
- [S7] `P196.N76WidthFourExclusion.WidthFourFrames`, `99940b2a…`, blob `f846c0786ad091e9ccf95b5d0454a0ee880b93fb`.
- [S8] `P196.UniformLeftTemporal.Relation`, `73d6fa94…`, blob `aecf27b0118748382d95dedb74128bdfc88cd6d7`.
- [S9] `P196.UniformCapLeftTailDynamics.ThirdTail`, `6d095bcf…`, blob `77fafb722487c11d5240c768fa3946ef27a3a7cb`.
- [S10] `P196.UniformCapGluing.First228` 和 `SixChecker`, `adbb943c…` 和 `c536758c…`; both immutable blobs are indexed.
- [S11] `FinitePhysicalTripleProjection`, exact source SHA256 `d43b11fd2fe4a82df664d7bb5b192128bf2e57f204f238db6374d97733c46483`, blob `aca84b577b295255cd39c0c47aa17f4d85353ecc`.
- [S12] `StationaryTripleCore`, exact source SHA256 `04e5a9f844f36211e56345587c3d85fcb4310034c501366c362feeede52785e3`, blob `a370df1036e3deee2eba3775a3251a8e89ab641f`.
- [S13] Pending `StationaryClockCore`, source SHA256 `7dcb81c0d15d991b722eb6b65dda23e97835955fe3c087cd3d97c3bb8c1ec220`; its current normalization prerequisite is the separately reviewed pending repair `c5d7ba81…`.

Recovery qualification: the historical canonical WidthFourFrames text at commit `ca0afa15290ad0c3edae058a381a1f0a67b5006d` has SHA256 `7842663ed80001f9fa893720c91d851ad7e74b308aa07426fdc82b92bcdcb4bc` 和 does NOT match the accepted source. It is preserved under `historical_not_selected/`. The accepted source was recovered through the literal bridge's explicit original blob reference f846c078… 和 checked byte-for-byte against the existing 391-context source pin. No acceptance was transferred from a mutable label.
