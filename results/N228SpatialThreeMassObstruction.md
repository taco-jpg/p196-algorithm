# Every finite228-step right cap is excluded for the historical spatial-three band

**Status: LEAN-VERIFIED. P196 remains undecided.**

For the historical band V=[10,6,2], represented in the present phase by [6,8,4], the actual original clock admits no complete returning RIGHT cap after228 steps. The result covers every finite width, empty caps, every spatial cut, 和 every choice of intermediate cap words. No repeated114 assumption or prescribed carry trace is used.

```lean
theorem N228SpatialThreeBulk.no_right_caps228
    (R : Nat → List Nat) (s : Nat) :
    ¬ N228SpatialThreeBulk.RightCaps228 R s
```

The immediate corollaries `no_independent_cap_pair228` 和 `no_checked_cap_data` exclude all cap pairs in this exact family, including pairs at different spatial cuts. They do not exclude another bulk band, another exterior clock, arbitrary longer returns, or decimal Lychrel numbers.

## Proof

Let S_t be the sum of the free RIGHT cap coefficients. The original physical acceptance equations imply

S_(t+1) = 2*S_t + e(t,s) (mod9).

The generic normalization identity accounts for both actual outgoing carry counts. The actual low exit cancels against the selected original low pad. The high exit is fixed by the first resetting bulk coefficient, including when the free cap is empty. The three-cell bulk sums are18 or36, hence vanish modulo9. These facts prove `right_mass_mod9`; no free carry choices replace a physical normalization.

Each original38-step block has multiplier2^38=4 modulo9. The exact kernel-checked biases are:

| Original edges | Cuts0/1 | Cut2 |
|---|---:|---:|
| 0–37 | 8 | 2 |
| 38–75 | 2 | 5 |
| 76–113 | 5 | 8 |
| 114–151 | 8 | 2 |
| 152–189 | 2 | 5 |
| 190–227 | 5 | 8 |

Three consecutive blocks act as x↦x+6 modulo9; six act as x↦x+3. Consequently the physical cap would satisfy S_228=S_0+3 modulo9. A returning cap also gives S_228=S_0, requiring9 to divide3. This contradiction is `mass_recurrence_no_return`.

The final wrapper defines M(t)=sum(R(t mod228)), preserving every original edge, especially227→0. Existing spatial-cut congruence covers arbitrary natural cuts. The proof does not infer a cap stream from a relaxed graph.

## Exact verification

Pinned Lean4.19.0 compilation 和 official lean4checker replay both pass. No placeholder or custom axiom is admitted. Final endpoint audits list only propext, Classical.choice 和 Quot.sound.

| Module | Source SHA256 | Compile/replay seconds |
|---|---|---|
| Mass | 33fa3406f228ba49ec2a22b525f0f16680a6d93f5c98c83b72ce9b5c0e45be75 | 306.952 /54.102 |
| MassArithmetic | 7f4bab966f3ee7af391a9b9386b4bd82b4c22dad06d1d5cd6f7e2433a59cc782 | 121.452 /10.776 |
| MassForecast | 3523995d88424210292f6e646a01f5ff1f8b1ba9cbe0a05d160c97b8483d238a | 41.91 /42.74 |
| MassObstruction | e9529106191f4f58fdc5d987473c1c1565355a92b6319f08a3879ff1120f612b | 26.384 /3.122 |

Final object SHA256:22f66de32df1ae6c4a9760503b480cc8183e283fe127291b4d6b642b15689c37. Exact source, dependencies, successful receipts, failed attempts 和 independent reviews are retained in `research/checkpoints/agent-29b06170619e/search_checkpoint.tar.gz`. Source locations inside the archive are `interfaces/lean/P196/N228SpatialThreeBulk/Mass.lean` 和 `mass/lean/P196/N228SpatialThreeBulk/{MassOffset,MassArithmetic,MassForecast,MassObstruction}.lean`; generic FrameMass is in `periodic_bulk/FrameMass.lean`.

The direct228 recursive certificate encountered a real stack overflow. It was replaced by eighteen zero-input38-step certificates, the established affine recurrence, 和 a short six-block certificate. The replacement retains all228 physical edges. Failed sources/logs are preserved; no failed check is relabeled as passed.

The published active Core/ResetTiles/Caps package independently passed unchanged repository verification in GitHub run51521424660 at commit4f822f7a500eea5909ed4ac6b3f911ab7f942f3b. The complete new mass theorem currently has the exact local compile/replay receipts above; canonical module-path integration is in progress before its own complete remote gate.

## Prior work 和 scope

The primitive band is historical. The proof reuses generic weighted-flux ideas already formalized in MovingCorridorFlux.Cyclic, CarryCountCuts.normalization_balance, the physical RightFields certificate, existing periodic gluing, 和 the established original-clock adapter. The new result is the exact original228-frame specialization, its nonzero offset certificate, 和 the arbitrary-width physical contradiction. The old r13a GR* computation concerned a different comoving12-step contract 和 did not provide this Lean specialization.

This closes the228 cap-search lane for this band; the earlier bounded searches are subsumed. Three228-block translations give0 modulo9, so this mass argument alone does not exclude684-step returns. A stronger four-prefix graph route remains unformalized. Research has continued on two distinct historical spatial8 bands that pass both mass compatibility tests.
