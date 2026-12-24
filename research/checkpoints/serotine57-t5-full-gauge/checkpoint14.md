# Checkpoint 14: exact FastAbsorption induction repair

P196 remains unresolved. The accepted baseline is six FullGauge modules / 36 public endpoints at source `8a07ceae7a2e9a3af866f9899b4bbf7d687df37a`, with complete original acceptance evidence at `766512fc0f8c98139eab9b30d97d806704f09268`. This checkpoint preserves a failed new proof attempt 和 its narrowly repaired successor. It does not claim seven additional accepted endpoints.

## Mathematical scope of the pending source

For the same full signed-word T5 source `FamilySource h q`, the first scalar successor has actual decimal width `h+1`; its residue modulo11 is10 for even h 和0 for odd h. Every scalar iterate from time2 onward is divisible by11. Consequently a full-family scalar occurrence of either parity excludes every later even-width full-family occurrence. For a positive scalar start u with u%9=2, an even-width full-family occurrence must have time t<5, has no earlier full-family occurrence of either parity, 和 is the unique even-width occurrence on that same scalar orbit.

These statements concern `X07GuardBridge.quotientOrbit`. The accepted `familySource_exits_guard` theorem already says that the corresponding ordinary orbit exits its fixed-exponent guard at the first addition. No later scalar iterate is identified with the ordinary orbit after that exit. No complete T5 classification, odd-width exclusion, reachability from196, or P196 resolution is asserted.

The seven exact proposed endpoints, all in `X07FiveReturnFullGauge`, are:

- `familySource_scalar_successor_length`
- `familySource_scalar_successor_mod11`
- `familySource_scalar_two_dvd11`
- `familySource_positive_scalar_mod11`
- `familySource_scalar_no_later_even_family`
- `full_even_source_ancestry_bound_five`
- `full_even_source_first_unique_before_five`

The file is `lean/P196/X07FiveReturnFullGauge/FastAbsorption.lean`; its only explicit import is accepted `P196.X07FiveReturnFullGauge.Exit`. All seven public statements 和 bodies are byte-identical to the first candidate.

## Actual failed attempt retained

Source `5b0d54397ffc95d6ab22356526829a9f86d392db`, run51661195743, job159690569277 failed compilation at the successor case of private `scalar_orbit_add`. The induction hypothesis states equality of two scalar orbit terms; the remaining goal states equality after applying `quotientStep` to each. The old simplification did not close that congruence goal. No FastAbsorption object, fresh official replay, imported audit, or acceptance was produced. All44 accepted input identities passed both intake 和 postchecks.

The complete actual original artifact17797374177 is retained as `failed/5b0d5439/artifact.zip`: 1,077,748 bytes, SHA256 `8d31b4b8b095ea3d569b996182623cdabe2df1c0c31a67ee6a1bf109587ccc7e`, Git blob `944999c1858c017f9cbf3fc1108e7530c68aa7e6`, 89 actual files. The canonical report inside it has SHA256 `5bfa8df076dfc86248d5d0a063ace46036f0a0215f18eb01eae947e674fb29d3`. Standalone terminal metadata, intake, emitted-file inventory 和 complete 82,874-byte job log are also retained. The original c04 source remains in the parent commit 和 in the historical source copy.

## Minimal successor

Source SHA256 `35d61d971d01d362419e519911edad40f33e7871ea56d3543dee0128f0ba0552` changes only the private induction step:

```lean
  | succ b ih =>
    rw [Nat.add_succ]
    change X07GuardBridge.quotientStep (X07GuardBridge.quotientOrbit q (a+b)) =
      X07GuardBridge.quotientStep
        (X07GuardBridge.quotientOrbit (X07GuardBridge.quotientOrbit q a) b)
    exact congrArg X07GuardBridge.quotientStep ih
```

The retry changes exactly this source, its manifest size/hash 和 publication parent, 和 the workflow's resolved manifest literal. Controller logic, both donor overlays, all registry endpoint mappings, original44 accepted imports, resource limits, official checker, 和 canonical verifier are unchanged. Independent exact-delta review is stored with the retry preparation; review is source-level evidence, not compilation acceptance.

Retry input manifest SHA256 `1a1cfd18b4b4680ad4305fdf8b392aad1edfe9e9cd25afcf8b4ab01e39cfbd10`; workflow SHA256 `f52e324f09770169ddc2687d9ed4b84176d8f9b8b58a8d7ffb6f1ee7f10bfa87`. Publication parent is the actual failed source5b0d. The same sole finite CI ref is `ci/serotine57-t5-gauge`. Exact retry scope: seven selected modules, six unchanged accepted replay keys, one new official replay, 43 imported theorem/axiom audits, 44 reused accepted imports. Actual results must be retained before claiming acceptance.

## Concurrent research continuity

The existing uncompiled continuation modules remain preserved in prior checkpoints. A separate dependency-reduction proof is being written for the common exit complement word: for k>=4, value `12*10^(k-2)-22` is represented by `[8,7] ++ replicate(k-4)9 ++ [1,1]`, whose first two signed differences are `[7,6]`. Binding an arbitrary bounded word of the same length to that explicit word would exclude the full T5 `[1,5]` source at quotient `88*10^(k-2)+22`. This is pending Lean source, excluded from the frozen retry. Existing accepted value/uniqueness APIs are reused; no accepted NextExit dynamics is reproved.

Researcher71 owns canonical T5 larger-return minimality;57 only retains the later thin full-fibre transport. Researcher19 owns the shared historical11-object recovery, currently actual run51660548437, so57 does not duplicate it. Manager85 owns the single six-source readiness packet;28 integration routing remains separate from isolated proof acceptance. No competing main publisher exists here.
