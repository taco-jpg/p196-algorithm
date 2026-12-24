# Exact T72/J24 numerical endpoint

**Verified:** source commit `9d74a17303f094e88d4192e3f1a50b989facff65` passed the unchanged repository verification gate, including compilation, official lean4checker replay, and all three registered endpoint axiom audits.

For every `J : List Nat` with `J.length = 24` and coefficients at most 18,

```lean
orbit 10 (val 10 (sourceWord J)) 72 = val 10 (targetWord J)
  ↔ wordIter 72 (sourceWord J) = targetWord J
```

The established `V3FiniteReturnBridge.orbit_lengths` supplies the actual endpoint length 676 without an extra hypothesis. The endpoint and target are symmetric and bounded by 18, so the proof applies the existing `ReverseAddInverse.symmetric_value_injective`. The raw source has length 640.

The two companion endpoints reuse the original all-time MovingWall assembly:
- `V3NumericalReturn.numeric_return_cycle`
- `V3NumericalReturn.numeric_return_lychrel`

This is an exact reformulation of the existing finite construction target. It supplies no returning J, accepted decimal witness, solver-model equivalence, or conclusion about 196.

## Verification evidence

- Run: https://github.com/taco-jpg/p196-algorithm/actions/runs/51515491455
- Job: 159206705065; conclusion: success.
- Gate: `python3 tools/verify.py --changed f0226331937874c910faa84d6bf48c4f426e94a3 --report-json verification.json`.
- Build: `[66/66] Built P196.V3NumericalReturn.Bridge`.
- Official replay: 1/1 new module accepted.
- Endpoint audit: all three depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- Scope: changed files and their dependency closure, not a new whole-repository verification.
- Artifact: https://github.com/taco-jpg/p196-algorithm/actions/runs/51515491455/artifacts/17739860516
- Artifact SHA256: `845933397e3e87b542800cac65a72c55ef938527abe9b22ed4288a2fef1eaa3d`.

Source: `lean/P196/Boundaries/V3Junctions/NumericalReturn/Bridge.lean`; registry: `lean/registry.d/boundaries/v3-junctions/numerical-return/V3NumericalReturn.json`.
