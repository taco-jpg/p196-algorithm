# T72 numerical-return research checkpoint

Status: VERIFIED at source commit `9d74a17303f094e88d4192e3f1a50b989facff65`. All three registered endpoints compile and passed official lean4checker replay and the allowed-axiom audit. No returning J has been constructed.

Base: `f0226331937874c910faa84d6bf48c4f426e94a3`.
Branch: `research/4363-t72-numeric-return`.
Coordination: https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8021429544.
Verification: https://github.com/taco-jpg/p196-algorithm/actions/runs/51515491455.

## Actual work and exact mathematical obligation

The complete source is `lean/P196/V3NumericalReturn/Bridge.lean`. It reuses `ReverseAddInverse.symmetric_value_injective`, `V3FiniteReturnBridge.orbit_lengths`, `P8UniversalPump.orbit_wordIter`, and the original finite-return soundness theorem. Source and target definitions are unchanged. Registered endpoints: `numeric_return_iff_raw_return`, `numeric_return_cycle`, `numeric_return_lychrel`.

The remaining construction is a list J with length 24, coefficients at most 18, and

```lean
orbit 10 (val 10 (sourceWord J)) 72 = val 10 (targetWord J)
```

The new theorem converts that exact numerical equality to the literal original return and its all-time consequence. The raw source length is 640 and raw target length is 676. No extra length or symmetry premise is required. A mere projection, cap equality, finite survival, or numerical equality for another family does not discharge this obligation.

## Verification and recovery

The local executor was offline during implementation. The complete proof was published atomically to the isolated research branch and checked remotely by the unchanged repository verifier. The pinned toolchain is Lean 4.19.0. The official checker accepted the new module and all three endpoints have only the allowed standard logical axioms. Full evidence is linked in `results/V3NumericalReturn.md`; the proof body had no compilation errors. An independent agent reviewed the specification and exact CI evidence.

This checkpoint changes checked-status comments and documentation only; it does not change the proof terms. The branch push workflow reruns the same gate. Keep main changes coordinated with the parent agent and reconcile concurrent main changes before integration.

## Research boundary and continuation

No new general injectivity theorem was proved. The list adapter only connects existing definitions. No solver outcome, J24 witness, or P196 conclusion is asserted. The outstanding task is the concrete J24 numerical-return construction above. Existing e764 post-refill, N228 cap, rec0 reachability, and T240 scalar lanes retain their owners. Check recent issue476 comments and retained producers before starting a new search to avoid duplication.
