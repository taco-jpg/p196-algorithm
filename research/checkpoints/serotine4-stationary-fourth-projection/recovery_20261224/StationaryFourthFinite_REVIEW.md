# StationaryFourthFinite source review 和 obligations

Status: SOURCE_COMPLETE_UNCOMPILED. This is a recovery copy of the exact draft; no compiler, official checker, concrete trace evaluation, or census has run for this module.

- Module: `P196.UniformSixRelaxationProbe.StationaryFourthFinite`.
- Source: `StationaryFourthFinite.lean.txt`.
- SHA256: `1d79731b51a6db91dd3c780d20a765e12edf87ea7a57bd4984a3ca2c54e20f01`.
- Size: 13486 UTF-8 bytes; 344 lines.
- Main proposed endpoint: `check_iff_coherent (d : Observed) (T : Nat) : check d T=true ↔ CoherentFourthUpTo T d.u d.w d.z d.x d.b`.

## Exact specification review

The executable checker retains complete `(v,k)` ports. Candidate ports are the nineteen fibre indices when the observed quotient is binary; otherwise the candidate list is empty. `starts` checks the original edge0 和 both endpoint port fibres. Each extension at t retains three original ports, checks edge t+1 和 both original odd guards starting at t, 和 shares two complete ports with the next extension. A horizon T has exactly T original edges 和 T+1 bounded ports. T=0 checks a single fibre without adding an edge. Every bound 和 guard through the terminal row is retained. No fixed period, cyclic closing edge, fifth-stream dynamics, or physical realization is asserted.

The generic algorithm is imported unchanged from accepted `P196.N228OddRowSupport.Paths`, source SHA256 `4c64fc44e6599cb422d0679209109073876ddb569a0104c671b18cc8f8869bb6`. `reachable_iff_segment` uses its `mem_forward` 和 `actual_chain_path` endpoints. The new induction reconstructs this application's shared port stream from its overlapping pair states; it does not repeat the generic reachability proof.

## Static proof review

The existential/conjunction pattern in `reachable_iff_segment` explicitly destructs `Segment` as the first conjunct before the endpoint equation. All absolute-time shifts remain `first+i`, preserving parity. The pair reconstruction prepends exactly one original port 和 keeps the tail's actual first two ports via projected equality. The initial-edge, final-port, zero-extension, 和 zero-horizon cases were inspected against the accepted definitions. `List.mem_ofFn`, `List.isEmpty_eq_false_iff_exists_mem`, `Bool.not_eq_true'`, 和 `Prod.eta` were checked in the Lean4.19 source API. No source-level mathematical gap was found; this is not elaboration evidence.

## Remaining verification obligations

1. Recover exact accepted source/object dependencies, especially `N228OddRowSupport.Paths` 和 its direct `N228OddCellJoin.Basic` import, without rebuilding accepted proofs.
2. Reconcile current source identities for StationaryFourthFibre 和 StationaryFourthStream with the root's recovery checkpoint. Their required public API signatures are recorded in the draft; fibre attribution changes preserve these signatures.
3. Root-owned strict Lean elaboration must verify the recursive reconstruction's natural-number index normalizations, reducible definition destructuring, exact imported theorem argument order, 和 all eight endpoints. Any errors remain genuine pending proof repairs; no acceptance is inferred from this review.
4. Root-owned official replay of the identical resulting object 和 imported endpoint axiom audit remain required.

No `sorry`, `admit`, custom axiom, native_decide, or executable metaprogramming occurs in the draft. No claims about a concrete trace or P196 follow before the gate.
