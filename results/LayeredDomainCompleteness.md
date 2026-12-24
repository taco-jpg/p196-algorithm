# Generic completeness for supported layered relations

Status: the exact source passed the original targeted compilation, official replay, and axiom audits. The current repository contribution gate passed source rules and both builds, then terminated by signal 9 during fresh official replay. Its endpoint audit remains incomplete. This candidate has not been published to main. See the [attempt record](../reports/research/LayeredDomainCompleteness/verification_attempt.json).

## Exact result

For an arbitrary type `α`, a finite horizon `T`, retained-value predicates `D i x`, an edge relation `E i x y`, and a common endpoint value `root`, suppose:

- Every retained value in layer 0 equals `root`.
- Every retained value in layer `T` equals `root`.
- Each retained value after layer 0 admits a retained predecessor across the preceding edge.
- Each retained value before layer `T` admits a retained successor across the following edge.

`LayeredDomainCompleteness.every_value_on_anchored_path` places any specified retained value at any layer `t ≤ T` on a complete path from `root` to `root`, remaining in the retained domains and satisfying every edge below `T`. Its statement includes `T = 0`.

`LayeredDomainCompleteness.every_edge_on_anchored_path` realizes any specified edge `E t x y` with `t < T`, `D t x`, and `D (t+1) y` on such a complete anchored path. The final edge into layer `T` is included.

The horizon is finite; neither the value type nor the domain predicates require finiteness. Endpoint hypotheses force retained endpoint values to equal the root. Existence is supplied by the specified retained value or edge together with both support hypotheses. Values of the resulting `Nat → α` path outside `0..T` are unconstrained.

## Proof and attribution

The value theorem constructs finite prefixes and suffixes through the selected value, then joins them. The edge theorem splices two anchored paths across the selected edge. These are formal reusable graph-completeness arguments, with no claim of a new graph-theoretic discovery.

The modules were developed for [the one-tail scalar-domain completeness continuation](https://github.com/taco-jpg/p196-algorithm/issues/476#issuecomment-8021914861). The existing scalar domain computation remains attributed to ffba. This generic package imports `Std` only, through its two modules; it contains no scalar tables or physical-cap imports. A witness in a supplied relaxation is a witness for that relation. Physical cap realization, an original `First228` witness, a decimal orbit, and a P196 verdict remain outside these theorem statements.

## Source and verification

- [Basic.lean](../lean/P196/LayeredDomainCompleteness/Basic.lean): SHA256 `795443a3bac6b9bfbd7cbb5ccbe3f10c7996b870d0c351a9e4dca1f76f07f9ab`.
- [Edges.lean](../lean/P196/LayeredDomainCompleteness/Edges.lean): SHA256 `92ad5be57ab2ebab0866143d3787027d516d75f4e9045a28b16802b31a65d74c`.
- [Registry fragment](../lean/registry.d/LayeredDomainCompleteness.json): 2 modules, 2 registered endpoints, with explicit endpoint-module mapping.
- [Original targeted verification](../reports/research/LayeredDomainCompleteness/targeted_verification.json): exact original source/object/receipt/log hashes, successful Lean 4.19.0 compilation, official `lean4checker` replay, and allowed-axiom audits. Basic compiled in 18.856 seconds and replayed in 8.506 seconds; Edges compiled in 7.257 seconds and replayed in 4.144 seconds. Both endpoints depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- [Independent source-bound semantic review](../reports/research/LayeredDomainCompleteness/semantic_review.json).
- [Current repository verification](../reports/research/LayeredDomainCompleteness/verification.json): the retained incomplete report records successful source rules and both selected builds. Fresh official replay and the endpoint audit remain incomplete after signal 9. The attempt is not a changed-only PASS or a whole-repository PASS.

Reproduction from the repository root, using pinned Lean 4.19.0 and the official checker:

```bash
python3 tools/research_catalog.py --write
python3 tools/research_catalog.py --check
python3 tools/verify.py --changed 3fb3653c53ff1d628d3a7a3dfb9a0cc1c810a218 --report-json /tmp/layered-domain-verification.json
```

The candidate mathematical source bytes are unchanged from the original successful targeted receipts. Verification policy, toolchain, and Lake configuration are unchanged.
