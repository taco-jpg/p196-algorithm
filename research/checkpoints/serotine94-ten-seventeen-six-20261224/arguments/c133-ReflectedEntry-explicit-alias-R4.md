# ReflectedEntry R4: explicit local aliases

## Observed failure and scope

The original bridge6 run51955901376/job160638051880 compiled the selected ReflectedEntry source 792fc65622a06503917e59d4cbdfdfc3e6c40f4b and produced five diagnostics in the immutable log 5750db2856ec983f4a8f6b10976243101a1228de. The exact original evidence commit is fd255d6c55dc8cf64b635745d7c907e96cbffbb5, tree 4c51868e09976dc40f0e3bee6b77edc242d74b5e, with sole parent 2118979d7fc8e1ef2080e4bca4afc5f6bdcc36aa.

The reported errors are at original source lines91,216,228,271,283. Four are type mismatches between explicit actualState records and propositions written through the existing local definition `s := fun v a => actualState (W a) (q a) v`. The remaining error is an omega goal whose diagnostic displays the explicit boundary score and the local-alias boundary score as different atoms. The log does not report a resource-limit failure.

This is a proof-body normalization repair. It changes no theorem claim, hypothesis, predicate, import or resource setting.

## Four reflected-state equalities

The accepted public supplier `actual_reflected_state` has four arguments L,q,j,hj and returns the complete reflected record:

```lean
actualState L q (L-j)=
  ⟨(actualState L q j).overflow,(actualState L q j).high,
    (actualState L q j).low,
    if carry q L=0 then -1 else Int.ofNat (output q j),true⟩
```

Four new `change ... at raw` statements express precisely this same equality using the already defined local alias s. They cover the nongrowing upper mirror at row a/index j, the P mirror at row1/index j-1, the F mirror at row8/index j+1, and the E mirror at row9/index j+2.

Expanding s in each new statement gives the exact original supplier instance. The source indices, reflection indices, delay expressions, complete record fields and original fit proofs are unchanged. The existing index and overflow/low/high rewrite facts now match the written local-alias terms.

All six original restricted `simpa only [...] using raw` calls remain byte-literal. In particular, the H and G blocks that did not produce these diagnostics remain unchanged.

## Boundary score bounds

The accepted boundary supplier already returns lower bound5 and upper bound7 for the score at W1. The two previously inferred local bindings are now explicitly typed as:

```lean
have lower : 5≤upperScore (s (W 1)) := boundary.1
have upperBound : upperScore (s (W 1))≤7 := boundary.2.1
```

These are definitionally the same accepted bounds. They use the same written score expression as the retained residue equality `upperScore (s (W 1))%11=9`. The final omega call is unchanged. No new bound or assumption is introduced.

## Exact preservation

There are exactly five unique ordered source spans, with a complete byte-for-byte inverse to 792fc65622a06503917e59d4cbdfdfc3e6c40f4b. The four imports, namespace opens, source options, both complete predicate definitions, both public theorem headers and whole returns are literal. The public interfaces remain full8 plus full14, with all22 supplied audit arguments unchanged.

The selected audit remains 0a981316043f62c2ac56487c4e6c27de20eb2770. The current upper-profile theorem, the complete original next-case alternatives, the same tracked first-exit witness, the reflected state records and all previously returned correlations are unchanged.

The selected repaired source is c4a1a435a0d4580a0fd93a1ee2f9c1f9f46f2a72. The exact source, audit, supplier headers, original diagnostic, forward spans and full inverse are included in the repair record. Construction checks verify syntax-level identities and source/API bindings; they do not execute Lean.

## Verification status

The original failure is observed native evidence. The repaired source has not been compiled, replayed or audited natively by this author. Independent source review and the next root-owned native continuation remain required. No accepted proof was rerun, no original binary or archive was acquired, and no active control, candidate or ref was changed.
