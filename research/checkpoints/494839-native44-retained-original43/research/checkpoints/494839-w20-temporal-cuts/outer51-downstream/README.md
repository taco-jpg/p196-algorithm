# Outer51 downstream continuation: three canonical candidates

Status: SOURCE-ONLY; CANONICAL COMPILATION, REPLAY, AND AXIOM AUDIT PENDING.

This continuation extends the historical two-module/eight-endpoint package at
`027fc551e01cd4289565fe8fc6b5bd511c1fea85` to three modules/nine endpoints.
It leaves both reviewed proof sources unchanged:

- `Outer51Downstream.lean`: SHA256 `3138bd488926774be457d646edbb4205ae3ecdef1504ff08f2bd68575bf06a48`,
  Git blob `dc5f664c166b310d9bcfaf03dce8097165feb5e3`.
- `Outer51DownstreamCaps.lean`: SHA256 `c4f096be1bb8b948e67baae0e7a0c883987cc5d373bfe3970fc1211a7b020266`,
  Git blob `738fd8b5ca95b4c53806d7a86fe12e938f9433f5`.

The new canonical candidate is
`lean/P196/W20ScalarT240/Outer51LightLimit.lean`, with one endpoint:
`W20ScalarT240.Outer51LightLimit.phase50_pair_constraints_allow_third_five`.
Its source bytes are unchanged from the isolated `.lean.txt` limitation draft,
SHA256 `6bf639ec21243e5b57f5887e336c948eee78a720834195ad394789e2fc0268b4`.

## Exact limitation

The original `ExceptionalPrefix.partialEdgeB` accepts both literal phase50
edges with inward0:

- `[0,8,5] → [6,8,13]`;
- `[0,17,5] → [6,8,13]`.

The theorem also checks the actual head domains, source second-coordinate
membership in the explicit list `[8,13,17]`, target membership in `[4,8]`,
source third5, and target third different from9. The proof has two closed
`decide +kernel` branches.

This is a witness to the limits of those one-edge necessary conditions. It
does not claim that either source extends to an actual cap, satisfies the
omitted full low exit or scalar boundary, or participates in a complete return.
It does not claim a general derivation of the two proposed second-coordinate
lists. The stronger Forward premise in the original downstream package remains.

## Dependency and integration contract

The light module imports only the accepted `ExceptionalPrefix` and
`HeadDomains` modules at main
`dd106cd8c8873e38494b5f844541bc37a31ba803`:

- Spec Git blob `de7351243e4138128234e625253cd72c0a45e6e8`;
- ExceptionalPrefix Git blob `964b3449b2540a42500384fc6acd7d3fcd5ecbaf`;
- HeadDomains Git blob `4ff24bf0716b9f395b5ba8ef16223f320932193e`.

The extended registry keeps project ID `W20Outer51Downstream`. It contains
three module entries, nine endpoint entries, exact endpoint-to-module mappings,
and two roots: the actual-cap wrapper and the independent light module.
The report contains one top pending-status line. The new module is a candidate
for a later canonical gate; this handoff does not change an active branch or
the canonical verifier.

All actual new text is handed off through Git blobs. The manifest names every
blob and the unchanged source identities. The parent owns the excluded remote
checkpoint and eventual canonical gate. No compiler, gate, census, solver, or
propagation run was started for this continuation.
