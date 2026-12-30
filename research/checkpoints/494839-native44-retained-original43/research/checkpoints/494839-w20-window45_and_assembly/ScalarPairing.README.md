# W20 scalar-stock pairing adapter

Status: source draft; no compilation or replay run by this agent.

`P196/W20ScalarT240/ScalarPairing.lean` supplies only exact list gluing for
the full W20 cap-return binder. It imports the established
`P8SharpShield.pairs_frame` and the exact `W20ScalarGauge.window`.

Let `U.length = V.length`, and retain both normalized digit blocks.

* No overflow: pairing `U ++ replicate L d ++ V` gives the mirrored frame
  with exterior `zipWith (+) U V.reverse` and center `replicate L (2*d)`.
* Overflow one, one scalar digit: pairing `U ++ [d] ++ V ++ [y]` gives
  `frame (window 1 y d U V.reverse) []`.
* Overflow one, two scalar digits: the same formula with `[d,d]` gives
  center `[2*d]`.
* If the actual fixed crop identifies that window with `dst ++ [s]`,
  its two terminal copies become the exact center `[s,s]`.

These identities require neither source symmetry nor a guessed carry.
They are valid for empty side blocks as well; positive physical width is
retained by the original `edgeB`, outside this list-only module.

The generic normalization dependency is already public:
`V3FiniteReturnBridge.canonical_of_frame` in
`lean/P196/V3FiniteReturnBridge/CentralIteration.lean`, Git blob
`994de15cb79cc561728f7571bd607c85de4172aa`.
It supplies canonical digits from bounded frame/center, nonempty frame,
the actual two possible upper carries, their common overflow, and the
zero-overflow nonzero-most-significant-digit condition.

`P8SharpShield.pairs_frame` was read at Git blob
`27d32759864a7229d15b343120eeca8688bdd6c8`.
`W20ScalarT240.GaugeLists` was read at Git blob
`50e57a8dc9a80b9eec7d0e7a0cb0b5e033561c20`.
No generic normalization or temporal iteration theorem is reproved.

Ownership: runtime_setup owns this small adapter; semantic_review owns
the physical exterior facts and temporal full-cap assembly; root owns
independent geometry review, hosted verification, and publication.
