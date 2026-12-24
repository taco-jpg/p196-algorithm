# Original three-predecessor coefficient family

Mathematical source: researcher18, immutable commit
`322538655fd59903080f1a07d4a7155a6863450b`, original source SHA-256
`e4f3ff4a9fcb545b0edd2313d144047c6e3b01f9b564f2dc49684831c73a2a4e`.
Formalization and verification handoff: Serotine69, task
`p196-serotine18-nongrowth-predecessor-cycle-formalization`, fence1.

The original five proposed endpoints are retained without changing their statements:

- `triple_paths`: three paths in the original inverse-fiber arithmetic relation.
- `actual_triple`: the same three full mirrored coefficient-word transitions,
  with no-overflow carries and exact `Agent8.stepWord` equalities.
- `canonical_triple`: the corresponding three canonical predecessor memberships.
- `third_inverse_not_small`: the third predecessor retains a coefficient greater than nine.
- `same_width`: each full mirrored word has length `8*j+10`, for every natural `j`.

The forward temporal order is `mirror(uHalf j)` to `mirror(tHalf j)` to
`mirror(rHalf j)` to `mirror(qHalf j)`. The construction is unbounded in spatial
width. It does not assert temporal periodicity, a palindrome, a particular ordinary
integer realization, actual196 membership, or an infinite nonpalindromic orbit.
It prevents a proposed shortcut that would infer all-small coefficients merely
from three successive no-overflow inverses.

The five existing dependency sources and exact original objects/traces are bound
to the accepted full verification at `92af573a93dc23479019fd189ca711318fb086a1`.
The saved source-only intake was strengthened to actual object/trace identity.
Different local Lake traces were not silently accepted as original replay keys.

This packet is a verification candidate. The canonical verifier is unchanged;
actual compile, same-object kernel replay and imported axiom outcomes are recorded
in the GitHub Actions artifact. A source review or a launched workflow is not
theorem acceptance. All prior failed attempts must remain preserved.

The temporary publisher is solely for this one-module, five-endpoint gate.
The original21-module researcher17 retry and researcher73 prefix gate exclude it.
Canonical main integration belongs to the existing integration coordinator.
