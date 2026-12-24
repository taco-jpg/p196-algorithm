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

## First actual compilation and narrow repair

Run `51658189599` failed only at the first canonical-head positivity goal,
`0 < (5 : Fin 19).val`. The repaired source
`c448882d34e66cafbafc61a53c280fa20947e39bfa2e6e8105c95f76642d7a99`
exposes `0 < (5 : Nat)` and proves it by kernel-reduced decision. All five
propositions and imports are unchanged. The original failed source, complete
artifact, compiler output and repair diff are retained under `attempt01/`.
The first run rebuilt the five old import objects; each is byte-identical to its
original accepted92af object. Retry reuses those exact objects and their genuine
current Lake metadata, without manufacturing replay keys or forcing an old trace
onto an already accepted object. Archived original traces continue to bind the
original acceptance; current Lake trace hashes are reported separately.
