# Original three-predecessor coefficient family

## Current acceptance

**All five original endpoints passed canonical Lean verification at
`5b334ea028bc39250d906c2248188b7db70b8539`.** Actual run
[51659011572](https://github.com/taco-jpg/p196-algorithm/actions/runs/51659011572)
strictly built the repaired source, replayed its emitted object with the official
checker, 和 imported all five endpoint types/axioms. The independent acceptance
audit confirms every original artifact binding. The original conjecture remains
unresolved.

Repository maintenance subsequently passed in actual run51661420340 at
`4db13b25288f04d0099309300e010137bb7ca7cb`: catalogs, references, checkpoint
provenance 和 preservation all returned zero. The completion reused the accepted
proof receipt 和 exact producing cache, recorded the actual checker identity,
和 invoked no Lean compiler or checker. Earlier failures remain preserved.
The final receipt is in `completion02/original_artifact.zip`, SHA-256
`f2e6f05c6e77948fb9abbcaa234eaf583ce485869e7e333fe8e8fbc430a2facc`.
Main-branch integration belongs to coordinator28.

| Endpoint | Observed axioms |
| --- | --- |
| `triple_paths` | `propext` |
| `actual_triple` | `propext`, `Quot.sound` |
| `canonical_triple` | `propext`, `Classical.choice`, `Quot.sound` |
| `third_inverse_not_small` | `propext`, `Quot.sound` |
| `same_width` | `propext`, `Classical.choice`, `Quot.sound` |

Exact accepted source SHA-256: `c448882d34e66cafbafc61a53c280fa20947e39bfa2e6e8105c95f76642d7a99`.
Emitted object SHA-256: `a3a302b0493fff3ecf7f87fe0bac856f9e1262b4cdbe0bb8a90a2e6f5f114e24`.
Canonical report SHA-256: `6d21bb4e406e398ef09864f43a46a156d83c8731cd3c5717554bd13391605bdf`.
Original artifact SHA-256: `47cda30562c6be2f33bc4b13e08372dab5fdf57b1428e696d3e02eb292b355ec`.
The complete actual report, emitted object, trace, raw native commands, full logs,
input bindings 和 maintenance failure remain in `attempt02/original_artifact.zip`.

## Original mathematical source 和 verification scope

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

The canonical verifier is unchanged. Actual compile, same-object kernel replay
和 imported axiom outcomes are preserved in the original GitHub Actions artifact.
Both actual failed attempts remain preserved: the original proof elaboration
failure 和 the subsequent documentation-reference failure after Lean acceptance.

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
