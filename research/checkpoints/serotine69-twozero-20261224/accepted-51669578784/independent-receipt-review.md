# Independent original-receipt review

**PASS_ORIGINAL_TARGET_RECEIPTS_AND_PORTABLE_INVENTORY.**

Original run `51669578784`, job `159718297261`, producing commit `cf412718de9df90c42e6bda4fb53212f06ab368f`. Mathematical source reviews10/25 remain reused.

| Module | Endpoints | Source SHA256 | Object SHA256 | Compile / replay / audit seconds |
|---|---:|---|---|---|
| `TwoNongrowthPrefix` | 3 | `53cdba87d9668b2469cde8a6fe5879a7a2dd3f353a20f8eacf203b5d7eb5ebc5` | `bd5b53bb893f62b3380a90e6320c80c9f089e07215b94326306e7666a244c82e` | 0.755625 / 0.505415 / 0.405192 |
| `TwoNongrowthAncestry` | 4 | `acb56d6f788e1db2df2f1d4c3572fdf716f094f4dc7b6346a67a1a8c70ee4580` | `821a7474d63c717eb83feee2777f380f17f94ca757a70e1295368f6d19578f28` | 1.008494 / 0.607311 / 0.455119 |
| `TwoNongrowthBeforeNine` | 4 | `7838798d356aeb271d65ccfdebca37c46f664eac31749b1dedb593af33f01f72` | `49128a47067dd5e136d5b4b8c320099d616fad33a505f98bf937123b7a609b47` | 0.705963 / 0.455144 / 0.505677 |

## Actual receipt verification

All nine original proof stages exited `0`. All eighteen raw stdout/stderr hashes 和 byte lengths match their standalone receipts, embedded result records 和 original member bindings. Every target object remains identical across compilation, official replay 和 imported audit. Each verbose replay log names exactly its single target.

Actual imported audits execute `#check` 和 `#print axioms` after importing the emitted object. All eleven complete printed types remain in original raw stdout. All eleven axiom reports contain exactly `propext`, `Classical.choice`, 和 `Quot.sound`; `sorryAx` 和 custom axioms are absent. Original source identities remain `53cd…`, `acb56…`, 和 `7838…`. **Explicit expected-type examples were absent; no such checking is claimed.**

## Accepted imports 和 runtime

The original input archive was independently rehashed: `9188105` bytes, SHA256 `42f3827299d2cecc7ca739f5bcafc51fceb74be0ecf0cc60dc8a842a5a93773a`. All sixteen accepted source/object pairs 和 twelve actual traces were read in memory 和 matched against the result, original unpack inventory 和 original artifact inventory. Four direct-Lean objects retain absent traces. Original controller freeze enforcement covers imports before 和 after each stage. Dependency compile/replay counts: `0 / 0`.

Actual version: `Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)`. Recorded Lean binary SHA256: `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023`. Official checker source commit: `e11f65c651edd58d68ba260015d2bfde5102cd7f`; recorded binary SHA256: `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`, `154840392` bytes. All21 tracked-source hashes match the exact original identity receipt `64b07629bb5a3150bf68b168ed707e1e684df2fb6a8e7816ad9113422982dc39`. Cache rebuilds 和 runtime substitutions: `0`.

## Portable preservation

Portable ZIP independently rehashed: `323440` bytes, SHA256 `5c902945f8754f31c1e020b596ef96b53d7a5e49e06f6d2a43a9b085daa8437f`; CRC passed. All48 retained original members match ZIP, saved local bytes 和 the227-member inventory. All36 target-specific source/object/audit/stage members are retained, plus12 runtime/collection/binding members.

The sibling `original-members.json` explicitly enumerates179 omissions:151 fixed original-packet members plus28 unchanged accepted import copies (16objects 和12traces). Every omission retains its reason. New target objects 和 stages are complete. The companion manifest remains outside the ZIP. All223 inner artifact bindings agree with the inventory; the four exclusions are the root 和 three historical `artifact-bindings.json` files.

Original full artifact identity, supplied by coordinator: `17801673372`, `26684117` bytes, SHA256 `96ba57a3f92a283a1ce30a815b365f475cc3efcd299eced4906b0cbcd91f243a`. The full original ZIP was outside this reviewer intake; its whole-archive digest was not independently recomputed. Portable ZIP 和 original input archive were independently checked.

## Outcome

Concrete receipt/binding blockers: `0`. Completed independent checks: `225`. New Lean/checker invocations, proof tests, remote writes 和 mathematical source re-reviews: `0`. Runtime findings use preserved original measurements; runtime binaries were not invoked. Whole-repository integration 和 unrestricted P196 resolution remain outside this review.
