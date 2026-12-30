# Three-tag refinements for the actual 196 checker

**Decimal 196 remains undecided.** This packet builds on the [bounded terminal
graph](../shortest-terminal-paths/README.md) and the [binary
covers](../parity-covers/README.md). Every saved refutation starts at the
literal decimal seed 196 or at an exact iterate of that seed. The full carry
product explores all admissible widths for safety and successor closure.

## Transition construction

The state augments a prescribed base state with one of three tags. A
letter advances the base state and applies the selected tag map of that
edge. The initial tag is zero. Mixed trials choose one of the six
permutations of three tags on each edge and require both a transposition
and a three-cycle. Tag labels can be transported into each new base state
along a directed spanning tree. This conjugates the transition maps by
state-dependent relabelings. In particular, if the label change at the
predecessor is (r) and the map on the tree edge is (f), use
(rcirc f^{-1}) at its child. The transformed tree-edge map is the
identity, and the root retains tag zero. Induction on a word transports
every run and therefore preserves its base state and its terminal tag
up to the relabeling at that state.

The merge-map trial additionally allows all 21 nonbijective maps on
three tags. It requires one such map and a three-cycle, with identity
maps on the chosen spanning tree as a restriction of this construction.
Its common-suffix cancellation in refutation cuts uses the forward
implication that equal states remain equal after reading the same suffix.
That implication holds for all deterministic tag maps.

## Search and exact limitations

| Trial | Base | Tag construction | Model limit | Refuted |
| --- | --- | --- | ---: | ---: |
| parity-52 | k52p72/001 | Two binary coordinates | 32 | 32 |
| mixed-52 | k52p72/001 | Three tags, mixed permutations | 32 | 32 |
| reset-45 | k45p72/000 | Three tags, allowing merges | 28 | 28 |

The solver imports the earlier terminal-path exclusions and blocks
duplicate transition tables before arithmetic replay. The carry-product
cap is 1,500,000 vertices per table. Every archived product completed
below that cap. The arithmetic replay checks 92 previously unseen
reachable tables and 1,472 refutation paths. It reproduces the exact CNF
hash before every model. Each path ends at a folded word whose next
decimal integer is a palindrome. Each of these tables consequently
admits no terminal mask compatible with both safety and closure.

All three trials reached their model limits. None exhausts its family.
A positive result still requires concrete rows checked by
`Agent104.DFASafety.checkBooleanCertificate196` and its original
decimal-196 soundness application.

## Replay and continuation

The arithmetic replay uses Python 3 with NumPy. The native replay
requires a C++20 compiler. The optional SAT modes use CaDiCaL 2.1.3,
a 12-second limit per round, and increment the seed after each model.
The [trial manifest](models/trials.json) gives the initial seeds.

```bash
bash run.sh
bash run.sh native
CADICAL=cadical bash run.sh sat
CADICAL=cadical bash run.sh resume
```

The resume branch searches mixed three-tag permutations over base
`k50p48/000` for 60 models starting at seed 14300. It imports every
saved cut and blocks the archived tables up to reachable-state renaming.
