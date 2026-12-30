# T72 paired transition certificate

This inactive successor to `9c70677db2a6aaba8a0f9fb40b009c354792a099` uses the original project sources from `24312e308a8bac32b6d3105f1531c98e688690c3` and Lean 4.19.0. Nothing is added to the active build.

## New checked endpoints

* T72Pair/01 proves `product_nil` and `product_cons`. A node stores two even carries, one queued high digit and two odd carries. The same middle coefficient computed on the even step feeds the odd step.
* T72Physical/03 proves `joint_iff`. For arbitrary A, x, M and Y the path relation with source A ++ [x], intermediate M and target Y, with legal initial and terminal nodes, is equivalent to the two bounded sources and the complete original `MovingWall.mwNextJ` equations at phases 70 and 71. The rows remain the same on both sides. The proof uses `V3JunctionTail.even_splice_iff`, `odd_splice_iff` and `right_carry`. Its separate `product_iff_two_edges` existentially quantifies the two earlier rows for any nonempty target.
* T72Moves/01 proves `pass_fields`. Every transition uses one coefficient from Fin 19 and two carry bits from Fin 2. T72Decision/01 proves `neighbors_iff`, `merge_iff`, `runTwo_iff` and `checkTwo_iff`. For every nonempty Y, the finite test `checkTwo Y = true` is equivalent to the existence of those two complete physical edges. This test alone does not match an earlier source.

## Evidence and remaining target

Use the commands in README.md with M in order T72Odd, T72Cut, T72Pair, T72Physical, T72Moves, T72Decision. The dependency closure now includes P196.V3JunctionTail.EvenSplice. The exact successful directories above contain recorded command lines, source, compile logs, independent checker logs, fresh imported audit and SHA-256 receipts. All three checks exited 0 per module. The nine new endpoints use only propext, Quot.sound and, on product_nil, runTwo_iff and checkTwo_iff, Classical.choice. The three check commands are also in gate.py.txt. The host paths in the launchers refer to this run. For reuse, decompress the seven checked objects under evidence/objects and match their hashes against the recorded object_sha256. The optional T72Enumeration object is independent of the paired check. The existing P196 imports are recorded with hashes in evidence/cycle-imports.json, including the additional single Cycle import for the next step.

The first two T72Physical attempts are preserved as failed. The earlier T72Census replay retry in 03 was interrupted before a completed action. Its record with no actions and empty output is **not** successful evidence. The earlier census, direct numerical orbit consumer and any return are still unaccepted. No original 72-edge cycle, all-time seed, P196 resolution, canonical catalog pass or full build is claimed. The constructive objective is to thread the same actual words across all 36 pairs with the closing output equal to the initial word.
