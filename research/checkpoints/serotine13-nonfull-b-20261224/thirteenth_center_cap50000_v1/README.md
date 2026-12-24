# Thirteenth original-clock centre discovery: capped checkpoint

Status: NUMERICAL_ONLY_PENDING_LEAN; open graph; P196 unresolved.

Clock: `[0,1,0,0,1,0,0,0,1,1,0,0,0]`. Ordinary target: `[11,11] ++ replicate m 0`. Original odd-source centre: `some (2*d)`. Exact flush: `[11,11]`, final centre zero. Qualifying condition: `m >= 12`, source residue `(r+d) % 11 = 0`.

The cap interrupted the run at 50,000 physical states, 77,621 edges, 30,924 completed physical expansions, 147,819 augmented states, 194,842 augmented transitions. Four physical nodes admit exact centre closure. Qualifying controls reached: zero. Full closure established: false. Both physical exploration 和 augmented propagation remain incomplete: 19,075 physical states remain queued; node 30,924 is interrupted before child index 9; four augmented updates remain queued. Exact pending children, cursors, parents, frontiers, centre records 和 arrays are preserved.

The first four prefix layers are reused from 2300415ba9307a0b3807462310b163de1d29cae0. Completed twelve-port suffix transitions are reused from 52d1d1fd375e72ed7f83f8e040907f2aa5ea147b. Repeated prefix queries: zero. Recomputed completed twelve-port transitions: zero. New twelve-port component queries: zero. Native Lean/checker processes: zero.

Concatenate snapshot.part000 through snapshot.part005 in numerical order. The complete gzip-compressed tar archive is 1,021,912 bytes; SHA-256 1f8500039297a664d2fd525351a35b1f1761bb8c10bf5a29ddb9d053d1c1717d. SNAPSHOT_MANIFEST.json binds all archived files. Original run sources, inputs, logs 和 specification remain unchanged. This checkpoint supplies discovery evidence, without a Lean-verified exclusion claim.
