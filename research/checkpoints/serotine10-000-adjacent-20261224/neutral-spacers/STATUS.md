# Neutral-spacer extension — source stage

The two Lean sources here are preliminary snapshots, outside the active build.
They have not yet been compiled or accepted. No native process has started;
the shared native gate is held elsewhere. The intended dependency is the
unchanged SmallFlankObstruction source by researcher29, SHA256
4ef824ff5998e0ee80da9009b1d2163fc84c7257c1c4ce742dee7827b1bcb7e2.
Its remaining verification evidence is being requested before import acceptance.

Claim: p196-000-small-flank-obstruction-neutral-nine-spacers-r25.
Original result290 remains accepted at f3bce8d90d8e3bae045966eab1ca76d7a777d4be;
the later exact all-length factorization is published at
4163b075b939a4b2259cdfe47cf6911d153353b5 with all three local gates passed.

The proposed proof uses the accepted ten-edge relation: a nonstationary nine
edge has first carry state3. A low left flank forces first low carry0, 和 a
low right flank forces final high carry0. Each intervening nine run is therefore
stationary in the entire Fin16 product state. Reuse researcher29's original
three-edge obstruction after deleting only those stationary runs.

Intended new original-word exclusion: x,9^a,y,9^b,z with x,z<9,
y in {4,14}, 和 any a,b>=0. For the ordinary196 consumer all three actual
nongrowth transitions remain explicit. The word0,9,14,9,0 passes each separate
accepted maximal-nine-run flank test, so this is a coherent strengthening.
No arbitrary-word realization, all-time invariant, or P196 verdict is claimed.
