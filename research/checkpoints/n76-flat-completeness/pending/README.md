# Pending carry comparison

These three candidate modules are **unverified** and outside the active build. No new theorem is asserted here. They are independent of the four previously checked modules except for the shared TraceRealization import.

The proposed improvement to the existing ten-pair carry criterion uses seven full pairs from an odd phase, then one directional stream. The plan compares two original First228 streams at any offsets congruent modulo 76. If successful, a missing terminal match would be narrowed to the same coefficient differing by 16 with both outgoing carries opposed, unless the streams already agree.

* OppositeOutlets first attempt used Lean 4.19.0 from src, `lean -j1 -o "$LIB/P196/N76LiteralBridge/OppositeOutlets.olean" P196/N76LiteralBridge/OppositeOutlets.lean`. The bounded runner reported `OppositeOutlets.01 -9 300.839 224712`, meaning a 300.839-second wall time and 224712 KiB peak child RSS. No compiler output, accepted object, replay or audit. The host showed load 79.96 during that run. A longer single-threaded retry is queued.
* SevenModulus and ShortHistory are queued in dependency order. No pass or exclusion is claimed for either.
* An optional import-only attempt of CarryCountCuts, to access the already known width transport, exceeded 220 seconds. That file is absent from the successful closure, which instead states the exact width of all 228 words explicitly.

Keep the previous checked evidence and immutable proofs unchanged. The original 196 question and existence of a suitable seam remain open.
