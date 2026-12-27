# Fifteen-row 1000 forward lengths

This checkpoint preserves complete frontiers for m=5 through m=25 by lossless same-parity deltas and both current full parity snapshots. Every delta was independently replayed and compared byte for byte with the computed frontier. It reuses the exact guarded seven-column initial set and complete reverse closure from c71f567db0e6728f6750771d77e00a4c35b560e7.

Acceptance occurs at m=17,21,23,25 within this saved range. No even m is accepted. No periodicity is claimed yet. These are exact computations in the selected finite product and centre model; graph completeness is not a Lean theorem here, and no actual196 history or native verification is asserted.
