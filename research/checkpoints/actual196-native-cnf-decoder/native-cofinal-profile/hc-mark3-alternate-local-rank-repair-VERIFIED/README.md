# Alternate marked HC local rank repair — verified

This packet proves a local refinement result for the actual two-state group flipping on coefficient 3. It does not prove unrestricted DFA impossibility or any actual occurrence in the 196 orbit.

The selected source HC(73,13,2), packed 308852, literal slot 4, has old rank 1. The original transition/terminal invariant over 52 backward-cone nodes forces every physically eligible marked Link from this source (letter 3 occurs) to output compact81 and literal slot7. Every nominal H target there has old rank >=5 and every nominal C target has old rank >=3. Hence the original fixed-rank action cover fails at group1, not just in a sampled finite graph.

The physical cofinal paths are checked using 18 mixed nodes, 22 literal original MixedArc gates, and five arbitrary-width witness families, including actual parity, carry, terminal, and group constraints. Group0 has rank1 to denied compact23/slot7 rank0. Group1 has a path from packed308852/4 to packed342943/7 (group1), then packed95798/3 (group0), then denied packed468654/6 (group0). Its repaired rank sequence is 4,3,2,0. Both physical parities are covered. With downstream old ranks fixed, the minimum local source rank is exactly 4. The sparse patch preserves the previously repaired source rank7.

The previous predecessor packed295996/0 retains its exact group0 alternate edge (2 to 1), but group1 alternate edge 2 to 4 is no longer strictly decreasing. Retaining that exact edge would require predecessor rank at least 5; this is not a forced global rank increase.

Under original Closed/Safe/seed and eventual HC+group+parity factorization, both alternate group/parity cofinally accepted fibers are now excluded by exact physical cofinal paths. No global action cover, arbitrary-DFA theorem, or actual-196 occurrence is claimed.

Lean 4.19.0: 15 strict source builds, identical original object kernel replays, and fresh imported audit of 162 theorems and 55 definitions passed; only propext, Classical.choice, Quot.sound allowed. Exact source/object hashes and logs in receipt.
