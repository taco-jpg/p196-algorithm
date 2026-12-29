# Measured fourth-cell carry normalization repair

This source-only successor addresses the three Omega errors at original lines 409, 411 and 418 in run 52441050620, job 162223920662. One 71-byte insertion explicitly changes the already obtained facts to `carry p 4 = 0` and `carry p (L-4) = (17+w)%2`. This exposes definitionally equal numeric indices before the existing proof tails.

All 30 declaration headers, the other 29 complete declarations, both full public proofs/types, all canonical histories, carry vectors, widths, clocks and the original 6,004-byte audit remain literal. The new source is 30,560 bytes. The failed-stage `sorryAx` output is diagnostic only. Native acceptance is still pending.

The ordinary saved parser result and concise diagnostic are retained as measured evidence. The original log was not read or reacquired, and no parser, Lean, native, archive, object or ref action occurred in this author lane. Actual source/API binding and complete portable author reproduction follow as additive documents.
