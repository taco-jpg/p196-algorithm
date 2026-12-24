# Verified forward carry family

The original canonical verification at source f46095e3aba623ec68298603cc6c6733c600a839 passed in run51662109622/job159693618671. One new module was compiled, freshly replayed with the official matching kernel checker, and three imported endpoints passed the axiom audit (only propext and Quot.sound).

Module: P196.Actual196NongrowthAdjacency.ZeroGapCarryCompletion. Endpoints: source_prefix_output, source_prefix_zero_gap_iff, source_prefix_fourth_of_inward_zero. Every complete Admissible(L,q) with L>=4 and prefix(9,9,10,9) grows to a successor with prefix(10,9,0,b), b=carry q(L-4). Under b=0, L>=5 and successor coefficient4=9+(q4+1)%10>=9. The source is the same supplied physical word throughout.

Original complete evidence artifact17798249281 is 6520866 bytes, ZIP SHA256 cef25b84dda01b02a0ac940892a21ad32e2c853385c1c91a369d9e1048c73150. It contains the actual canonical JSON report, original sources, new object/trace, actual ledger, original dependency acceptance reports, intake and comparison receipts. The acceptance-record file here is an exact parsed record from the actual job stdout, not a replacement canonical report. The original ZIP is still an Actions artifact; it has not been embedded in this commit. Its current expiry is2027-01-23.

New module replay key:87cc2001a0fd0ed5616a7ed4ccfe981d8ca6e0629c2fe5e3268c2ce0f7343702. Foundation source and all seven build products remain byte-identical to their original accepted inputs. Foundation was not selected for a fresh official replay.

The failed first forward build remains in forward/attempt1, including actual log and original source. The earlier generic inverse attempt remains archived and will not be retried by90; researcher11 is its sole executor. The current new fourth-coefficient bound was requested by11 for the actual-k4 positive-fourth consumer. That consumer is not proved by this module. The original196 conjecture remains unresolved.

Continuation source: forward/future/ZeroGapInteriorMarker.lean.txt (uncompiled), an exact all-width source-coefficient criterion. Current priority is reuse by11, then its separate finite marker criterion without duplicating existing generic carry results. P196 research continues.
