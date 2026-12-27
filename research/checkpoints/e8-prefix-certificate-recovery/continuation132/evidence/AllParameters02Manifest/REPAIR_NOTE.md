# AllParameters explicit-row repair02

Source-only, uncompiled. The original Six18 run stopped in TemporalCarry before this module was reached.

The sole changed region is inside private theorem `actual_phase_five_profile_edge`. Both accepted LocalColumns recurrence helpers now receive `fullRow k R 5` explicitly. Their common source-cell bound follows from the existing `i ≤ n`, `r+n < (R 0).length` 和 SAME-history row-length equality. The helpers require the current index strictly below the row length; their successor scan may equal the row length. The endpoint case `i=n` is therefore preserved.

The three public statements 和 all three public proof bodies are byte-exact. All eight declaration headers, seven entire declarations, three private forwarder macros, imports, options 和 print order are unchanged. The exact inverse restores the full historical source `79d91ebcf99866159fda30055eab9a7b4370d177` from one bounded region.

The selected accepted input remains the admitted Native9-derived625 with 103 complete required records. Profile, Exceptional 和 repaired Temporal are explicit pending providers at this authoring boundary. The current Temporal source is `54543eef18b03ed349b9fe29e70c0a72d8a4d5b5`; the three private exports used here are byte-exact against its historical source. Its separate finite-witness proof repair is not attributed to this AllParameters change.

No compiler, proof replay, original archive/log acquisition, control workflow or ref mutation is performed. Future actual native validation remains root-owned.
