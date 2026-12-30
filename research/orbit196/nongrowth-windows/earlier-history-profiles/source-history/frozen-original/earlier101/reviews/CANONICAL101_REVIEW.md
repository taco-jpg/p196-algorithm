# Independent review of the actual earlier101 restriction

**Verdict: specification pass.** The reviewed canonical endpoint preserves the same physical `u -> v -> r -> g`, literal initial value196, exact time `t+3`, exact output width `L+2`, and every active output column. No specification issue was found.

The input is a canonical representative of `orbit 196 t`, with width at least2, outer column13 and actual carry pattern101. The physical theorem derives outer columns4,9,10. It forces source second column5 or14, with the correlated source reflected carry0 or1, and second columns9 in all three following rows. Full finite-word admissibility is retained; no selected seed or tail restriction replaces it.

`canonical196_101_second_profile` obtains its canonical output from accepted Foundation `iterPairs_representation`. Its exact `iterPairs` equality has widths `L`, `L+1`, `L+1`, `L+2`. The orbit-addition identity transfers three steps to `t+3`. The output map covers all indices below `L+2`; no equality outside the finite active width is asserted. This produces an existential canonical representative of the same output number. It adds no independent map premise.

The physical and canonical source hashes are respectively `5308d4fe6a5afd7dd63df336364a00671b022d2f18b4535a7f80478dd1cfc5dd` and `df8f4dd745a5bb00ef131a43b02e6357f7bbd61913c40545cd33eb5aede03c38`. Existing owner receipts record successful physical compile02/replay04 and canonical compile06/replay07. Imported full-statement audit09 succeeds and reports only `propext` and `Quot.sound` for the two theorem endpoints. The review read those receipts; it launched no compiler or checker and changed no author source. Failed earlier attempts remain preserved by the owner.

The result is conditional on an actual segment satisfying the explicit premises. It neither asserts occurrence of that segment nor proves the source-only global K3-not-nine earlier-history cover. That cover and `HeadCases` receive no checked credit from this module. P196 remains unresolved.
