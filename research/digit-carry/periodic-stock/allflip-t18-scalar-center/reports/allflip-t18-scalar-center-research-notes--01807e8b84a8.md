# Allflip T18 scalar3 normalized center

The original allflip opposite-port normalization gives the padded reverse-complement map (K' = P-2-K-R(K)) with a zero prepended at each true growth, and requires (K+R(K)+1<P). This checkpoint concerns the two surviving maximal-density T18 calendars from the earlier temporal head gate: `001001010101010101` and the primitive T9 `001010101` (twice for T18).

The exact [bounded-cap-obstruction.js](bounded-cap-obstruction.js) enumerates the true pair-sum and carry-layer relations described in its comments. Removing a sum-nine outer pair commutes with the allflip dynamics. With a uniform bound on the number of endcap pairs outside a pure normalized digit-three stock, only finitely many such removals are possible at a fixed cut. Afterward:

- For the first calendar, the nonpeeling outer pair sum has a unique recurrent waveform. An arbitrary second-layer carry graph has 494 edges and empty recurrent trim; this is independent of all deeper digits.
- For the second calendar, the outer waveform is again unique. A pair of ordinary layers over scalar3 has 3,325 edges and recurrent trim 17 states/24 edges; every recurrent inner pair sum is six, with carry zero and growth prepend three. Thus that inner layer eventually joins the scalar3 stock. Iterate through any finite endcap bound. Finally the special outer layer over one remaining ordinary layer has 54 edges and no recurrent state, and direct scalar feed contradicts its forced flat carry.

The exclusion permits arbitrary internal temporal choices and all temporal multiples under these exact clocks, but assumes a fixed cut with uniformly bounded cap over scalar3. It does not exclude a growing or repeatedly reanchored cap, another body, another calendar, or the existence of a decimal Lychrel seed.

Run `node bounded-cap-obstruction.js`. Exact source independently replayed by the root researcher.
