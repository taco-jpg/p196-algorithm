# Generic early-prefix transport

## Exact result

For arbitrary natural k, actual clock t<100, a canonical representation d of orbit196(t) with width W, and k≤W, the new theorem returns both

- W equals the original accepted early-row width at the SAME index t;
- the first k folded coefficients of d equal the first k folded coefficients of that original row.

The public names are `earlyPrefixWidth`, `earlyPrefix`, and `actual_early_prefix_data` in `Direct196Overflow.BActualEarlyPrefix`. The returned width equality keeps an early-table exclusion guarded by its actual saved width. It does not assert a new exclusion set.

## Proof and reuse

The sole project import is the original HDescendantForwardInvariantExclusions source 08b3b48982804a2b470a94dcd5ad9677af1615d6. The six exact private names are earlyDigit, earlyWidth, earlyNumber, early_canonical, early_number_eq_orbit, and early_rows_checked. Their defining module and namespace are identical and pinned in the full inputs.

The saved canonical witness is rewritten using its original orbit identity. The accepted canonical_unique API then gives W=earlyWidth(t) and equality of both digit functions at every index below W. The original row check supplies W≥3. For each j<k≤W, both j and W−1−j are within width, so the same folded coefficient agrees. The accepted wordPrefix range-map identity and the pinned Lean4.19 List.map_congr_left API assemble these coefficient equalities for arbitrary k. The empty k=0 case is covered by the same proof.

The proof generalizes the canonical and coefficient transport blocks of the existing source-only be316 helper. Those two blocks are compared exactly modulo the declared macro rename and whitespace. That helper is not imported, edited or admitted as a provider. The original accepted finite table, row checks and orbit proof are not copied or recomputed.

## Dependencies and audit

The minimal plan 113877a58110b6e0218abcc3b26e8dc9c9733c97 has27 literal original providers, no pending suppliers, one source-only target,28 reachable nodes and43 project edges. The two definition bodies and one complete theorem type have full and imported audits. Ordered stage-query counts are [3,0,3,3].

The reproducible author checker passes75 checks. Ten author assessments record the source/API argument. This is not an independent peer and not a Lean acceptance. There are no new finite lookup declarations, native entries, provider replays, object acquisitions or ref actions.

## Bounded reuse search

The retained PrefixCertificate APIs provide rank-based backward-path bounds. The inspected foundation BlockCertificate and representedBy_closed interfaces concern forward closure. Neither inspected interface directly supplies the actual-time backward-closed-set induction requested by Root; Root owns that separate induction. This observation is bounded to the exact retained sources and is not a repository-wide novelty claim.
