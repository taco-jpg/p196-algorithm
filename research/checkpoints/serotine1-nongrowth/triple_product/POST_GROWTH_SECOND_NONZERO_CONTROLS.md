# Post-growth second0/1 controls with nonzero modulo9 residues

Status: source only; native compilation, kernel replay, 和 imported endpoint audit remain pending.

Source: `P196/Direct196Nongrowth/PostGrowthSecondNonzeroControls.lean.txt`.

SHA256: `a1453f4f2e3794e69d9af7433292d216f2f2b0d95a6291ffee3bab87a1825ccf`.

The source preserves both prescribed seed formulas. `seed false` adds the second high9 digit; `seed true` omits it. Both include `100529*10^6 + 10^4 + 1`. The twelve orbit-table numerals come directly from `two_second_controls_mod9.json`, SHA256 `8a7cea64fed2f27e4bd08d0d0302fedb1756ab6bfc2d0dc9aced7965e357619b`. No arithmetic trajectory, residue calculation, graph query, or seed scan was executed during source preparation.

The same six endpoint proof shapes as accepted `PostGrowthSecondControls` now specify the new histories: canonical widths18,19,19,19,19,19; actual terminal-carry clock10000; first palindrome at5; post-growth outer1 和 second0 or1; first palindrome four steps after the actual growth output. Original numeric orbit, palindrome, canonical, column-sum, 和 carry definitions remain in use.

Two additional endpoints state, for every `k≤5`, that the actual residue equals `2^k % 9` 和 is nonzero. Their source bodies reuse the exact-orbit table; nonzero follows from that residue identity 和 a bounded Fin6 power check. No later-time or broad residue classification is claimed.

These pending formal controls address the nonzero-modulo9 restriction while retaining the exact physical growth/nongrowth history. They assert no orbit196 membership or predecessor of the seed.

The sole import remains the accepted Foundation. The companion JSON preserves its source/object/trace binding, the accepted six-endpoint pattern, all eight new endpoint names, 和 remaining verification obligations. Peer review has not occurred because the peer is preserving the prior controls receipt. The frozen separator packet 和 all accepted source bodies remain unchanged.
