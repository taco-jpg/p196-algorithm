# Periodic-stock quotient (2026-12-31 Pacific)

Status: paper-level conditional existence criterion and bounded computations. No decimal Lychrel witness, no new Lean kernel check. Original definitions: `Lychrel196.step`, `orbit`, `Palindrome`, `IsLychrel`, `DecimalLychrelExistence` in `lean/P196/Foundations/LychrelDigitSums.lean`; original `Agent107.FoldedTransducer` in `lean/P196/FoldedCarryTransducer/Definitions.lean`. Existing constant-run cover at fafdab2b1c76c9d512ce8b4149c752854c6807f8. No comprehensive novelty claim.

## Exact periodic-stock lemma and cycle criterion

Fold q=(q_0,...,q_{m-1}), 0<=q_j<=18, q_0>0; optional center c is the true digit (Lean center stores 2c). Form the complete LSD-first coefficients Q=q ++ [2c if present] ++ reverse(q), L=|Q|. Physical C_0=0, C_(j+1)=(Q_j+C_j)/10 floor, D_j=(Q_j+C_j) mod 10. Append 1 iff g=C_L=1. This gives the ordinary original addition, including dropped leading zeros in the reversed addend. Fold actual opposing output digits and actual middle digit.

At interior cut i>0, i+p<=m, the exact physical block loop is C_i=C_(i+p), C_(L-i)=C_(L-i-p), and when g=1, D_(L-i)=D_(L-i-p). This is equality of the original complete transducer state, including the lag digit and started flag. Repeating the p-column input block any k>=0 times repeats the corresponding low and reversed high coefficient blocks. Equal port carries preserve all surrounding digits, growth and terminal data. The lag equality in the growing case gives the exact same pairing across the inserted block. Thus the actual output digit-pair block is repeated, not merely its coefficient sum, and the palindrome flag is unchanged.

Normalize a periodic stock as (P,B,S,c), |B|=p>0, base P B^4 S, parametric row P B^(4+k) S. The second B copy is a guaranteed physical loop: coefficient carry functions on {0,1} are constant or identity, so the composite is idempotent and both carries have stabilized by that copy; the preceding high digit and last high digit of the copy coincide in growth mode. This includes all-nine blocks.

Compute the base's exact step. Extend the emitted block at the designated cut to the maximal p-periodic output interval [l,r). Set m'=floor((r-l)/p), P'=q'[:l], B'=q'[l:l+p], S'=q'[l+m'p:]. Repeating the output block extends this periodic interval by kp while preserving its leftmost phase and trailing partial period, even if the original cut is not aligned with l. The exact family edge is therefore

    (P,B,S,c;k) -> (P',B',S',c';k+delta), delta=m'-4,

for k>=0 and k+delta>=0, with the same ordinary palindrome flag as the base. Normalization is a reparameterization, not a physical deletion.

If a nonempty safe normalized cycle returns exactly, with net drift Delta>=0, choose k0=max(0,-min prefix drift sums). Every clock on every lap is valid, by induction. Realize its starting folded q using high digits min(9,q_j), low digits q_j-min(9,q_j), and actual center. The leading digit is positive. Select its first ordinary successor as the finite witness, which handles the original time-zero palindrome requirement. Every iterate of this successor is safe.

Width conservation: 2p Delta=sum g_t, hence a single-stock exact cycle cannot have negative net drift. Zero growth would force repetition of the deterministic ordinary output from the same folded row, contradicting strict increase of positive ordinary iterates. The independent checker consequently requires positive Delta. Several disjoint constant stocks have independent insertion counts; merging stocks sums their counts. For rank-preserving cycles, each net drift component must be nonnegative. Positive total growth alone does not establish repeatability.

## Observed bounded computations

- Direct structured-seed scout: 2,500 trials, horizon 1,400, RNG seed 19620261231, 3,277,885 ordinary steps, zero matches under restricted first/last-12 hash and insertion matcher.
- Single-stock quotient: 30,000 trials, periods 1–12, width<=300, horizon 600, RNG 19620261232, 8,499,528 transitions; zero cycles, 146 palindrome stops, 29,853 width stops, zero failed loop checks.
- Exterior scouts: 100,000 trials each; random all-nine high port (seed 19620261233, period<=12, horizon500), 20,816,208 transitions; opposite-carry all-nine policy (seed 19620261234, period<=8, horizon600), 23,813,936 transitions. Both no returns, prefix<=120. Exterior-only, not center witnesses.
- P53 mutation: 50,000 trials, 1–4 edits, seed 19620261235, horizon500; 11,355,746 transitions, 1,257 cycle detections, only existing T12/G3 exterior. All twelve deliberate neutral-nine to extreme switches exceed prefix3000 after 5,855–5,904 post-switch clocks.
- Multi-stock scout: source-derived P53/W51 family, 5,000 trials, all nonempty stock masks sampled, normalized width<=1600, horizon1800, RNG 19620261237; 7,699,564 transitions, 345 cycles, one distinct negative T24 macro (+6,-6,+6,-3), no nondepleting cycle or merge, 1,625 width stops.
- Independent Python quotient controls: 20,000 families, five reserves each, RNG 19620261236. 100,000 comparisons against actual integer reversal pass, including actual center and palindrome flag (195 palindromic outputs, 49,885 growing outputs).

P53/W51 literals from exact Git blob 46e7fa07eba49cd88a456e5e7a2d902f28186f17 (MultiwallRecharge); phase-zero raw decomposition verified as P53·9^9·W51·18·rev(W51)·9^9·comp(W51)·0. Existing P53 speed obstruction: 235e61004bb5ac8ec62bb582a7d2d8265b26fea9. Numerical negatives are not all-width obstructions. The all-time positive return remains absent; the known negative-drift return requires a genuine physical reset following contact/recharge.

Serotine registration blocked by AGENT_LIMIT. Local container has no Lean/lake and no direct GitHub DNS. No kernel receipt or proof of existence is claimed. The full locally preserved reproducible archive contains the scouts, original observed logs, checker, SHA256 inventory and detailed paper proof; only this checkpoint and the independent checker are published here.
