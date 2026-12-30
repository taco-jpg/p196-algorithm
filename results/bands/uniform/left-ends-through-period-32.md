# UniformBandLeftEndsT32

> **Open-cell status update (2026-12-23).** Historical open-word lists below are superseded by [UniformBandOpenCellsStatus](open-census-cell-status.md): among the 54 capped period-at-most-32 census words, only `(01)^16` remains open for the stated 9-wire/uniform-band question. The closures of the other named cells retain their computed premise (B); this update does not extend them to unrelated nonuniform bands or larger periods. Original results and historical counts are preserved.

**Claim (COMPUTED under premise (B) of ReachDiskRounds6to8, plus PAPER PROOF for two cells; 2026-11-02).** No decimal periodic left
end whose combined period T = lcm(left-end period, band period) is <= 32 (every binary overflow clock, every height) carries a uniform absorbing band.
- All cells except three: `ReachDiskRounds6to8` and `UniformBandLeftEndsT24`.
- (32, 0000111000110001): UNREACHABLE (COMPLETE) for the four uniform bands with period dividing 32 and for every 9-wire stream.
  Forward BFS pruned by co-reachability windows (w = 8: frontier empty after height 294, 13,065,715 orbits; w = 9 cross-check: same
  height, 6,331,756 orbits). Soundness: every interface on a bottom-to-target path has all its windows in BB_w (proof in
  `calculation/decimal_frontier/uniform_bands/backward-cones-and-wrapped-windows/final-clock-cell-window-filter/final-clock-cell-closure.md`); wrapped windows checked on all 1.37e10 generated
  successors, 0 violations. Controls with the same code: (24, 0001) N12 twice at height 53, base 13 (55/75), base 4, (12, 0001).
- (24, 01) and (32, 01): {0} and {18} are excluded for every clock (results/obstructions/absorbing-lattices/all-base-extreme-uniform-isolation.md, Lean); {6,12} on (01)^r is
  excluded for every r (#481 PRO-R02-d, PAPER PROOF); the 6-cycle band needs 9 | G, G = number of overflows per period (mass gate, #481 PRO-R02-d), and G = 12, 16 here.
**Scope correction (2026-11-04, `round11/premiseB/PROOF.md` Theorem B').** A band exclusion at T covers exactly the templates
with lcm(left-end period, band period) = T, not every left end of period T. Band fit heights reported by `reach` (13/18, 55/75)
are left-end height + 1; exclusions over all heights are unaffected. Premise (B) is now a PAPER PROOF for 9-wire streams (Theorem B).
**Not claimed:** 9-wire streams for (24, 01), (32, 01) (still open); T > 32; nonuniform bands; the band analogue of premise (B) beyond Theorem B'.
