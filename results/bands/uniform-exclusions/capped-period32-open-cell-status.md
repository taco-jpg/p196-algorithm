# UniformBandOpenCellsStatus

**Discrepancy report (AGENTS.md section 4), 2026-12-23: cross-reference only, no new computation, no certificate.** The Open list of `ReachDiskRounds6to8` (2026-11-01: (24, 01), (32, 0000111000110001), (32, 01)) is out of date. Each status below is cited from the note named and was not re-run here. Net, per `Clock01T24NoExterior`: of the 54 capped census words only `(01)^16` stays open.

| cell (T, clock) | status | source | label |
|---|---|---|---|
| (24, 01) | no 9-wire stream and no uniform band, every phase and height; frontier empty after height 3350 (500,036,674 orbits at w = 10; 795,389,414 at w = 9) | `Clock01T24NoExterior` | COMPUTED under premise (B) |
| (32, 0000111000110001) | UNREACHABLE for the uniform bands and every 9-wire stream; frontier empty after height 294 (13,065,715 orbits at w = 8) | `UniformBandLeftEndsT32` | COMPUTED under premise (B) |
| (32, 01), uniform bands | {0}, {18} excluded for every clock; {6,12} on (01)^r excluded for every r; the 6-cycle band needs 9 dividing G, and G = 12, 16 here | `UniformBandLeftEndsT32` | PAPER PROOF |
| (32, 01), 9-wire streams | forward BFS stopped at height 260; w = 11 windows prune almost nothing (99.5 % and 94.2 % kept in phases 0 and 1) | `Clock01T24NoExterior`, `calculation/bands/uniform-reachability/clock01-period32-level-windows/README.md` | UNDECIDED |

**Still stale:** the Not-claimed line of `UniformBandLeftEndsT32` lists the 9-wire streams of (24, 01) as open; `reports/overview/status/decimal-lychrel-status-2026-11-10.md` item 5 says the same while its item 4 says (01)^12 has no exterior and no uniform band at T = 24; `results/bands/uniform/neutral-band-no-cap-all-periods.md` and `reports/bands/uniform/neutral-band-no-cap-all-periods.md` list `(01)^12` and `00001110001100010000111000110001` as open capped words. Related, not interpreted here: `IchTowersT24T32T40T56` (COMPUTED: every infinite closed history of period 24, 32 or 40 on clock 01 is 8-periodic).

**Not claimed:** T > 32, nonuniform bands, the band analogue of premise (B) beyond Theorem B' of `UniformBandLeftEndsT32`, any certificate, any base-10 Lychrel number, anything about 196.
