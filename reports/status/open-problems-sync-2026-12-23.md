# OpenProblemsSync20261223

> **Open-cell status update (2026-12-23).** Historical open-word lists below are superseded by [UniformBandOpenCellsStatus](../../results/bands/uniform/open-census-cell-status.md): among the 54 capped period-at-most-32 census words, only `(01)^16` remains open for the stated 9-wire/uniform-band question. The closures of the other named cells retain their computed premise (B); this update does not extend them to unrelated nonuniform bands or larger periods. Original results and historical counts are preserved.

**UNDECIDED. Documentation only: no certificate, no theorem, no new computation.** `OPEN_PROBLEMS.md` (status 2026-10-28) no longer
matches `main` (d9a3f45) in the places below. Found by a read-only pass that produced no result; pushed on the requester's explicit
instruction, although AGENTS.md section 2 allows reports only for results. Delete it if the owner does not want it. Each statement was
checked against the cited file on 2026-12-23. `OPEN_PROBLEMS.md` itself is not edited here (shared file).

1. **Certified bases.** Its header lists 2, 4, 8, 9, 11, 13, 16, 17, 20, 26, 32. `results/nondecimal/neutral-cycles/base-six-hughes-cycle.md` adds base 6
   (LEAN-VERIFIED, `Base6Hughes.exists_lychrel6`, 12-edge neutral-band cycle).
2. **E1** (key-free exterior rerun for p <= 24, then 25..32) is covered by `calculation/decimal_frontier/exterior_census/EXTERIOR.md`
   section 4 (engine `bx`, no key truncation, every p <= 32; accepted streams only p11, p12, p22) and by `results/computations/position-automata/skipped-127-bit-necklace-exclusion.md`
   (PAPER PROOF: none of the 560 words skipped by the old 127-bit key can have a reachable periodic lattice exterior).
3. **E2** (capped dense streams). Of the four words it names, (10)^8 and (1000)^6 are complete
   (`calculation/decimal_frontier/clocked-interface-towers/primitive-birth-filter/FINAL.md` section 0 item 3: every closed history on those clocks has period 8,
   respectively 12); 101010100101010100 is a rotation of (001010101)^2 and is EXHAUSTED at depth 57 (`EXTERIOR.md` section 3b);
   only (10)^12 is open. Of the 54 capped words of `EXTERIOR.md` section 4, 51 are decided (`results/computations/exterior-census/reachdisk-rounds-six-through-eight.md` item 4);
   still open: (01)^12, 00001110001100010000111000110001, (01)^16 (`results/bands/neutral/periodic-no-cap-obstruction.md`).
4. **K1 and "What is already known".** Newer than that list: `results/obstructions/finite-centres/period-12-spatial-nine-edge-relaxation.md` (p12 B0/W9: no centre of bounded width,
   any time period), `results/obstructions/finite-centres/period-11-12-left-part-obstruction.md`, `results/periodic/period-eight/scc-lattices-no-centres-all-periods.md`,
   `results/periodic/period-eight/fixed-period-centres-any-depth.md` (no period-80 centre on rec0/rec1, none of period 192 on rec2, any depth) and
   `results/periodic/period-eight/fixed-centre-periods160-to576.md` (longer periods, listed centre lengths only). K1 itself stays open.
5. **T12.** `docs/FOCUS_SWARM.md` (snapshot 2026-10-29) does not cite `results/obstructions/finite-centres/120-step-minimum-centre-and-seam-length.md` (2026-11-04): every witness of
   the T12 return needs |C| >= 13 and |J| >= 10, and the centre and seam conditions are independent (PAPER PROOF there).
