# Alternating-carry T18 maximum-density head gate

**Exact computational result, scoped to the listed clocks. Not a decimal Lychrel proof.**

For a retained Opp9 stock whose carry signs flip every clock, let the two outer decimal cap integers be A,Z. Trimming or absorbing seam digits 0/9 does not change their sum modulo 9. The two alternating carry orientations consequently update S=A+Z by 2S+1 and 2S−1, respectively, modulo 9. The two-clock map is 4S±1; every orbit has exact period 9 modulo 9. A returning finite cap thus needs a temporal period divisible by 18. The original true-head growth-density potential bounds growth count by half the clocks; at 18 clocks, nine growths force the strictly alternating clock, and the separate alternating-overflow constraints make it unsuitable at period 18. This checkpoint targets the next, eight-growth class only.

The exact 18-clock closed true-head automaton gives 66 even-rotation representatives of eight-growth words. For each repeating clock, `temporal-head-gate.js` constructs the complete temporal-column relation starting at the actual head:

* For a fixed source carry port, enumerate q in 0..18 (strict positive at the head) and the next reflected carry satisfying the original division equation.
* Calculate the exact F/G emitted raw coefficient and the next ordinary cut port, including the G pending digit.
* Consecutive temporal choices are linked only when the emitted raw coefficient equals the next time's source coefficient.
* Trim finite directed paths which cannot support a bi-infinite temporal path, then use label-preserving bisimulation quotienting. An empty graph at a spatial depth excludes every farther ordinary cut on that clock, independently of temporal multiplier or center.

55 words are empty at the second ordinary column, another 2 at the third. Of the 9 even-rotation survivors (5 full-rotation classes), three full-rotation classes, containing 6 words, die at the fourth or fifth column. In total, 63 of the 66 even-rotation words have exact arbitrary-spatial-width exclusions under their repeated clocks (not merely at temporal period 18).

The three unresolved even rotations form two full-rotation classes, representatives `001001010101010101` and `001010101001010101`. Separate resource-limited bidirectional head/seam products did not find a meet. Exact products exclude finite cap widths through 13 and 17 respectively, by padding shorter matching caps with uniform seam columns. Larger products reached their resource bounds and remain UNKNOWN. Those ancillary products are not part of this standalone replay.

The classification is complete only for the indicated 18-clock maximal nonalternating density class, with the stated unresolved exceptions. Smaller growth counts, longer variable calendars, unbounded changing cap geometry and nonperiodic carry traces are not excluded.

Replay `node temporal-head-gate.js`. Exact source blob `de2c6e473a8c7d9d750caefdf351643295f14ebc`, independently replayed by the project coordinator on 2027-01-01.
