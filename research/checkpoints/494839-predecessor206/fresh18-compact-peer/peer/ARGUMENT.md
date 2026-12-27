# Compact width4 argument

The new finite lemmas use the existing definition step s q c = (partialRaw s q c.val).drop (advance s). All omitted inlets remain universally quantified Fin2 values. The following algebra is a symbolic reading of the retained Spec definitions; no evaluator or finite predicate was called.

For phases53–57, the relevant low ports are respectively0,1,0,0,0. The even-clock exterior high digits at54 和56 are1 和4. The unconditional head domain at58 is[16]. These values refer to the fixed exterior leftRows/cut definitions, not an identification of unknown rows or scalar carries across80-step laps.

When10≤x≤18, x+c53 is between10 和19, so its carry into the preceding coefficient is exactly1. On source[12,10,7,x], the first three low digits are[2,1,8] 和 the corresponding high digits are[3,0,8]. Their sums give[5,1,16], independently of x 和 c53. The fourth output is not fixed or used.

At54, low port1 和 the shifted high-digit rule send[5,1,16] to[7,6,8], independently of c54. At55 the raw output is[14,12,16+c55.val]. At56 the shifted raw output has final pair[8,10+c55.val]; dropping the consumed head yields that pair for either c56. At57, the first low digit is8 和 the first high digit is9 for either c57, so the output head is17. This contradicts the actual head domain[16] at58.

## Actual row binding

| Source phase | Input depth | Output depth | Actual use |
|---|---:|---:|---|
| 53 | 4 | 4 | Crop the SAME phase54 output to depth3 |
| 54 | 3 | 3 | Obtain the exact phase55 triple |
| 55 | 3 | 3 | Retain c55 in the next triple |
| 56 | 3 | 2 | Consume the moving head |
| 57 | 2 | 2 | Contradict the actual phase58 head guard |

Each caps_step application supplies a fresh witness equal to the SAME source row's omitted-suffix norm at scalarCarry(b+s). No equality among c53,c54,c55,c56,c57 is assumed. In particular, cropping the phase54 row changes the physical suffix boundary, 和 the next call supplies its own carry at that new boundary.

All depths are positive 和 at most4, so4≤width suffices including width4 itself. List.take_take handles the depth4-to3 crop. The source phases53–57 lie inside the supplier's53–78 interval; phase58 lies inside the actual head-guard interval54–79. With b∈{0,80,160}, the final index is at most218, so no wrap edge is involved.

The main endpoint has only capsB, the allowed base, width4, x:Fin19 with10≤x.val, 和 the actual phase53 take4 equality. The Nat wrapper supplies the same bounded coefficient using10≤x≤18. No fifth coefficient, phase27/36 profile, selected code, cached classification, or single chosen trajectory is an assumption.
