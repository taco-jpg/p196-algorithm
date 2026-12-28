# Task44 nongrowing terminal: high-second exclusion

Status: SOURCE_ONLY_UNCOMPILED. R134 authored this new source. Independent source review remains pending.

## Exact result

The standalone theorem rules out an actual canonical orbit196 row with width at least 5, prefix [10,13,6+9*b,5+2*e+9*c], 和 binary b,e,c. Its three predecessors are the SAME actual canonical witnesses returned at their exact nested clocks; each step is forced nongrowing, hence preserves the width.

| Retained row | Prefix | Low carries | Reflected carries |
|---|---|---|---|
| P | [5,6,13+4*b,2+10*b+e+4*c] | [0,0,0,1,b] | [0,0,1,b,c] |
| Q | [2,13,6+2*b,1+5*b+2*c] | [0,0,1,0,0] | [0,1,0,0,e] |
| R | [1,6,13+b,2*b+c] | [0,0,0,1,0] | [0,0,1,0,b] |

The first, second, 和 third growing alternatives are eliminated by the retained [10,13], [5,6,high-third], 和 [2,13] scalar obstructions. The final fourth entry is at most 3. For b=0 the retained [1,6,13] lower bound is 7; for b=1 the retained [1,6,14] lower bound is 8. Both alternatives contradict the SAME final actual row. Actual positivity is supplied separately at each predecessor clock from its canonical width bound.

## Complete parent attachment

The second endpoint copies the entire Task44 4,396-character / 4,586-byte raw type 和 inserts only the guard a=0 at the end of the retained NG terminal. The insertion is eight Unicode characters / ten UTF-8 bytes. TYPE_EXTENSION.json contains both complete types plus the exact reversible frame.

The proof keeps the original parameter e selected at the first NG row, the four original predecessor clocks, every canonical/admissible witness, nextWidth equation, complete column join, prefix, low/high carry vector, strict-clock inequality, 和 W=8 implies c=1 boundary. Its initial growing branch stays literal. Under a=1, the SAME s at the fourth retained clock has second entry 13; the standalone family cut applies at width W-1. The source adds no caller assumptions.

## Custody 和 proof scope

Twenty-one complete private declarations are copied literally from current Task41, Task14, 和 repaired Task30 sources. Three previously public lower bounds receive only a private visibility prefix; their complete types/proof bodies stay literal. DONOR_PROVENANCE.json preserves every complete donor declaration 和 exact origins. The selected Task14 one_six_second_scalar has the same positional mathematical interface required by the copied Task30 bound. No old arithmetic/proof suite was replayed.

Only the six new carry-cell lemmas are covered by NEW_CELL_EVIDENCE.json. Eight previously saved new fourth-column cases are retained without rerun; the remaining eighteen new cases were checked once. The portable diagnostic is provided for inspection, but the author reproduction only authenticates its saved output 和 never executes it.

The direct Task44 parent's exact whole-module genuine is now bound at report 62c7ac422073539b52d208161596a98a7426e935. Its native acceptance remains pending. The initially unavailable report qualification is superseded by PARENT_GENUINE_COMPLETION.json; no source or proof bytes changed. Foundation 和 Prefix remain the existing imported authorities. The resulting module still requires independent source review 和 actual Lean compilation.
