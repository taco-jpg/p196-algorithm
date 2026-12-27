# High17 double-zero: SAME older two-column join

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED.

## Statement

For the original growing M -> K map followed by four nongrowing maps K -> J -> C -> B -> F, use the SAME two adjacent positions i and i+1. At i, the K/J/C/B low carries are 0/1/0/1 and reflected carries are 1/0/1/1. Assume M(i-1)=6 or15, F(i)=0 and F(i+1)=9 or18. The complete full30 endpoint proves F(i+1)=9, B(i)=9,B(i+1)=14 and exactly the two correlated branches recorded in the source.

| Branch | M(i) | K/J/C at i | M(i+1) | K/J/C at i+1 |
|---|---|---|---|---|
| First | 7 or16 | 13/6/14 | 1 or10 | 8/18/16 |
| Second | 8 or17 | 14/9/9 | 5 or14 | 13/8/17 |

All low and reflected ports at i+1 and the required reflected ports at i+2 are retained in the return type. Both original M phases remain.

## Argument

F(i)=0 first forces B(i)=9 and its next low/back bits to1. Working backward through the same nongrowing equations gives C(i)=9 or14, J(i)=4/6/9 and K(i)=9/12/13/14. The fourth K possibility is essential here; the preceding column's three-case classification cannot be copied.

The growing M equation correlates those K values with M(i) in {3,12}, {6,15}, {7,16}, {8,17} respectively. The next-column nongrowing equations exclude F(i+1)=18 and force B(i+1)=14 and its following reflected bit0. If K(i)=9, the next equations demand a K(i+1) value above the maximum allowed by the corresponding growing M equation. If K(i)=12, they demand K(i+1)=3, below its allowed minimum. Thus only K(i)=13 or14 remains. Solving their same equations gives the complete two branches.

The Lean argument is symbolic in arbitrary i and N, with explicit admissibility, widths, five clocks and five maps. It does not invoke a finite lookup table. A separately saved local relaxation contains32 records, split16/16 between the two branches; these data guided the statement and do not assert a finite word or actual196 realization.

## Correction and verification

The first draft used simp-only addition associativity for the five next-column bound facts. Independent387 requested explicit full types. Current86a84 writes every carry/back atom at i+2 literally; the public full30 statement and audit365d541 are unchanged. Original e757 and exact inputs are preserved. No native failure was observed.

Author review31+7 checks the complete interface, literal helpers, same-position maps, four intermediate cases and saved local data against the final branch contract. Independent delta review is in progress. Native Lean compilation remains pending.
