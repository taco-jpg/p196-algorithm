# Adjacent phase73 coefficients after third17 or third18

The current Terminal73IncomingColumns source preserves all thirteen original declarations from043d and adds two actual implications, both at the SAME caps/rows/base and width >= 5:
- Q73[2] = 18 implies Q73[3] <= 9.
- Q73[2] = 17 implies Q73[3] >= 8.

## Existing coverage

The retained Terminal73ThreeCellFinite source1265 defines surviving73 with [11,12,17] and [11,12,18] at zero-based positions6 and7. The retained792bd actual source covers this list for width >= 3. Neither third is excluded by that theorem. The later IncomingPair restriction removes second17, leaving these second12 alternatives.

## Exact local argument

Write B = rows[b+72], C = rows[b+73], k = highCarryAt B (scalarCarry(b+72))4. The existing fourth-column theorem uses the SAME actual rows:
- If C[2]=18, it gives B[3]=9 and k=1.
- If C[2]=17, it gives either B[3]=9 and k=0, or B[3]=18 with actual0<=k<=1.

The normalized high digit at B index3 is (B[3]+k)%10. It is0 in the first18 case,9 in the first17 case, and8 or9 in the other17 case.

Because phase72 has clock1 and advances one cell, its exact inner-cell equation is
C[3] = lowDigitAt B leftLow72 4 + highDigitAt B scalarCarry72 3.
A normalized low digit is a natural number below10. Substitution proves both inequalities. Width5 supplies index4; the source length and binary high-carry bound come from the same actual edge_ports.

No graph result, independent suffix choice, new finite enumeration or physical query is a premise. The interrupted synchronized product remains invoked/outcome unavailable and is not replayed.

## Custody and verification

The current four-insertion whole inverse restores original043d. The intermediate18-only sourcecca1, API6f2eb,501-check comparison and two-insertion inverse are retained. The current complete API has15 own declarations,66 unchanged called records,five whole-source identities and eight print selectors. All516 current static checks pass. These are source/identity checks, not a Lean/native verification claim.
