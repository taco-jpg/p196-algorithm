# Two conditional Q17 = 8 exclusions

Status: uncompiled Lean source. The entire a667 conclusion, original 17 binders, 14 proof premises and five implication premises are retained. No additional public width, carry, witness or realizability premise is introduced.

## SAME growing predecessor bound

For one admissible predecessor P growing at width W into U, assume i + 2 < W and U i < U (i + 1). The proof derives U (i + 2) <= U (i + 1) + 10 from the exact low and reflected carry recurrences and two consecutive growing emissions. A local digit comparison has one wrap exception: P (i + 1) = 9, low P (i + 1) = 1, reflected next P carry = 0. The proof explicitly treats that exception. If P i = 9 the desired bound still holds; if P i >= 10, the previous output lower bound contradicts the strict rise. The first digit of the following output is at most 9.

The public proof obtains one canonical A/P/U history from the accepted incoming continuation. All new predecessor equations use that P and the same U. The prior target supplies L >= 23; L = W + 1 gives W >= 22 internally. The bound is applied at i = 18.

## U18 = 2 and Q19 = 12

The prior five-row support selects exactly U19/T19/R19 = 3/7/15 and all three reflected carries at L - 20 equal 1. The strict-rise bound gives U20 <= 13. The actual low carries at 20 are U/T/R = 0/0/1. The three high recurrences and nongrowing emissions force U20 = T20 = R20 = 9 and Q20 = 0.

The separate future obstruction uses only Q19 = 12 and Q20 = 0, the same Q growth and B/C nongrowth, and D20 <= 9. It first proves low Q20 = 1 and reflected Q20 = 0, hence B20 = 3. Every low/reflected B/C carry is bounded by one. Thus 6 <= C20 <= 8, and both C digits are below ten, giving D20 >= 12, a contradiction. No Q18 or independent earlier prefix is assumed.

## U18 = 3 and Q19 = 8

The prior nine-row support selects U19/T19 = 5/11 and all three reflected carries at L - 20 equal 1. The strict-rise bound gives U20 <= 15. The actual low U/T carries at 20 are 0/1. The high recurrences give U20 >= 9 and 9 <= T20 <= 11. If T20 = 9, R20 = 0. If T20 is 10 or 11, R20 <= 4. Both contradict the actual reflected R20 carry equal to one.

## Scope

The theorem adds conditional Q19 != 12 under U18 = 2 and conditional Q19 != 8 under U18 = 3. The old five/nine support remains unchanged as a conjunct. Together these leave four/eight necessary rows. No realizability assertion or unconditional exclusion of either Q19 value is made.

Seven private supplier declarations are exact copies; ten new small helpers carry the new work. The old grandparent proof and generic tail induction are not copied or rederived. All supplier native statuses remain explicit.
