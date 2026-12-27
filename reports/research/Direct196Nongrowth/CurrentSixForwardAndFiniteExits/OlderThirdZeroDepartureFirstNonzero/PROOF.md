# Finite zero exit after the guarded F7/F8 pair

Status: SOURCE_ONLY_UNCOMPILED.

## Complete generic contracts

The first endpoint takes the actual nongrowing B to F relation, admissibility of both rows at one common width P, P at least16, B7=9, F6=7 and F7=F8=0. It returns a new first nonzero index j between9 and P-7. Every F coefficient from7 through j-1 remains zero, every corresponding B coefficient is9, and both actual B carry sequences equal1 through j. At the exit B_j is at least10 and the actual reflected inner carry remains in the exact balance. If P is odd, j is no later than the middle column.

The second endpoint takes an admissible M row with width N at least13, M5=6+9g, M6=M7=0, and M8=9 or18. It derives N at least17 and retains only M8=18 at width17. No g-bit premise is added.

## Reuse and proof structure

Five complete private helpers are copied literally from the reviewed common full30/full48 source eccf2927a7034dac4808edf813b66214567a65b8. Foundation's next_zero_no_overflow, simultaneous_zero_interval and simultaneous_zero_carries provide the zero-interval and carry transport. The new proof does not reproduce their scalar argument.

F symmetry reflects the known nonzero F6=7 to P-7. A finite Nat induction finds the first nonzero between7 and that reflected position. The two known zeros exclude indices7 and8. B7=9 selects Foundation's whole-nine interval. Its last position supplies both carries at the exit. The actual column balance then gives B_j>=10 and the exact stated exit equation. Odd-center parity excludes a nine interval crossing an odd middle column.

For the reflected-room endpoint, widths13,14,15,16 identify one of the specified M6/M7/M8 entries with an incompatible specified earlier entry. At width17, M8 is the odd center and must be even.

## Intended existing caller

The reviewed full48 zero-zero endpoint provides B7=9 and F6=7, F8=0. The separate reviewed full4 successor additionally supplies F7=0. The retained actual nongrowing parent already has13<=N; the new reflected-room result makes P=N+1>=18 in this guarded branch. No actual wrapper, new actual caller premise, or changed selected-Q witness is part of this packet.

Both M8 alternatives remain in the source. All M7-nonzero branches remain unresolved. The new j is a finite F-zero exit, not the existing selected-Q certificate. No unconditional recurrence or all-width contradiction is claimed.

## Reproducible DATA

The author checker verifies both full literal audit types, exact helper copies, Foundation API names and source assembly. It evaluates the18 exact local nonzero exit balance states and the20 narrow reflected frames. It constructs20 complete admissible B/F words and realizes each B as the folded columns of explicit decimal digits; one independent ordinary numeric reverse-add step agrees with the stored F row. The examples include even-width intervals crossing the center and odd-width exits at the center.

These are arbitrary integer models, not196 orbit occurrences and not complete older M/K/J/C histories. They demonstrate the scope of the B/F-only interface. The complete author output is 262 checks plus 17 findings. Two whole reports are byte-identical. There was one author-checker reconstruction failure caused solely by an omitted separator newline; the authoritative source and audit were unchanged, and the original checker/input pins and exact correction are retained.

No Lean compilation, official replay, native audit, provider-original acquisition, host operation, or ref mutation was performed.
