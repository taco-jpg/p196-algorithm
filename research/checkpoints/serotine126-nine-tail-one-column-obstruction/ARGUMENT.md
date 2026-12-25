# One-column obstruction for the saved nine-tail signature

## Result and status

The exact ten-column local certificate at 9bd9e7034d6355fec9e95d3cd1da5981c88826df remains unchanged. Its stated local RowLaws, EdgeLaws, and GrowingPortLaws are not being withdrawn. A new, separate symbolic theorem shows that its boundary signature cannot extend to column 10 of an actual admissible history. This is a source-only result: no Lean compile, same-object replay, imported audit execution, or independent review has yet been performed for this module.

This does not exclude every history with initial coefficient Q 9 = 16. The theorem excludes the exact shared-cut signature printed below, not the initial coefficient alone. No actual196 selector or full-word counterexample is asserted.

## Exact signature

Write R k and W k for the SAME forward rows and their actual widths, starting with Q. The clock is 010100100. At index 9 the proof uses only R 1 9 = 12, R 3 9 = 5, and R 6 9 = 0.

The local carries at index 10, for rows 0 through 8, are:
[1, 1, 0, 0, 1, 1, 0, 1, 0].

The reflected-side cuts carry (R k) (W k - 10) are:
[0, 0, 0, 0, 0, 1, 0, 0, 1].

These arrays and all three neighboring coefficients were compared directly with the original saved table. Row 7 has low cut 1. An initial author draft transcribed that entry as 0; the exact correction and the unexecuted draft provenance are retained separately. The final argument uses the correct value 1 throughout.

## The next column gives a contradiction

Let x_k = R k 10 and e_k = carry (R k) (W k - 11). These are actual cuts of the same rows, with e_k at most 1.

The growing row 1 emits x_2 = (x_1 + 1) % 10 + 2, hence x_2 is at least 2. The row-2 upper cut is zero, so x_2 + e_2 is less than 10. Its nongrowing emission therefore gives x_3 = 2*x_2 + e_2, hence x_3 is at least 4.

The row-3 upper cut is also zero, so x_3 is less than 10. Growth at row 3 gives x_4 = x_3 + 5, hence x_4 is at least 9. The row-4 upper cut is zero, so x_4 + e_4 is less than 10. It follows that x_4 = 9 and e_4 = 0.

The next nongrowing emission gives x_5 = 9. The SAME row-5 upper cut is one, so (9 + e_5) / 10 = 1. Its genuine carry bound gives e_5 = 1. The row-5 emission now gives x_6 = 0.

The growing row 6 uses the existing neighbor R 6 9 = 0 and its upper cut zero; therefore x_7 = 0. Row 7 has low cut one, not zero. Its nongrowing emission gives x_8 = 1 + e_7, so x_8 is at most 2. Thus x_8 + e_8 is at most 3. This contradicts the row-8 upper cut one, which requires (x_8 + e_8) / 10 = 1.

The contradiction uses neither a census nor a guessed realization. The scalar proof has 13 Nat coordinates and 15 explicit premises. The actual-row theorem supplies every premise from the same iterPairs history.

## Width and reflection

The physical interface explicitly assumes 11 <= L so column 10 is in range. Original Foundation width monotonicity, proved through the existing copied helper, makes the column fit every later row. The row core receives opaque R/W functions, admissibility, width, and symbolic successor equalities. It never unfolds a numeral iterPairs history while proving arithmetic.

The source-reviewed canonical central-high producer already gives 19 <= W 0 under the original eight canonical callers. Therefore that existing producer can provide this range requirement in a future canonical composition. No extra width assumption is being proposed for the original actual196 contract. That composition remains root-owned and is not authored here.

At a first high column i, the real low carry is zero at i and one at i+1. Reflection gives the high cut at i equal to one, but does not by itself determine the inlet at the reflected high coefficient. The saved Q 9 = 16 patch satisfies those outer first-high cuts. Its failure occurs when its entire nine-row boundary signature is extended by one more actual coefficient. The fixed patch is therefore impossible at every width where this next column exists, not merely in the width-19 center-meeting example.

## Exact classification obligation that remains

If the neighboring coefficients, clock, and low-cut array above are retained, a genuine continuation must change at least one of the seven upper-cut equalities actually used:
h_1 = 0, h_2 = 0, h_3 = 0, h_4 = 0, h_5 = 1, h_6 = 0, h_8 = 1,
where h_k = carry (R k) (W k - 10).

Since each is an actual bit, the corresponding escape disjunction is:
h_1 = 1 or h_2 = 1 or h_3 = 1 or h_4 = 1 or h_5 = 0 or h_6 = 1 or h_8 = 0.

This conditional disjunction is an explanatory consequence of the new obstruction, not a separate formalized public endpoint. A general Q 9 = 16 classification must establish which neighboring-coefficient, low-cut, and upper-cut alternatives its actual suppliers allow. The earlier failed local-nine induction is not reinstated.

## Provenance

New source/audit pair: 729f2714bb736e861bcef5ace615f6fee353e7af.
Original local certificate pair: 9bd9e7034d6355fec9e95d3cd1da5981c88826df.
The three copied private helpers are byte-identical to the reviewed ForwardNinth source 8d8c83cd447bf37bd114cf89974f2944d4365fec.
The new module imports only P196.Foundations.LychrelDigitSums. The exact Foundation source and all used signatures are bound in API_BINDINGS.json.
