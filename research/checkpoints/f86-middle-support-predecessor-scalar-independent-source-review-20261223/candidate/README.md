# Middle predecessor scalar proof repair

The complete source differs from25399 only in private declaration36. The scalar proof explicitly derives low=1 and a+back=9, excludes back>0 using Nat.div_eq_of_lt, then obtains a=9, delta=0 and y>=9. Its exact original header is unchanged.

The first isolated arithmetic attempt failed and is retained. The corrected source compiled, replayed, and passed its literal audit; an output-line-wrapping selector was corrected against the saved logs without repeating any Lean stage. Full consumer remains uncompiled until a separate complete check. P196 remains UNDECIDED.
