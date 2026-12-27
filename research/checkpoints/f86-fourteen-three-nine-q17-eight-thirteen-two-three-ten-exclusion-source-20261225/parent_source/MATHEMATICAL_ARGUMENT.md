# SAME-history Q20 = 9 exclusion

Status: uncompiled Lean source. The entire immediate parent conclusion and the original 17 binders, 14 proof premises, and five conclusion implications are retained.

The conditional trigger is U10 = 14, U14 = 3, U15 = 9, Q17 = 8, U18 = 3, Q19 = 13. The retained parent supplies L >= 23, Q18 = 10, the selected nineteenth row, and U20 = 10 or 11. It supplies no additional public assumption.

## SAME future rows

Use B = nextColumns Q L and C = nextColumns B (L + 1), with the actual canonical admissibility, two nongrowth hypotheses, and the original palindrome-derived D bound. Assume Q20 = 9.

The accepted Compatible API applied to B20 and B21 excludes B20 = 3. The exact growing emission therefore gives B20 = 4 and both relevant reflected Q cuts equal to 1. Q18 = 10 and Q19 = 13 give B19 = 5. The C19 emission uses the reflected B cut at (L + 1) - 20, giving C19 = 10 + carry B 19 and carry C 20 = 1.

Now C20 = 8 + carry B ((L + 1) - 21). The actual D20 <= 9 bound forces that reflected B cut to 1. The growing emission gives B21 = (Q21 + 1) % 10 <= 9; its reflected recurrence forces B21 = 9. The actual Q21 <= 18 bound and its reflected cut1 then force Q21 = 18.

## SAME U/T/R/Q upper bound

The selected nineteenth row gives actual low cuts U/T/R at20 equal to0/1/0. Together with U20 = 10 or11 and Q20 = 9, the local scalar equations force U20/T20/R20 = 10/1/4, reflected cuts at21 all1, and low cuts at21 equal to1/0/0.

The exact retained three-high scalar gives U21 >= 17 because Q21 is not9. Actual admissibility also gives U21 <= 18. Writing x = U21, v = T21, w = R21, q = Q21, and a,b,c for the next reflected bits, the equations give

v + 19 = 2*x + a,
w + 20 = 2*v + b,
q + 20 = 2*w + c.

Thus 15 <= v <= 18, 10 <= w <= 17, and q <= 15. This contradicts the SAME future equality Q21 = 18.

## Reuse and limits

Nine private declarations are copied exactly; five new private declarations perform the bounded scalar, future, and actual-row joins. Two actual-row wrappers are explicitly adapted from their retained source-only predecessors, with complete forward and inverse substitutions. No incoming A/P frame is copied or reconstructed. The accepted Compatible classifier is used through its existing API. This packet performs no Lean, native, model, project-helper, original-endpoint, or ref action. Retained alternative states are necessary conditions only; no realizability assertion is made.
