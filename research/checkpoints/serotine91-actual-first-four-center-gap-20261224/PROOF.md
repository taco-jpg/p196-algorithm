# Actual SAME-witness center gap

Status: complete source; independent review and native verification pending.
P196 remains unresolved. The original actual caller and entire parent conclusion
are retained. Under its existing Q5=16, U10=5 and Q11=9 guards, the exact selected
x/r and supplied canonical A/E/U rows are reused.

The parent gives x>=13, x<(E-1)/2, E=A+1 and L=E+1. Thus x<A/2 with no new
premise. Apply the generic center-gap endpoint at i=12+r, using the retained
ordinary next-Q profile. Its conclusion becomes x+1<A/2. Consequently A/2>=15,
A>=30 and L=A+2>=32. The endpoint adds this strict gap and width32 conclusion
while retaining every previous witness field, including all carry profiles.

The two canonical conversion helpers are copied exactly. Three small arithmetic
helpers handle index normalization and the width implication. No ancestor,
exit position or phase is reselected. No scalar, induction or center proof is
duplicated. The full imported audit expands every parent predicate.
