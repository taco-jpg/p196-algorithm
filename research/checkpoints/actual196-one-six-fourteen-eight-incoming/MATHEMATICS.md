# Actual [1,6,14,8]: complete immediate predecessor

Status: **SOURCE_ONLY_UNCOMPILED**. The author checks are separate from genuine source/API review, Lean compilation and imported-audit acceptance.

## Exact statement

The public endpoint `actual196_one_six_fourteen_eight_incoming` assumes a canonical actual orbit196 row d at clock k, width W>=5, with column sums [1,6,14,8]. It returns W>=6, positive k, k-1<k, and one SAME canonical predecessor p at clock k-1, width W-1.

For one retained bit a<=1, that predecessor has exterior [10,5+9*a,18,9], low carries [0,1,a,1,1], and reflected carries [1,a,1,0,0]. Its admissibility, overflow1, exact next width W and complete join to d are all explicit. Both a=0 and a=1 remain. The theorem does not assert either occurs in orbit196.

## Boundary and incoming width

At W=5, admissibility reflects column1 to column3, contradicting6=8. The source proves only the width boundary needed to preserve a predecessor of width>=5. The actual predecessor is selected from the real orbit, with its canonical representation and full output join. Its outer output1 excludes the nongrowing case using the accepted Prefix obstruction. Thus its width is exactly W-1.

## Retained third-column wrap

The growing head gives source outer10 and low carry1. The copied second-cell lemma gives source second5+9*a and the next low carry a. The new third scalar retains its complete quotient and emission:
`b=(x+c)/10` and `14=(x+a)%10+(5+9*a+b)%10`.

It gives either x9,a=b=c=0 or x18,b1. The first alternative is valid at the third cell. It is excluded only after the SAME fourth output8 is used: the reflected contribution from x9,c0 is9, while the other remainder is nonnegative.

For x18,b1 the next low carry is1. The exact fourth equations are
`c=(x+t)/10` and `8=(x+1)%10+(18+c)%10`.
They force c0,x9,t0, retaining both reflected bits in the proof. The next low carry is1. All selected values are returned as ports on the SAME array.

## Reuse and verification limits

Nine utility declarations are literal copies of Task29 source34b1; one second-cell scalar is literal Task27 sourceae82. Root Task29 genuine59 and R134 Task27 genuine161 are retained as separate source/API authorities. Neither is a native acceptance of this module. Foundation and Prefix are the only direct imports; no uncompiled research module is a new import.

The author checker reproduces only the two new bounded scalar implications, including all five third-cell states and the third-nine rejection at fourth8. It does not expand an inverse graph, execute orbit196 or infer physical realization from local arithmetic.

## Remaining obligations

Independent source/API review and Lean compilation remain pending. The two surviving second-carry choices are not eliminated. A future full-parent composition must use the retained actual clock, width, canonical data and output map. The possible later [5,7,9,4] route remains unformalized here. No closed induction or P196 resolution is claimed.

After this packet, the assigned work is an exact topological inventory for a later native cohort, including every unaccepted transitive import and all genuine gaps. It does not modify the current frozen two-target runtime.

The author normalized the API document's schema label to the repository's existing full-source schema before sealing. The exact reversible one-field frame is retained in AUTHOR_INPUTS and SOURCE_STATUS; source, audit, full types and callers did not change.
