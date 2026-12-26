# Fourth-column Q14 pruning

Status: source-only and uncompiled. The complete FourthColumn endpoint is retained as the first conjunct. The added implication is U10 = 14 => Q14 != 12 and Q14 != 17. No original Twelve tuple is excluded by this claim.

The regular FourthColumn branch already gives Q14 = 0 or 9. Its U14 = 3 branch has Q9 = 2. The retained TwoColumn and ThirdColumn conclusions therefore give Q11 = Q12 = Q13 = 0 on the same row Q.

The actual incoming witness supplies an admissible grandparent A of width V, its exact eight-symbol prefix and W = V + 1, L = W + 1. Symmetry excludes every V from 8 through 14, so L >= 17. No support bound outside an admissible row's width is assumed.

The accepted Twenty source's exact private actual_growing_data proof is copied. It supplies the actual grown B = nextColumns Q L, its admissibility at W = L + 1, and the same actual D = nextColumns (nextColumns B W) W with D14 <= 9. The original h0/h1/h2/hpal supply this future history; there is no independent choice of B, C, D or their carries.

Q11 = Q12 = Q13 = 0 gives low Q carries 12/13/14 equal to zero. The reflected recurrence gives carries Q(L-12) = Q(L-13) = 0, so the delayed emissions give B12 = B13 = 0. Either Q14 = 12 or Q14 = 17 forces Q(L-14) = 1, hence B14 = 3 or 8.

On the same B/C rows, B12 = B13 = 0 gives low B carries 13/14 equal to zero; C13 <= 1 then gives low C carry14 = 0. With actual reflected bits b,c <= 1 at W-15, C14 = B14%10 + (B14+b)%10 and D14 = C14%10 + (C14+c)%10. B14 = 3 gives C14 = 6 or 7; B14 = 8 gives C14 = 16 or 17. Both force D14 >= 12, contradicting D14 <= 9.

No finite model, enumeration, Lean process, checker, native controller or original endpoint was executed. The scalar cases are formal proof text only. Full closure, source reuse and public-type metadata will be added in a descendant without silently changing this milestone.
