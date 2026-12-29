# Complete nongrowing continuation of the low family

Status: complete Lean source, uncompiled; both direct suppliers retain their separate native gates.

For an actual canonical row at clock k and width W>=8 with columns [9,15,1+9a,8+9b], a,b<=1, preserve the complete existing selected frontier. In its nongrowing alternative, the retained second predecessor q at clock (k-1)-1 and width L=W has columns [2,8,15+2a,1+5a+2b]. Apply the current two-eight theorem to this same q.

The two new actual predecessors are r at clock ((k-1)-1)-1, width L, and s one clock earlier, width M. Their columns are [1,4,7+a,10+3a+b] and [10,3+9u,4+a+9v,6+2a+b+9w], respectively. The first is nongrowing; the second is growing, with M+1=L and M<L. The theorem retains every old field and the entire new conclusion, including all-column joins and both low/reflected carry lists.

The boundary L=8 is excluded using the same original a: the old NG clause gives a=1, whereas the new continuation gives a=0. Hence L>=9. The complete old growing alternative remains literal, including u<=v and all its short-width conditions.

The Lean proof introduces the old p,q,L once, projects q's four columns, calls the two-eight endpoint on exactly q, and returns the whole new witness statement. It contains no new scalar search or repeated donor proof. The full public type and imported example are identical; thirteen caller arguments are preserved.

The smaller-width terminal head10 family remains unresolved. Neither occurrence nor an invariant closed family, first-palindrome exclusion, or global P196 result follows from this conditional frontier alone.
