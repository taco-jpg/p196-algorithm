# Same-frontier width selection

The existing c=1 frontier supplies the SAME q at clock (k-1)-1, width L>=7, L+1=W, bounded a,b, and prefix [10,4+9a,3+9b,18], with a=0 implying b=1.

For a=0, apply the existing [10,4,12,18] actual frontier to this q, yielding L>=9. For b=0, a=1 follows, and the [10,13,3,18] actual frontier gives L>=11 and (k-1)-1>=17, hence k>=19. If L=8, both cases are impossible; the remaining a=b=1 row is [10,13,12,18], whose width8 exclusion contradicts L=8. Therefore L!=8 and W!=9. If W=8, L=7, so only a=b=1 remains.

The main Lean declaration preserves the full original 1956-byte c=1 type as an exact prefix and appends five necessary constraints. It reuses the same q, canonical clock, width and prefix in every branch. The second endpoint exposes the width9 exclusion under the unchanged nine original callers. No computation, old diagnostic, or accepted proof replay was performed.

Status: uncompiled source draft. Direct dependencies and both new declarations require native verification before acceptance. Width8 and widths>=10 are not globally excluded by this result.
